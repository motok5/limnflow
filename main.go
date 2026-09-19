package main

import (
	"bufio"
	"bytes"
	"fmt"
	"image"
	"image/color"
	"image/color/palette"
	_ "image/gif"
	_ "image/jpeg"
	_ "image/png"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"

	"github.com/atotto/clipboard"
	tea "github.com/charmbracelet/bubbletea"
	"github.com/charmbracelet/lipgloss"
	"github.com/charmbracelet/x/ansi"
	xterm "github.com/charmbracelet/x/term"
	"github.com/mattn/go-runewidth"
)

// imeCursorRow/Col はフロートモーダル表示中のターミナルカーソル位置を保持する。
// row == 0 のとき IME カーソル位置調整は無効（ノーマルモード）。
var imeCursorRow, imeCursorCol atomic.Int32

// imeCursorShown は最後にターミナルカーソルを表示状態にしたかを保持する。
// WezTerm の IME はカーソル非表示のとき最後に描画された文字位置を変換ウィンドウの
// 基点に使うため、編集モード中はカーソルを表示しないと変換パネルがモーダル右端に
// ずれてしまう。状態遷移時にだけ show/hide を送るためのフラグ。
var imeCursorShown atomic.Bool

// imeScreenHeight は View() が描画した画面の行数を保持する。
// レンダラーは flush() 内で CursorUp1 を使った相対移動で行を消去・再描画するため、
// flush 開始時のカーソル位置が (linesRendered, 0) でないと描画がずれる。
// Write() の先頭でこの行にカーソルを戻すことで次フレームの相対移動を正確にする。
var imeScreenHeight atomic.Int32

// imeCursorWriter は *os.File をラップし、各フレーム書き込みを前後から挟む。
//   - 書き込み前：カーソルを (screenHeight, 0) へ戻す（前フレームで IME 用に
//     移動させた位置からレンダラーの期待位置へ補正）
//   - 書き込み後：入力モード中はカーソルを入力フィールドへ移動（IME 変換ウィンドウ用）
//
// *os.File のメソッドをすべて委譲することで bubbletea が要求する
// term.File インターフェース（io.ReadWriteCloser + Fd()）を満たし、
// ターミナルサイズ検出（WindowSizeMsg）が正常に動作する。
type imeCursorWriter struct{ inner *os.File }

func (w *imeCursorWriter) Write(p []byte) (int, error) {
	// フレームバッファ（大きな書き込み）の場合のみ補正する。
	// 小さな制御シーケンス（showCursor 等）には適用しない。
	height := imeScreenHeight.Load()
	if height > 0 && len(p) > 64 {
		// カーソルをレンダラーの期待位置（最終行）へ戻す。
		// これにより CursorUp1 による相対移動が正しい位置から始まる。
		_, _ = fmt.Fprintf(w.inner, "\x1b[%d;0H", height)
	}

	n, err := w.inner.Write(p)
	if err != nil {
		return n, err
	}

	row := imeCursorRow.Load()
	col := imeCursorCol.Load()
	if row > 0 && col > 0 {
		// IME 用にカーソルを表示してから入力欄へ移動する。
		// bubbletea は起動時にカーソルを隠すが、WezTerm の IME 変換パネルは
		// カーソル非表示時にフォールバック位置 (最後に描画された文字位置) を
		// 使うため、編集モード中は表示状態を維持する必要がある。
		_, _ = fmt.Fprintf(w.inner, "\x1b[?25h\x1b[%d;%dH", row, col)
		imeCursorShown.Store(true)
	} else if imeCursorShown.CompareAndSwap(true, false) {
		// 編集モード離脱時に bubbletea が期待する非表示状態へ戻す。
		_, _ = w.inner.Write([]byte("\x1b[?25l"))
	}

	return n, nil
}

func (w *imeCursorWriter) Read(p []byte) (int, error) { return w.inner.Read(p) }
func (w *imeCursorWriter) Close() error               { return w.inner.Close() }
func (w *imeCursorWriter) Fd() uintptr                { return w.inner.Fd() }

// ---- Data Model ----

type Node struct {
	ID       int
	Text     string
	Children []*Node
	Parent   *Node
	Expanded bool
}

// NodeData is used for JSON serialization (no Parent pointer to avoid circular reference)
type NodeData struct {
	ID       int        `json:"id"`
	Text     string     `json:"text"`
	Expanded bool       `json:"expanded"`
	Children []NodeData `json:"children,omitempty"`
}

func nodeToData(n *Node) NodeData {
	d := NodeData{
		ID:       n.ID,
		Text:     n.Text,
		Expanded: n.Expanded,
	}
	for _, child := range n.Children {
		d.Children = append(d.Children, nodeToData(child))
	}
	return d
}

func dataToNode(d NodeData, parent *Node) *Node {
	n := &Node{
		ID:       d.ID,
		Text:     d.Text,
		Expanded: d.Expanded,
		Parent:   parent,
	}
	for _, cd := range d.Children {
		n.Children = append(n.Children, dataToNode(cd, n))
	}
	return n
}

// ---- Image preview ----

// 画像プレビューの表示サイズ。簡単に調整できるよう一箇所に集約する。
//   - imagePreviewCols / imagePreviewRows: 表示セル幅・高さ
//   - クアドラント (▘▝▖▗▀▄▌▐▙▟▛▜▚▞█) で 1 セル = 横 2px × 縦 2px のため
//     サンプル画像の解像度は (cols*2) × (rows*2) px となる
//   - imagePreviewCellAspect: 端末セルの縦横比 (高さ÷幅)。
//     等倍フォントでは概ね 2 (1 セルは横の 2 倍ぐらい縦に長い)。
//     これを 2 にしておかないとサブピクセル正方形が縦に間延びして見える。
//     端末によって 1.7〜2.2 程度ばらつくので必要なら調整する。
const (
	imagePreviewCols       = 50
	imagePreviewRows       = 50
	imagePreviewCellAspect = 2
)

// quadrantChars[mask] はクアドラント文字。mask の bit:
//
//	bit3=TL, bit2=TR, bit1=BL, bit0=BR  (1=前景, 0=背景)
var quadrantChars = [16]rune{
	' ', // 0000 全背景
	'▗', // 0001 BR
	'▖', // 0010 BL
	'▄', // 0011 BL+BR
	'▝', // 0100 TR
	'▐', // 0101 TR+BR
	'▞', // 0110 TR+BL (/)
	'▟', // 0111 TR+BL+BR
	'▘', // 1000 TL
	'▚', // 1001 TL+BR (\)
	'▌', // 1010 TL+BL
	'▙', // 1011 TL+BL+BR
	'▀', // 1100 TL+TR
	'▜', // 1101 TL+TR+BR
	'▛', // 1110 TL+TR+BL
	'█', // 1111 全前景
}

// imageLinkRe は markdown 画像リンク `![alt](path)` から path を抽出する。
var imageLinkRe = regexp.MustCompile(`!\[[^\]]*\]\(([^)]+)\)`)

// markdownLinkRe は markdown リンク `[text](url)` にマッチする。
// 画像リンク (`!` が直前にある場合) は linkifyText 内で除外する。
var markdownLinkRe = regexp.MustCompile(`\[([^\]]+)\]\(([^)]+)\)`)

// inlineCodeRe は markdown インラインコード “ `code` “ にマッチする。
// バックティック自身を含む文字列やコードブロックの開始/終了 (```) は対象外。
var inlineCodeRe = regexp.MustCompile("`[^`\n]+`")

// inlineBoldRe は markdown 太字 `**text**` にマッチする。中身に `*` 単独や改行は許容しない。
var inlineBoldRe = regexp.MustCompile(`\*\*[^*\n]+\*\*`)

// inlineStrikeRe は markdown 打消し線 `~~text~~` にマッチする。中身に `~` 単独や改行は許容しない。
var inlineStrikeRe = regexp.MustCompile(`~~[^~\n]+~~`)

// codeFGSet はコード片を着色するための SGR シーケンス (前景色のみ)。
// 外側スタイルの背景や太字には影響しない。色は applyTheme で colorSuccess から再計算する。
var codeFGSet = "\x1b[38;5;151m"

// codeFGOff は外側スタイルが分からない箇所での前景色リセット。
// `\x1b[39m` は前景色のみを端末既定に戻すので、背景・太字は保持される。
const codeFGOff = "\x1b[39m"

// sgrFG は lipgloss.Color から前景色設定の SGR シーケンスを返す。
// "#RRGGBB" は truecolor (\x1b[38;2;R;G;Bm)、それ以外は 256 色番号として扱う。
func sgrFG(c lipgloss.Color) string {
	s := string(c)
	if strings.HasPrefix(s, "#") && len(s) == 7 {
		var r, g, b int
		if _, err := fmt.Sscanf(s, "#%02x%02x%02x", &r, &g, &b); err == nil {
			return fmt.Sprintf("\x1b[38;2;%d;%d;%dm", r, g, b)
		}
	}
	return "\x1b[38;5;" + s + "m"
}

// updateCodeAnsi は現在のテーマ (colorSuccess) から codeFGSet を更新する。
func updateCodeAnsi() {
	codeFGSet = sgrFG(colorSuccess)
}

// isCodeFence は line が markdown コードフェンス (```) で始まる行かを返す。
// 言語指定 (```go など) も許容する。
func isCodeFence(line string) bool {
	return strings.HasPrefix(strings.TrimLeft(line, " \t"), "```")
}

// renderInlineCode は 1 行に含まれるインラインコード `..` を着色する。
// 修飾文字のバックティックは表示から除去し、内側のテキストのみを着色して残す。
// outerFG が空でなければ、コード片の終わりに外側スタイルの前景色を再エミットして
// 続くテキストの色が端末既定に落ちないようにする。リンク装飾は別途 linkifyText で処理する前提。
// 行が既にブロックコードとして全体着色されている場合 (codeFGSet 始まり) は何もしない。
func renderInlineCode(text, outerFG string) string {
	if strings.HasPrefix(text, codeFGSet) || !strings.Contains(text, "`") {
		return text
	}
	matches := inlineCodeRe.FindAllStringIndex(text, -1)
	if len(matches) == 0 {
		return text
	}
	off := codeFGOff
	if outerFG != "" {
		off = outerFG
	}
	var sb strings.Builder
	last := 0
	for _, m := range matches {
		sb.WriteString(text[last:m[0]])
		sb.WriteString(codeFGSet)
		// 前後のバックティック (` 1 文字ずつ) を除いた中身のみを表示する。
		sb.WriteString(text[m[0]+1 : m[1]-1])
		sb.WriteString(off)
		last = m[1]
	}
	sb.WriteString(text[last:])
	return sb.String()
}

// renderInlineBold は 1 行に含まれる markdown 太字 `**..**` を ANSI 太字に置換する。
// 修飾文字 `**` は表示から除去し、内側のみを太字にする。outerBold が true の場合
// (外側スタイルが既に Bold) は span 終端で `\x1b[1m` を再エミットして外側の太字を維持する。
// 行が既にブロックコードとして全体着色されている場合は何もしない。
func renderInlineBold(text string, outerBold bool) string {
	if strings.HasPrefix(text, codeFGSet) || !strings.Contains(text, "**") {
		return text
	}
	matches := inlineBoldRe.FindAllStringIndex(text, -1)
	if len(matches) == 0 {
		return text
	}
	off := "\x1b[22m"
	if outerBold {
		off = "\x1b[1m"
	}
	var sb strings.Builder
	last := 0
	for _, m := range matches {
		sb.WriteString(text[last:m[0]])
		sb.WriteString("\x1b[1m")
		// 前後の `**` (2 文字ずつ) を除いた中身のみを表示する。
		sb.WriteString(text[m[0]+2 : m[1]-2])
		sb.WriteString(off)
		last = m[1]
	}
	sb.WriteString(text[last:])
	return sb.String()
}

// renderInlineStrike は 1 行に含まれる markdown 打消し線 `~~..~~` を ANSI 打消し線に置換する。
// 修飾文字 `~~` は表示から除去し、内側のみに strikethrough を適用する。outerStrike が true の場合
// (外側スタイルが既に Strikethrough) は span 終端で `\x1b[9m` を再エミットして外側の打消し線を維持する。
// 行が既にブロックコードとして全体着色されている場合は何もしない。
func renderInlineStrike(text string, outerStrike bool) string {
	if strings.HasPrefix(text, codeFGSet) || !strings.Contains(text, "~~") {
		return text
	}
	matches := inlineStrikeRe.FindAllStringIndex(text, -1)
	if len(matches) == 0 {
		return text
	}
	off := "\x1b[29m"
	if outerStrike {
		off = "\x1b[9m"
	}
	var sb strings.Builder
	last := 0
	for _, m := range matches {
		sb.WriteString(text[last:m[0]])
		sb.WriteString("\x1b[9m")
		// 前後の `~~` (2 文字ずつ) を除いた中身のみを表示する。
		sb.WriteString(text[m[0]+2 : m[1]-2])
		sb.WriteString(off)
		last = m[1]
	}
	sb.WriteString(text[last:])
	return sb.String()
}

// extractImagePath はノード文字列に含まれる画像リンクの path を返す。
// 含まれない場合は空文字列。
func extractImagePath(text string) string {
	if m := imageLinkRe.FindStringSubmatch(text); m != nil {
		return strings.TrimSpace(m[1])
	}
	return ""
}

// extractLinks はテキスト中の markdown リンク `[label](url)` を順序を保って返す。
// 画像リンク (`![...](...)`) はスキップする。
func extractLinks(text string) []linkItem {
	idxs := markdownLinkRe.FindAllStringSubmatchIndex(text, -1)
	if len(idxs) == 0 {
		return nil
	}
	out := make([]linkItem, 0, len(idxs))
	for _, idx := range idxs {
		if idx[0] > 0 && text[idx[0]-1] == '!' {
			continue
		}
		out = append(out, linkItem{
			label: text[idx[2]:idx[3]],
			url:   strings.TrimSpace(text[idx[4]:idx[5]]),
		})
	}
	return out
}

// urlSchemeRe は URL 先頭のスキーム (e.g. `https:`, `file:`, `mailto:`) を検出する。
var urlSchemeRe = regexp.MustCompile(`^[a-zA-Z][a-zA-Z0-9+\-.]*:`)

// openURL は URL またはファイルパスを OS 既定のアプリで開く。
// スキーム付き URL (http://, https://, mailto:, file:, ...) はそのまま渡し、
// スキームが無い場合は docPath からの相対ファイルパスとして解決する。
func openURL(u, docPath string) error {
	target := u
	if !urlSchemeRe.MatchString(u) {
		if docPath != "" && !filepath.IsAbs(u) {
			target = filepath.Join(filepath.Dir(docPath), u)
		}
		abs, err := filepath.Abs(target)
		if err != nil {
			return err
		}
		target = abs
	}
	if _, ok := os.LookupEnv("WSL_DISTRO_NAME"); ok {
		arg := target
		// ローカルパスの場合は Windows 形式に変換する。URL 形式はそのまま渡す。
		if !urlSchemeRe.MatchString(arg) {
			winPath, werr := exec.Command("wslpath", "-w", arg).Output()
			if werr != nil {
				return fmt.Errorf("wslpath failed: %w", werr)
			}
			arg = strings.TrimSpace(string(winPath))
		}
		_ = exec.Command("explorer.exe", arg).Start()
		return nil
	}
	switch runtime.GOOS {
	case "darwin":
		return exec.Command("open", target).Start()
	case "windows":
		return exec.Command("cmd", "/c", "start", "", target).Start()
	default:
		if _, err := exec.LookPath("xdg-open"); err == nil {
			return exec.Command("xdg-open", target).Start()
		}
		return fmt.Errorf("no opener available (install xdg-utils)")
	}
}

// userConfig はホーム配下の `~/.limnflow` から読み込まれるユーザー設定。
type userConfig struct {
	startMode    ViewMode
	startModeSet bool   // 設定ファイルで mode が明示指定されたか
	themeName    string // theme = ... で指定されたプリセット名 (空 = デフォルト)
}

// loadUserConfig は `~/.limnflow` を読み込んでユーザー設定を返す。
// 形式は 1 行 1 設定の `key = value`。`#` 始まりはコメント。空行は無視。
// ファイルが無い・読み込み失敗時は空 (ゼロ値) の設定を返す。
//
// 認識するキー:
//
//	mode = tree | mmap    起動時の表示モード
//	theme = dark | light    プリセットテーマ (Neovim 0.10+ 標準カラー準拠)
//
// 値はクォート ("..." / '...') で囲んでもよい。
func loadUserConfig() userConfig {
	cfg := userConfig{}
	home, err := os.UserHomeDir()
	if err != nil {
		return cfg
	}
	b, err := os.ReadFile(filepath.Join(home, ".limnflow"))
	if err != nil {
		return cfg
	}
	for _, raw := range strings.Split(string(b), "\n") {
		line := strings.TrimSpace(raw)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		eq := strings.IndexByte(line, '=')
		if eq < 0 {
			continue
		}
		key := strings.TrimSpace(line[:eq])
		val := strings.TrimSpace(line[eq+1:])
		// 末尾コメント (`# ...`) はクォート外であれば除去する。
		if !(strings.HasPrefix(val, "\"") || strings.HasPrefix(val, "'")) {
			if hashIdx := strings.IndexByte(val, '#'); hashIdx >= 0 {
				val = strings.TrimSpace(val[:hashIdx])
			}
		}
		// クォート除去
		if len(val) >= 2 {
			if (val[0] == '"' && val[len(val)-1] == '"') || (val[0] == '\'' && val[len(val)-1] == '\'') {
				val = val[1 : len(val)-1]
			}
		}
		lk := strings.ToLower(key)
		switch {
		case lk == "mode" || lk == "view" || lk == "viewmode":
			switch strings.ToLower(val) {
			case "tree":
				cfg.startMode = ViewModeTree
				cfg.startModeSet = true
			case "mmap":
				cfg.startMode = ViewModeMmap
				cfg.startModeSet = true
			}
		case lk == "theme":
			cfg.themeName = strings.ToLower(val)
		}
	}
	return cfg
}

// resolveTheme は userConfig から theme プリセットを返す。
// プリセット名が空または未知の場合は dark を使う。
func resolveTheme(cfg userConfig) theme {
	if cfg.themeName != "" {
		if t, ok := themePresets[cfg.themeName]; ok {
			return t
		}
	}
	return themeDark
}

// expandTilde は先頭の `~` / `~/` をホームディレクトリへ展開する。
// 展開できない場合は元の文字列を返す。`~user` 形式は非対応。
func expandTilde(p string) string {
	if p == "~" || strings.HasPrefix(p, "~/") {
		if home, err := os.UserHomeDir(); err == nil {
			if p == "~" {
				return home
			}
			return home + p[1:]
		}
	}
	return p
}

// completePath は bash 風のパス補完を行う。
// 戻り値:
//   - newInput: 補完適用後の入力文字列 (補完できなかった場合は p をそのまま返す)
//   - listing: 候補が複数あるときの一覧表示用文字列。1 候補または無候補時は空。
//   - ok: 何らかの候補が見つかったか
//
// 仕様:
//   - "/" 以前の部分をディレクトリとして扱い、それ以降の basename を前方一致で候補化する。
//   - 候補が 1 個ならフルネームへ補完。ディレクトリなら末尾に "/" を付ける。
//   - 候補が複数なら共通最長プレフィックスへ補完し、候補一覧を listing で返す。
//   - "~/..." はホームへ展開して読み込むが、入力上の `~/` 表記はそのまま保つ。
//   - basename が "." で始まらない限り隠しファイルは候補から除外する。
func completePath(p string) (string, string, bool) {
	var dirPart, basePart string
	if idx := strings.LastIndex(p, "/"); idx >= 0 {
		dirPart = p[:idx+1]
		basePart = p[idx+1:]
	} else {
		basePart = p
	}

	readDir := dirPart
	if readDir == "" {
		readDir = "."
	} else {
		readDir = expandTilde(readDir)
	}
	cleaned := strings.TrimRight(readDir, "/")
	if cleaned == "" {
		cleaned = "/"
	}

	entries, err := os.ReadDir(cleaned)
	if err != nil {
		return p, "", false
	}

	showHidden := strings.HasPrefix(basePart, ".")
	var matches []os.DirEntry
	for _, e := range entries {
		name := e.Name()
		if !showHidden && strings.HasPrefix(name, ".") {
			continue
		}
		if strings.HasPrefix(name, basePart) {
			matches = append(matches, e)
		}
	}
	if len(matches) == 0 {
		return p, "", false
	}

	if len(matches) == 1 {
		e := matches[0]
		suffix := ""
		if e.IsDir() {
			suffix = "/"
		}
		return dirPart + e.Name() + suffix, "", true
	}

	names := make([]string, len(matches))
	for i, e := range matches {
		names[i] = e.Name()
	}
	common := names[0]
	for _, n := range names[1:] {
		k := 0
		for k < len(common) && k < len(n) && common[k] == n[k] {
			k++
		}
		common = common[:k]
		if common == "" {
			break
		}
	}

	listing := make([]string, len(matches))
	for i, e := range matches {
		n := e.Name()
		if e.IsDir() {
			n += "/"
		}
		listing[i] = n
	}
	return dirPart + common, strings.Join(listing, "  "), true
}

// ---- あいまい検索 (fzf 風) / ファイル横断検索 (rg 相当) ----

// findSkipDirNames はファイル収集時に中身へ潜らないディレクトリ名。
// 隠しディレクトリ (先頭 "." ) も別途スキップする。
var findSkipDirNames = map[string]bool{
	".git": true, "node_modules": true, "vendor": true, ".venv": true,
	"venv": true, "__pycache__": true, "dist": true, "build": true,
	"target": true, ".cache": true, ".idea": true, ".vscode": true,
}

// maxFileCandidates はファイル一覧収集の上限件数。巨大なツリーで走査が
// 長時間化しないための安全弁。
const maxFileCandidates = 20000

// gatherFileCandidates は root 配下のファイルパス (root からの相対パス) を
// 収集する。.git やビルド成果物ディレクトリなど、通常ユーザーが開きたく
// ならないディレクトリはスキップする。エラーが出たエントリは無視して続行する。
// isMarkdownPath は、LimnFlow が実際に開ける (Markdown として解釈できる)
// 拡張子かどうかを返す。LimnFlow は Markdown アウトライナーであり任意の
// テキスト/ソースファイルは開けないため、あいまい検索の候補もこれに絞る。
func isMarkdownPath(path string) bool {
	switch strings.ToLower(filepath.Ext(path)) {
	case ".md", ".markdown":
		return true
	default:
		return false
	}
}

func gatherFileCandidates(root string) []string {
	var out []string
	_ = filepath.WalkDir(root, func(path string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if len(out) >= maxFileCandidates {
			return filepath.SkipAll
		}
		name := d.Name()
		if d.IsDir() {
			if path != root && (findSkipDirNames[name] || strings.HasPrefix(name, ".")) {
				return filepath.SkipDir
			}
			return nil
		}
		if !isMarkdownPath(name) {
			return nil
		}
		if rel, err := filepath.Rel(root, path); err == nil {
			out = append(out, rel)
		}
		return nil
	})
	return out
}

// fuzzyScore は fzf 風のあいまいマッチングを行う。query の各文字が
// (大小無視で) s 中に「出現順どおり」に現れれば ok=true とし、連続一致 /
// 単語境界直後の一致 / 先頭一致にボーナスを与えたスコアを返す。
// 1 文字でも出現順に見つからなければ ok=false。
func fuzzyScore(query, s string) (score int, ok bool) {
	if query == "" {
		return 0, true
	}
	qr := []rune(strings.ToLower(query))
	sr := []rune(s)
	slow := []rune(strings.ToLower(s))

	qi := 0
	prevMatched := -2
	for si := 0; si < len(slow) && qi < len(qr); si++ {
		if slow[si] != qr[qi] {
			continue
		}
		gain := 10
		if si == prevMatched+1 {
			gain += 15 // 連続一致
		}
		if si == 0 {
			gain += 10 // 先頭一致
		} else {
			switch sr[si-1] {
			case '/', '_', '-', '.', ' ':
				gain += 10 // 単語境界の直後
			default:
				if sr[si] >= 'A' && sr[si] <= 'Z' && !(sr[si-1] >= 'A' && sr[si-1] <= 'Z') {
					gain += 5 // camelCase 境界
				}
			}
		}
		gain -= si / 20 // 後方に行くほどわずかに減点
		score += gain
		prevMatched = si
		qi++
	}
	if qi < len(qr) {
		return 0, false
	}
	return score, true
}

// fuzzyFilter は candidates を query でフィルタし、スコア降順 (同点なら
// 文字列の短い順) にソートして返す。query が空なら全件をスコア 0 のまま
// 元の順序で返す。
func fuzzyFilter(query string, candidates []string) []fuzzyMatch {
	matches := make([]fuzzyMatch, 0, len(candidates))
	for _, c := range candidates {
		if score, ok := fuzzyScore(query, c); ok {
			matches = append(matches, fuzzyMatch{text: c, score: score})
		}
	}
	sort.SliceStable(matches, func(i, j int) bool {
		if matches[i].score != matches[j].score {
			return matches[i].score > matches[j].score
		}
		return len(matches[i].text) < len(matches[j].text)
	})
	return matches
}

// maxOpenFileMatchesShown は Open File モーダルに表示する候補の最大件数。
const maxOpenFileMatchesShown = 8

// openFileMatches は現在の openFileCandidates を query であいまいフィルタし、
// 表示上限件数まで切り詰めて返す。
func (m Model) openFileMatches(query string) []fuzzyMatch {
	if len(m.openFileCandidates) == 0 {
		return nil
	}
	matches := fuzzyFilter(query, m.openFileCandidates)
	if len(matches) > maxOpenFileMatchesShown {
		matches = matches[:maxOpenFileMatchesShown]
	}
	return matches
}

// linkifyText は text 内の markdown リンク `[label](url)` を OSC 8 ハイパーリンク
// エスケープシーケンスに置換した文字列を返す。対応端末ではリンクテキストが
// クリック可能になる。画像リンク (`![...](...)`) はスキップする。
func linkifyText(text string) string {
	idxs := markdownLinkRe.FindAllStringSubmatchIndex(text, -1)
	if len(idxs) == 0 {
		return text
	}
	var b strings.Builder
	last := 0
	for _, idx := range idxs {
		start, end := idx[0], idx[1]
		if start > 0 && text[start-1] == '!' {
			continue
		}
		b.WriteString(text[last:start])
		label := text[idx[2]:idx[3]]
		url := text[idx[4]:idx[5]]
		// OSC 8 ハイパーリンク + SGR 下線でクリック可能であることを視覚的に示す。
		// 下線 (4) / 下線解除 (24) のみを切り替えるので、外側のスタイル (前景色・太字) は温存される。
		b.WriteString("\x1b]8;;")
		b.WriteString(url)
		b.WriteString("\x1b\\\x1b[4m")
		b.WriteString(label)
		b.WriteString("\x1b[24m\x1b]8;;\x1b\\")
		last = end
	}
	b.WriteString(text[last:])
	return b.String()
}

// ---- Markdown table rendering / TSV ----

type tableAlign int

const (
	alignLeft tableAlign = iota
	alignCenter
	alignRight
)

type mdTable struct {
	header []string
	aligns []tableAlign
	rows   [][]string
}

// looksLikeTableRow は行頭・行末がパイプで囲まれた markdown テーブル候補行か判定する。
func looksLikeTableRow(s string) bool {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "|") || !strings.HasSuffix(s, "|") {
		return false
	}
	return strings.Count(s, "|") >= 2
}

// splitTableRow は前後のパイプを除いてセルに分割し、各セルの前後空白を除去する。
func splitTableRow(s string) []string {
	s = strings.TrimSpace(s)
	s = strings.TrimPrefix(s, "|")
	s = strings.TrimSuffix(s, "|")
	parts := strings.Split(s, "|")
	out := make([]string, len(parts))
	for i, p := range parts {
		out[i] = strings.TrimSpace(p)
	}
	return out
}

// isSeparatorRow は markdown テーブルの区切り行 (|---|:--:|---:|) を判定する。
func isSeparatorRow(s string) bool {
	if !looksLikeTableRow(s) {
		return false
	}
	cells := splitTableRow(s)
	if len(cells) == 0 {
		return false
	}
	for _, c := range cells {
		if !isSeparatorCell(c) {
			return false
		}
	}
	return true
}

func isSeparatorCell(c string) bool {
	if c == "" {
		return false
	}
	i, n := 0, len(c)
	if c[i] == ':' {
		i++
	}
	if i == n || c[i] != '-' {
		return false
	}
	for i < n && c[i] == '-' {
		i++
	}
	if i < n && c[i] == ':' {
		i++
	}
	return i == n
}

func parseSeparatorAligns(s string) []tableAlign {
	cells := splitTableRow(s)
	out := make([]tableAlign, len(cells))
	for i, c := range cells {
		left := strings.HasPrefix(c, ":")
		right := strings.HasSuffix(c, ":")
		switch {
		case left && right:
			out[i] = alignCenter
		case right:
			out[i] = alignRight
		default:
			out[i] = alignLeft
		}
	}
	return out
}

// detectMarkdownTable は lines[start] からテーブル定義が始まっていれば
// 解析結果と次の解析位置 (テーブル直後の行番号) を返す。
func detectMarkdownTable(lines []string, start int) (mdTable, int, bool) {
	if start+1 >= len(lines) {
		return mdTable{}, 0, false
	}
	if !looksLikeTableRow(lines[start]) || !isSeparatorRow(lines[start+1]) {
		return mdTable{}, 0, false
	}
	header := splitTableRow(lines[start])
	aligns := parseSeparatorAligns(lines[start+1])
	if len(header) == 0 || len(aligns) != len(header) {
		return mdTable{}, 0, false
	}
	t := mdTable{header: header, aligns: aligns}
	end := start + 2
	for end < len(lines) {
		l := lines[end]
		if !looksLikeTableRow(l) || isSeparatorRow(l) {
			break
		}
		cells := splitTableRow(l)
		for len(cells) < len(header) {
			cells = append(cells, "")
		}
		if len(cells) > len(header) {
			cells = cells[:len(header)]
		}
		t.rows = append(t.rows, cells)
		end++
	}
	return t, end, true
}

// renderMarkdownTable はボックス罫線でテーブルを描画した行スライスを返す。
func renderMarkdownTable(t mdTable) []string {
	cols := len(t.header)
	if cols == 0 {
		return nil
	}
	widths := make([]int, cols)
	for j, h := range t.header {
		if w := lipgloss.Width(h); w > widths[j] {
			widths[j] = w
		}
	}
	for _, row := range t.rows {
		for j, c := range row {
			if j >= cols {
				break
			}
			if w := lipgloss.Width(c); w > widths[j] {
				widths[j] = w
			}
		}
	}

	border := func(l, m, r string) string {
		var sb strings.Builder
		sb.WriteString(l)
		for i, w := range widths {
			sb.WriteString(strings.Repeat("─", w+2))
			if i < cols-1 {
				sb.WriteString(m)
			}
		}
		sb.WriteString(r)
		return sb.String()
	}
	pad := func(s string, w int, a tableAlign) string {
		diff := w - lipgloss.Width(s)
		if diff <= 0 {
			return s
		}
		switch a {
		case alignRight:
			return strings.Repeat(" ", diff) + s
		case alignCenter:
			l := diff / 2
			return strings.Repeat(" ", l) + s + strings.Repeat(" ", diff-l)
		default:
			return s + strings.Repeat(" ", diff)
		}
	}
	row := func(cells []string) string {
		var sb strings.Builder
		sb.WriteString("│")
		for j := 0; j < cols; j++ {
			c := ""
			if j < len(cells) {
				c = cells[j]
			}
			sb.WriteString(" " + pad(c, widths[j], t.aligns[j]) + " │")
		}
		return sb.String()
	}

	out := []string{border("┌", "┬", "┐"), row(t.header), border("├", "┼", "┤")}
	for _, r := range t.rows {
		out = append(out, row(r))
	}
	out = append(out, border("└", "┴", "┘"))
	return out
}

// nodeDisplayLines は node.Text を改行で分割した上で markdown 装飾を適用した
// 行スライスを返す。tree / mmap で本文表示に使う。
//   - markdown テーブルブロックはボックス罫線描画に置き換え
//   - コードフェンス (```) で挟まれた行は前景色のみ反転 (シンタックスハイライトなし)
//   - 上記以外の行はリンクとインラインコード (“) を ANSI で装飾
func nodeDisplayLines(text string) []string {
	raw := strings.Split(text, "\n")
	var out []string
	inFence := false
	for i := 0; i < len(raw); {
		if !inFence {
			if t, end, ok := detectMarkdownTable(raw, i); ok {
				out = append(out, renderMarkdownTable(t)...)
				i = end
				continue
			}
		}
		line := raw[i]
		switch {
		case isCodeFence(line):
			// フェンス行 (```) は表示から除外し、内外の状態のみ切り替える。
			inFence = !inFence
		case inFence:
			out = append(out, codeFGSet+line+codeFGOff)
		default:
			out = append(out, linkifyText(line))
		}
		i++
	}
	return out
}

// detectTSV は text が Excel 等から貼り付けたタブ区切り表データかを判定する。
// 条件: 改行を含み、すべての非空行が同数 (>=2) のタブ区切りセルを持ち、
// データ行が 2 行以上ある。
func detectTSV(text string) ([][]string, bool) {
	text = strings.ReplaceAll(text, "\r\n", "\n")
	text = strings.ReplaceAll(text, "\r", "\n")
	lines := strings.Split(text, "\n")
	for len(lines) > 0 && strings.TrimRight(lines[len(lines)-1], " \t") == "" {
		lines = lines[:len(lines)-1]
	}
	if len(lines) < 2 {
		return nil, false
	}
	cols := -1
	rows := make([][]string, 0, len(lines))
	for _, line := range lines {
		if !strings.ContainsRune(line, '\t') {
			return nil, false
		}
		cells := strings.Split(line, "\t")
		if len(cells) < 2 {
			return nil, false
		}
		if cols == -1 {
			cols = len(cells)
		} else if len(cells) != cols {
			return nil, false
		}
		rows = append(rows, cells)
	}
	return rows, true
}

// tsvToMarkdownTable は TSV 行群を markdown テーブル文字列に変換する。
// 1 行目をヘッダ行として扱い、区切り行は左寄せ (`---`) で生成する。
func tsvToMarkdownTable(rows [][]string) string {
	if len(rows) == 0 {
		return ""
	}
	cols := len(rows[0])
	escape := func(s string) string {
		s = strings.ReplaceAll(s, "\\", "\\\\")
		s = strings.ReplaceAll(s, "|", "\\|")
		s = strings.ReplaceAll(s, "\n", " ")
		s = strings.ReplaceAll(s, "\r", " ")
		return strings.TrimSpace(s)
	}
	writeRow := func(sb *strings.Builder, cells []string) {
		sb.WriteString("|")
		for j := 0; j < cols; j++ {
			c := ""
			if j < len(cells) {
				c = escape(cells[j])
			}
			sb.WriteString(" " + c + " |")
		}
		sb.WriteString("\n")
	}
	var sb strings.Builder
	writeRow(&sb, rows[0])
	sb.WriteString("|")
	for j := 0; j < cols; j++ {
		sb.WriteString("---|")
	}
	sb.WriteString("\n")
	for _, r := range rows[1:] {
		writeRow(&sb, r)
	}
	return strings.TrimRight(sb.String(), "\n")
}

// resolveImagePath は画像 path を ドキュメントファイルからの相対パスとして
// 解決した絶対パスを返す。imgPath が絶対パスならそのまま返す。
func resolveImagePath(docFile, imgPath string) string {
	if filepath.IsAbs(imgPath) {
		return imgPath
	}
	if docFile == "" {
		return imgPath
	}
	return filepath.Join(filepath.Dir(docFile), imgPath)
}

// imageCacheEntry は画像 1 枚分のキャッシュ。modTime が変わったら再生成する。
type imageCacheEntry struct {
	modTime time.Time
	lines   []string // ANSI ハーフブロックでレンダリング済みの各行
	width   int      // 各行の表示幅 (全行で共通)
	err     error
}

var (
	imageCacheMu sync.Mutex
	imageCache   = map[string]*imageCacheEntry{}
)

// getImagePreview は画像ファイルをハーフブロック ANSI 文字列の行スライスとして返す。
// 失敗した場合は nil, 0 を返す (描画側でスキップ)。modTime ベースのキャッシュ付き。
func getImagePreview(docFile, imgPath string) ([]string, int) {
	if imgPath == "" {
		return nil, 0
	}
	abs := resolveImagePath(docFile, imgPath)
	info, err := os.Stat(abs)
	if err != nil {
		return nil, 0
	}
	mt := info.ModTime()

	imageCacheMu.Lock()
	e, ok := imageCache[abs]
	imageCacheMu.Unlock()
	if ok && e.modTime.Equal(mt) {
		if e.err != nil {
			return nil, 0
		}
		return e.lines, e.width
	}

	lines, w, rerr := renderImageQuadrant(abs)
	entry := &imageCacheEntry{modTime: mt, lines: lines, width: w, err: rerr}
	imageCacheMu.Lock()
	imageCache[abs] = entry
	imageCacheMu.Unlock()

	if rerr != nil {
		return nil, 0
	}
	return lines, w
}

// renderImageQuadrant は画像をデコードしクアドラント (2×2 ブロック) 方式で
// 24bit カラー ANSI エスケープ付きの行群へ変換する。
// 1 セル = 横 2px × 縦 2px をカバーし、各セル内は分散最大軸を境界に
// 2 色へ量子化して fg / bg + マッチするクアドラント文字で描画する。
// 画像のアスペクト比を維持して (cols*2) × (rows*2) の枠内に収める。
func renderImageQuadrant(absPath string) ([]string, int, error) {
	return renderImageQuadrantSized(absPath, imagePreviewCols, imagePreviewRows)
}

// renderImageQuadrantSized は cols×rows のセル枠で画像をクアドラント描画する。
// プレビューモーダル等でターミナルサイズに合わせて拡大表示するために使う。
func renderImageQuadrantSized(absPath string, cols, rows int) ([]string, int, error) {
	if cols < 2 {
		cols = 2
	}
	if rows < 2 {
		rows = 2
	}
	f, err := os.Open(absPath)
	if err != nil {
		return nil, 0, err
	}
	defer f.Close()
	img, _, err := image.Decode(f)
	if err != nil {
		return nil, 0, err
	}
	bounds := img.Bounds()
	srcW, srcH := bounds.Dx(), bounds.Dy()
	if srcW <= 0 || srcH <= 0 {
		return nil, 0, fmt.Errorf("empty image")
	}

	maxW := cols * 2 // クアドラント: 1 セル = 横 2 px
	maxH := rows * 2 // クアドラント: 1 セル = 縦 2 px

	// 端末セルが縦長 (高さ:幅 = imagePreviewCellAspect:1) であることを補正して
	// アスペクト比を維持する。クアドラントは 1 サブピクセル = 縦と横で同じ
	// 「セル分の半分」だが、視覚的には縦が cellAspect 倍長いため、横方向の
	// サンプルピクセルを cellAspect 倍多く取らないと縦に間延びする。
	//   dispW / dispH = (srcW / srcH) * cellAspect
	// 候補 (a): dispW=maxW のとき dispH = maxW * srcH / (srcW * cellAspect)
	// 候補 (b): dispH=maxH のとき dispW = maxH * srcW * cellAspect / srcH
	asp := imagePreviewCellAspect
	candH := maxW * srcH / (srcW * asp)
	if candH < 1 {
		candH = 1
	}
	var dispW, dispH int
	if candH <= maxH {
		dispW, dispH = maxW, candH
	} else {
		dispH = maxH
		dispW = maxH * srcW * asp / srcH
		if dispW < 1 {
			dispW = 1
		}
		if dispW > maxW {
			dispW = maxW
		}
	}
	// 縦・横ともに 2 の倍数へ揃える (クアドラントは 2x2 単位)
	if dispW%2 != 0 && dispW < maxW {
		dispW++
	}
	if dispH%2 != 0 && dispH < maxH {
		dispH++
	}

	// 最近傍サンプリング
	sampled := make([][]color.Color, dispH)
	for y := 0; y < dispH; y++ {
		row := make([]color.Color, dispW)
		sy := bounds.Min.Y + y*srcH/dispH
		for x := 0; x < dispW; x++ {
			sx := bounds.Min.X + x*srcW/dispW
			row[x] = img.At(sx, sy)
		}
		sampled[y] = row
	}

	cellCols := dispW / 2
	var lines []string
	for cy := 0; cy < dispH; cy += 2 {
		var sb strings.Builder
		for cx := 0; cx < cellCols*2; cx += 2 {
			// 4 サブピクセル (TL, TR, BL, BR)。範囲外は端ピクセルを再利用する。
			tlR, tlG, tlB := rgb8(sampled[cy][cx])
			var trR, trG, trB uint8 = tlR, tlG, tlB
			if cx+1 < dispW {
				trR, trG, trB = rgb8(sampled[cy][cx+1])
			}
			var blR, blG, blB uint8 = tlR, tlG, tlB
			var brR, brG, brB uint8 = tlR, tlG, tlB
			if cy+1 < dispH {
				blR, blG, blB = rgb8(sampled[cy+1][cx])
				brR, brG, brB = blR, blG, blB
				if cx+1 < dispW {
					brR, brG, brB = rgb8(sampled[cy+1][cx+1])
				}
			}
			pixR := [4]uint8{tlR, trR, blR, brR}
			pixG := [4]uint8{tlG, trG, blG, brG}
			pixB := [4]uint8{tlB, trB, blB, brB}

			fgR, fgG, fgB, bgR, bgG, bgB, mask := quantizeQuadCell(pixR, pixG, pixB)
			fmt.Fprintf(&sb, "\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm%c",
				fgR, fgG, fgB, bgR, bgG, bgB, quadrantChars[mask])
		}
		sb.WriteString("\x1b[0m")
		lines = append(lines, sb.String())
	}
	return lines, cellCols, nil
}

// quantizeQuadCell は 4 サブピクセル (TL,TR,BL,BR の順) を分散最大の RGB 軸で
// 2 クラスタへ分割し、(fg 平均色, bg 平均色, 前景マスク) を返す。
// 全ピクセルが同色の場合は fg=bg=その色、mask=0 となる。
// マスクの bit 配置: TL=8, TR=4, BL=2, BR=1
func quantizeQuadCell(rs, gs, bs [4]uint8) (fgR, fgG, fgB, bgR, bgG, bgB, mask uint8) {
	// 各チャネルの平均
	var sR, sG, sB int
	for i := 0; i < 4; i++ {
		sR += int(rs[i])
		sG += int(gs[i])
		sB += int(bs[i])
	}
	avgR, avgG, avgB := sR/4, sG/4, sB/4

	// 分散
	var vR, vG, vB int
	for i := 0; i < 4; i++ {
		dr := int(rs[i]) - avgR
		dg := int(gs[i]) - avgG
		db := int(bs[i]) - avgB
		vR += dr * dr
		vG += dg * dg
		vB += db * db
	}
	axis := 0 // 0=R, 1=G, 2=B
	maxV := vR
	if vG > maxV {
		maxV = vG
		axis = 1
	}
	if vB > maxV {
		maxV = vB
		axis = 2
	}

	if maxV == 0 {
		// 全同色: マスク 0 (空白) で fg=bg=その色
		return rs[0], gs[0], bs[0], rs[0], gs[0], bs[0], 0
	}

	// 分散最大軸の値で平均と比較し、>= avg を fg、< avg を bg に振り分け
	var thr int
	switch axis {
	case 0:
		thr = avgR
	case 1:
		thr = avgG
	default:
		thr = avgB
	}

	var fgN, bgN int
	var fgSR, fgSG, fgSB int
	var bgSR, bgSG, bgSB int
	bits := [4]uint8{8, 4, 2, 1} // TL, TR, BL, BR
	for i := 0; i < 4; i++ {
		var v int
		switch axis {
		case 0:
			v = int(rs[i])
		case 1:
			v = int(gs[i])
		default:
			v = int(bs[i])
		}
		if v >= thr {
			mask |= bits[i]
			fgN++
			fgSR += int(rs[i])
			fgSG += int(gs[i])
			fgSB += int(bs[i])
		} else {
			bgN++
			bgSR += int(rs[i])
			bgSG += int(gs[i])
			bgSB += int(bs[i])
		}
	}
	if fgN == 0 || bgN == 0 {
		// 片方が空 (理論上は分散>0なら起きないが安全策)。全画素を bg 扱いに。
		return rs[0], gs[0], bs[0], rs[0], gs[0], bs[0], 0
	}
	fgR = uint8(fgSR / fgN)
	fgG = uint8(fgSG / fgN)
	fgB = uint8(fgSB / fgN)
	bgR = uint8(bgSR / bgN)
	bgG = uint8(bgSG / bgN)
	bgB = uint8(bgSB / bgN)
	return
}

// rgb8 は color.Color から 8bit RGB 値を取り出す。
func rgb8(c color.Color) (uint8, uint8, uint8) {
	r, g, b, _ := c.RGBA()
	return uint8(r >> 8), uint8(g >> 8), uint8(b >> 8)
}

// ---- Sixel preview ----
//
// 画像ノード上で Space を押すとモーダルで画像をプレビューする。
// 端末が sixel に対応していれば sixel 形式で原寸表示、未対応なら
// 大きめのクアドラント (アスキーアート) 表示にフォールバックする。

var (
	sixelDetectOnce sync.Once
	sixelDetected   bool
)

// detectSixelSupport は端末の sixel 対応を判定する (1 回キャッシュ)。
//   - 環境変数 LIMNFLOW_SIXEL=1/0 で強制可
//   - そうでなければ DA1 (`\x1b[c`) と CPR (`\x1b[6n`) を投げ、
//     応答パラメータに `4` が含まれているかで判定する
//
// stdin/stdout がターミナルでない場合や応答が取れない場合は false を返す。
// 一時的に raw mode へ切替えるため、bubbletea がターミナルを解放している
// 間に呼び出す前提 (preview コマンドの Run 内など)。
func detectSixelSupport() bool {
	sixelDetectOnce.Do(func() {
		if v := os.Getenv("LIMNFLOW_SIXEL"); v != "" {
			sixelDetected = v == "1" || strings.EqualFold(v, "true") || strings.EqualFold(v, "yes")
			return
		}
		if v := os.Getenv("LIMNFLOW_NO_SIXEL"); v == "1" || strings.EqualFold(v, "true") {
			sixelDetected = false
			return
		}
		inFd := os.Stdin.Fd()
		outFd := os.Stdout.Fd()
		if !xterm.IsTerminal(inFd) || !xterm.IsTerminal(outFd) {
			return
		}
		state, err := xterm.MakeRaw(inFd)
		if err != nil {
			return
		}
		defer xterm.Restore(inFd, state)

		// DA1 のあとに CPR を送ることで、CPR の 'R' が必ず到達することを
		// 利用して読み取り終端を検出する (DA1 だけだと無応答端末で詰まる)。
		if _, err := os.Stdout.WriteString("\x1b[c\x1b[6n"); err != nil {
			return
		}

		done := make(chan []byte, 1)
		go func() {
			buf := make([]byte, 256)
			var collected []byte
			for {
				n, err := os.Stdin.Read(buf)
				if n > 0 {
					collected = append(collected, buf[:n]...)
					if bytes.IndexByte(collected, 'R') != -1 {
						done <- collected
						return
					}
					if len(collected) > 1024 {
						done <- collected
						return
					}
				}
				if err != nil {
					done <- collected
					return
				}
			}
		}()

		var data []byte
		select {
		case data = <-done:
		case <-time.After(400 * time.Millisecond):
			return
		}

		// DA1 応答 `\x1b[?<params>c` を抽出 (CPR の `\x1b[r;cR` と区別する)
		s := string(data)
		for {
			i := strings.Index(s, "\x1b[?")
			if i == -1 {
				return
			}
			rest := s[i+2:]
			end := strings.IndexAny(rest, "cR")
			if end == -1 {
				return
			}
			if rest[end] == 'c' {
				for _, p := range strings.Split(rest[:end], ";") {
					if p == "4" {
						sixelDetected = true
						return
					}
				}
				return
			}
			s = rest[end+1:]
		}
	})
	return sixelDetected
}

// encodeSixel は image.Image を sixel データ列にエンコードする。
// パレットは 216 色の web-safe を使用し、最近傍量子化する。
// 画像は最大 (maxWpx × maxHpx) ピクセルに収まるよう縮小され、アスペクト比は保持される。
func encodeSixel(img image.Image, maxWpx, maxHpx int) []byte {
	bounds := img.Bounds()
	srcW, srcH := bounds.Dx(), bounds.Dy()
	if srcW <= 0 || srcH <= 0 || maxWpx < 1 || maxHpx < 1 {
		return nil
	}

	// アスペクト比維持で (maxWpx × maxHpx) 枠に収める
	dispW := maxWpx
	dispH := maxWpx * srcH / srcW
	if dispH > maxHpx {
		dispH = maxHpx
		dispW = maxHpx * srcW / srcH
	}
	if dispW < 1 {
		dispW = 1
	}
	if dispH < 1 {
		dispH = 1
	}

	pal := color.Palette(palette.WebSafe) // 216 色 (color.RGBA)
	pix := make([]uint8, dispW*dispH)
	used := make([]bool, len(pal))
	for y := 0; y < dispH; y++ {
		sy := bounds.Min.Y + y*srcH/dispH
		for x := 0; x < dispW; x++ {
			sx := bounds.Min.X + x*srcW/dispW
			idx := uint8(pal.Index(img.At(sx, sy)))
			pix[y*dispW+x] = idx
			used[idx] = true
		}
	}

	var buf bytes.Buffer
	buf.WriteString("\x1bPq")
	fmt.Fprintf(&buf, "\"1;1;%d;%d", dispW, dispH)

	// パレット定義 (sixel の R/G/B は 0..100)
	for idx, ok := range used {
		if !ok {
			continue
		}
		c := pal[idx].(color.RGBA)
		r := int(c.R) * 100 / 255
		g := int(c.G) * 100 / 255
		b := int(c.B) * 100 / 255
		fmt.Fprintf(&buf, "#%d;2;%d;%d;%d", idx, r, g, b)
	}

	// 6 行ずつバンド処理
	for y := 0; y < dispH; y += 6 {
		bandH := 6
		if y+bandH > dispH {
			bandH = dispH - y
		}
		// このバンドで使用する色を集計
		bandUsed := make([]bool, len(pal))
		for yy := 0; yy < bandH; yy++ {
			row := pix[(y+yy)*dispW : (y+yy)*dispW+dispW]
			for _, c := range row {
				bandUsed[c] = true
			}
		}

		first := true
		for cIdx, ok := range bandUsed {
			if !ok {
				continue
			}
			if !first {
				buf.WriteByte('$') // CR (バンド先頭へ戻る)
			}
			first = false
			fmt.Fprintf(&buf, "#%d", cIdx)

			// RLE 圧縮しつつ 1 列ずつ 6 ビット sixel 文字を出力
			var prev byte
			count := 0
			flush := func() {
				if count == 0 {
					return
				}
				if count >= 4 {
					fmt.Fprintf(&buf, "!%d", count)
					buf.WriteByte(prev)
				} else {
					for i := 0; i < count; i++ {
						buf.WriteByte(prev)
					}
				}
			}
			for x := 0; x < dispW; x++ {
				bits := byte(0)
				for yy := 0; yy < bandH; yy++ {
					if pix[(y+yy)*dispW+x] == uint8(cIdx) {
						bits |= 1 << uint(yy)
					}
				}
				ch := bits + 0x3F
				if count > 0 && ch == prev {
					count++
				} else {
					flush()
					prev = ch
					count = 1
				}
			}
			flush()
		}
		if y+bandH < dispH {
			buf.WriteByte('-') // 次バンドへ改行
		}
	}

	buf.WriteString("\x1b\\")
	return buf.Bytes()
}

// imagePreviewCmd は tea.Exec 経由で実行する画像プレビューモーダル。
// 端末を bubbletea から解放した状態で sixel もしくはアスキーアート (クアドラント)
// を表示し、Enter (または任意キー) 押下で復帰する。
type imagePreviewCmd struct {
	absPath string
	stdin   io.Reader
	stdout  io.Writer
	stderr  io.Writer
}

func (c *imagePreviewCmd) SetStdin(r io.Reader)  { c.stdin = r }
func (c *imagePreviewCmd) SetStdout(w io.Writer) { c.stdout = w }
func (c *imagePreviewCmd) SetStderr(w io.Writer) { c.stderr = w }

func (c *imagePreviewCmd) Run() error {
	out := c.stdout
	if out == nil {
		out = os.Stdout
	}
	in := c.stdin
	if in == nil {
		in = os.Stdin
	}

	// 画面クリア + カーソル先頭
	fmt.Fprint(out, "\x1b[2J\x1b[H")

	title := "Image preview: " + filepath.Base(c.absPath)
	hint := "Press Enter to close"
	fmt.Fprintln(out, title)
	fmt.Fprintln(out)

	cols, rows, err := xterm.GetSize(os.Stdout.Fd())
	if err != nil || cols <= 0 || rows <= 0 {
		cols, rows = 100, 30
	}

	if detectSixelSupport() {
		f, ferr := os.Open(c.absPath)
		if ferr != nil {
			fmt.Fprintln(out, "Failed to open image:", ferr)
		} else {
			img, _, derr := image.Decode(f)
			f.Close()
			if derr != nil {
				fmt.Fprintln(out, "Failed to decode image:", derr)
			} else {
				// セルピクセル仮定 8×16。タイトル + ヒント + 余白で 6 行確保。
				maxW := (cols - 2) * 8
				maxH := (rows - 6) * 16
				if maxW > 1200 {
					maxW = 1200
				}
				if maxH > 900 {
					maxH = 900
				}
				if maxW < 32 {
					maxW = 32
				}
				if maxH < 32 {
					maxH = 32
				}
				data := encodeSixel(img, maxW, maxH)
				if len(data) > 0 {
					out.Write(data)
					fmt.Fprintln(out)
				} else {
					renderAsciiPreview(out, c.absPath, cols-2, rows-6)
				}
			}
		}
	} else {
		renderAsciiPreview(out, c.absPath, cols-2, rows-6)
	}

	fmt.Fprintln(out)
	fmt.Fprint(out, hint+": ")

	// cooked モードなので Enter まで読めば 1 行受け取れる
	br := bufio.NewReader(in)
	_, _ = br.ReadString('\n')
	return nil
}

// renderAsciiPreview は sixel フォールバック用のアスキーアート (クアドラント) 表示。
// 既存の renderImageQuadrantSized を使ってセル単位の枠に収める。
func renderAsciiPreview(out io.Writer, absPath string, cols, rows int) {
	if cols < 8 {
		cols = 8
	}
	if rows < 4 {
		rows = 4
	}
	lines, _, err := renderImageQuadrantSized(absPath, cols, rows)
	if err != nil {
		fmt.Fprintln(out, "Failed to render image:", err)
		return
	}
	for _, l := range lines {
		fmt.Fprintln(out, l)
	}
}

// previewDoneMsg は imagePreviewCmd 完了時に Update に届くメッセージ。
type previewDoneMsg struct{ err error }

// previewImageCmd は absPath の画像を tea.Exec 経由でプレビューする tea.Cmd を返す。
func previewImageCmd(absPath string) tea.Cmd {
	cmd := &imagePreviewCmd{absPath: absPath}
	return tea.Exec(cmd, func(err error) tea.Msg {
		return previewDoneMsg{err: err}
	})
}

// findResultsMsg は findFilesCmd (Find in Files の非同期検索) 完了時に Update に
// 届くメッセージ。gen が現在の m.findGen と一致しない場合、その結果は入力中に
// 上書きされた古いクエリのものなので Update 側で破棄する。
type findResultsMsg struct {
	gen     int
	results []grepMatch
}

const (
	minFindQueryLen   = 2       // これ未満の文字数では検索を開始しない (ノイズ/負荷対策)
	maxGrepFiles      = 3000    // 1 クエリあたり中身を読みに行く最大ファイル数
	maxGrepLineBytes  = 1 << 20 // 1 行あたりの読み取り上限 (異常に長い行のスキップ用)
	maxGrepFileSize   = 2 << 20 // これを超えるファイルはスキップ (生成物/バイナリ対策)
	maxGrepResultsCap = 500     // 表示前の中間結果の上限 (メモリ/ソートコスト対策)
	maxGrepResultsTop = 8       // 実際に表示する上位件数
)

// findFilesCmd は candidates のファイル内容を query であいまい検索する tea.Cmd を
// 返す。bubbletea が別 goroutine で実行するため、UI をブロックしない。
func findFilesCmd(candidates []string, query string, gen int) tea.Cmd {
	return func() tea.Msg {
		return findResultsMsg{gen: gen, results: grepCandidates(query, candidates)}
	}
}

// grepCandidates は candidates の各ファイルを行単位で読み、query に (大小無視の
// あいまい一致で) マッチする行を集めてスコア降順に返す。バイナリらしきファイル
// (先頭付近に NUL バイトを含む) や巨大すぎるファイルはスキップする。
func grepCandidates(query string, candidates []string) []grepMatch {
	query = strings.TrimSpace(query)
	if len([]rune(query)) < minFindQueryLen {
		return nil
	}
	var results []grepMatch
	scanned := 0
	for _, path := range candidates {
		if scanned >= maxGrepFiles || len(results) >= maxGrepResultsCap {
			break
		}
		info, err := os.Stat(path)
		if err != nil || info.IsDir() || info.Size() == 0 || info.Size() > maxGrepFileSize {
			continue
		}
		scanned++

		f, err := os.Open(path)
		if err != nil {
			continue
		}
		sc := bufio.NewScanner(f)
		sc.Buffer(make([]byte, 64*1024), maxGrepLineBytes)
		lineNo := 0
		for sc.Scan() {
			lineNo++
			line := sc.Text()
			if lineNo == 1 && strings.ContainsRune(line, 0) {
				break // バイナリファイルらしいので以降の行は読まない
			}
			trimmed := strings.TrimSpace(line)
			if trimmed == "" {
				continue
			}
			if score, ok := fuzzyScore(query, trimmed); ok {
				results = append(results, grepMatch{path: path, line: lineNo, text: trimmed, score: score})
				if len(results) >= maxGrepResultsCap {
					break
				}
			}
		}
		f.Close()
	}
	sort.SliceStable(results, func(i, j int) bool {
		return results[i].score > results[j].score
	})
	if len(results) > maxGrepResultsTop {
		results = results[:maxGrepResultsTop]
	}
	return results
}

// ---- TUI Model ----

type Mode int

const (
	ModeNormal Mode = iota
	ModeInsertChild
	ModeInsertSibling
	ModeEdit
	ModeSaveAs
	ModeOpenFile
)

// ViewMode は表示レイアウトの種類を表す。
type ViewMode int

const (
	ViewModeTree ViewMode = iota // 通常のツリー表示
	ViewModeMmap                 // 放射状表示（root を中央に左右へ展開）
)

const maxHistorySize = 50

// limnflowSignaturePrefix は LimnFlow 対応 Markdown ファイルのシグネチャ行先頭。
// 完全形は `<!-- limnflow headers=N -->` (N は 1〜6) で、save() が書き出す。
// load() は限定的な属性解析に対応し、属性なしの旧形式 `<!-- limnflow -->` も認識する。
// コメント行なので通常の Markdown ビューアでは不可視。
const limnflowSignaturePrefix = "<!-- limnflow"

// defaultHeaderLevels はファイル読み込み時にシグネチャから抽出できなかった場合の
// 既定値。1〜6 の範囲で、何階層を `#` 系見出し (depth N 未満) として扱うかを表す。
const (
	minHeaderLevels     = 1
	maxHeaderLevels     = 6
	defaultHeaderLevels = 2
)

// limnflowSigRe は LimnFlow シグネチャ行のマッチャ。属性部分は捕獲する。
var limnflowSigRe = regexp.MustCompile(`<!--\s*limnflow([^>]*)-->`)

// limnflowHeadersAttrRe はシグネチャ属性の `headers=N` 部分を抽出する。
var limnflowHeadersAttrRe = regexp.MustCompile(`headers=(\d+)`)

// mmapPanStep は Mmap 表示で 1 回のキー入力あたり水平パンするカラム数。
const mmapPanStep = 5

// mmapPanStepY は Mmap 表示で 1 回のキー入力あたり垂直パンする行数。
const mmapPanStepY = 2

type historyEntry struct {
	root     NodeData
	cursorID int
	nextID   int
}

// inputSnapshot は編集モーダル (挿入 / 編集) の入力欄状態を保存するスナップショット。
// ノードツリーの undo/redo とは独立した履歴で、モーダルを閉じると破棄される。
type inputSnapshot struct {
	text   string
	cursor int
	anchor int
}

type Model struct {
	root               *Node
	cursor             *Node
	flat               []*Node // visible nodes in order
	cursorIdx          int
	mode               Mode
	input              string
	inputCursor        int // rune index within input
	inputAnchor        int // rune index where edit-modal selection started; -1 = none
	message            string
	msgIsErr           bool
	width              int
	height             int
	nextID             int
	filename           string
	undoStack          []historyEntry
	redoStack          []historyEntry
	inputUndoStack     []inputSnapshot // 編集モーダル入力欄の undo スタック (モーダル終了でクリア)
	inputRedoStack     []inputSnapshot // 編集モーダル入力欄の redo スタック
	selectAnchor       int             // flat index where selection started; -1 = no selection
	savedSnapshot      string          // markdown serialization of the last saved state
	modified           bool
	viewMode           ViewMode
	mmapPanX           int      // Mmap 表示時の水平パン量。正でコンテンツを右にずらす（左側のはみ出し表示）、負で左にずらす（右側のはみ出し表示）
	mmapPanY           int      // Mmap 表示時の垂直パン量。正で下にスクロール（画面下のはみ出し表示）、負で上にスクロール（画面上のはみ出し表示）
	mmapDragLeftDown   bool     // Mmap 表示時に左ボタンが押されている (Press〜Release 間)
	mmapDragActive     bool     // Mmap 表示時にドラッグパン中 (閾値超過後)
	mmapDragStartX     int      // ドラッグ開始時のマウス X 座標
	mmapDragStartY     int      // ドラッグ開始時のマウス Y 座標
	mmapDragBasePanX   int      // ドラッグ開始時の mmapPanX
	mmapDragBasePanY   int      // ドラッグ開始時の mmapPanY
	mmapClickNode      *Node    // 左ボタン押下時のヒットノード。Release 時にドラッグ無しなら選択を確定する
	mmapClickIdx       int      // 左ボタン押下時のヒット index (flat 上)
	focusRoot          *Node    // 非 nil のとき、このノードを可視ルートとしたフォーカスモードで描画する
	focusRootID        int      // フォーカス対象ノードの ID。undo/redo/load 後にポインタを再解決するため別途保持する
	focusPrevView      ViewMode // フォーカス開始直前の viewMode。解除時に復元する。
	confirmQuit        bool     // true のとき未保存変更の破棄確認モーダルを表示する
	confirmFoldPersist bool     // true のとき折り畳み状態のみ変更された終了時に [FOLD] 付与確認モーダルを表示する
	confirmNoSignature bool     // true のとき LimnFlow シグネチャ無しファイルを開いたときの警告モーダルを表示する
	searching          bool     // "/" インクリメンタルサーチ中
	searchQuery        string
	searchStartNode    *Node            // 検索開始時点のカーソルノード。Esc 時の復元先。
	tempExpanded       []*Node          // 検索中のヒットにより一時的に展開したノード (Esc で元に戻す)。
	lastSearchQuery    string           // 最後に Enter で確定された検索語。n/N で再利用する。
	splash             bool             // 起動時スプラッシュを表示中
	splashFrame        int              // スプラッシュアニメーションのフレーム
	emojiPicker        bool             // 編集モーダル中の絵文字ピッカーを表示中
	emojiPickerIdx     int              // 絵文字ピッカーの選択インデックス (emojiList 内)
	linkPicker         bool             // alt+o で開くリンク選択モーダルを表示中
	linkPickerIdx      int              // リンク選択モーダルの選択インデックス
	linkPickerLinks    []linkItem       // 現在のノードから抽出したリンク一覧
	hits               *hitMap          // マウスクリック判定用の行→ノード対応表 (View が更新し Update が参照する)
	hoverNode          *Node            // マウスホバー中のノード (描画で下線スタイルに使う)
	todoMode           int              // TODO パネルの表示状態 (0:非表示 / 1:未完了のみ / 2:全件)。表示中は常にフォーカスを持つ。
	todoCursor         int              // TODO 一覧のカーソル位置 (描画前にクランプされる)
	todoScroll         int              // TODO 一覧のスクロールオフセット (先頭表示行)
	todoSticky         map[*Node]bool   // 未完了フィルタ中に Space でチェックしたノード。パネルを閉じる/フィルタ切替でリセット。誤チェック取り消し用に当該セッション中だけリストへ残す。
	headerLevels       int              // ファイルごとの見出し階層数 (1〜6)。depth < headerLevels が `#` 系、それ以降は bullet。
	headerLevelPicker  bool             // alt+h / Shift+Y で開くヘッダレベル選択モーダルを表示中
	mdCopyPicker       bool             // true のとき headerLevelPicker は Shift+Y の md コピー用 (0〜6 選択可)
	easyMotion         bool             // EasyMotion: f キーで各ノード先頭にラベルを表示し 1〜2 キーで移動
	easyPending        string           // EasyMotion: 1 文字目に押された文字 (ラベル長 2 のとき)
	easyLabelLen       int              // EasyMotion: 各ラベルの長さ (1 または 2)
	easyLabels         map[string]*Node // EasyMotion: ラベル文字列 → 対象ノード
	treeCenterCursor   bool             // tree モードでカーソルを画面中央に追従させるモード (z でトグル)

	// マルチタブ (App) 連携用。Model 自体はタブの存在を知らないため、
	// タブを閉じる/新規タブを開く操作は一旦フラグに立てて App 側に処理を委譲する。
	wantClose       bool   // true のとき、このタブを閉じてよい (App が処理し、最後の 1 枚ならアプリごと終了)
	pendingOpenPath string // ":e" (ModeOpenFile) で確定したパス。空でなければ App が新規タブとして開く
	pendingOpenLine string // ":e" 経由で指定された、開いた直後にカーソルを合わせたい行テキスト (Find in Files 用。空なら無視)

	openFileCandidates []string // ModeOpenFile 突入時に収集した cwd 相対のファイル一覧 (あいまい検索対象)
	openFileSel        int      // openFileMatches() の結果に対する選択インデックス

	// "g" (Find in Files) — ディレクトリ配下のファイル内容をあいまい検索するピッカー。
	findFiles      bool        // ピッカー表示中かどうか
	findQuery      string      // 検索クエリ
	findCursor     int         // findQuery 内のカーソル (rune index)
	findCandidates []string    // 検索対象ファイル一覧 (findFiles 突入時に収集)
	findResults    []grepMatch // 直近の検索結果 (非同期に更新される)
	findSel        int         // findResults に対する選択インデックス
	findGen        int         // 検索クエリの世代。古い非同期結果を破棄するために使う
	findBusy       bool        // 検索コマンド実行中かどうか
}

// fuzzyMatch は fuzzyFilter の結果 1 件分 (候補文字列とスコア)。
type fuzzyMatch struct {
	text  string
	score int
}

// grepMatch は Find in Files 1 件分のヒット (ファイル / 行番号 / 行テキスト)。
type grepMatch struct {
	path  string
	line  int
	text  string
	score int
}

// modalActive は、フローティングモーダルや検索/EasyMotion など、キー入力を
// 専有するオーバーレイが表示中かどうかを返す。App 側のタブ切り替え / ":e" /
// "Q" などグローバル操作は、これが false の間だけ割り込む。
func (m Model) modalActive() bool {
	return m.splash || m.confirmNoSignature || m.confirmQuit || m.confirmFoldPersist ||
		m.searching || m.emojiPicker || m.linkPicker || m.headerLevelPicker || m.findFiles ||
		m.todoMode != todoHidden || m.easyMotion || m.mode != ModeNormal
}

const (
	todoHidden     = 0 // フロートダイアログ非表示
	todoIncomplete = 1 // 未完了のみ表示
	todoAll        = 2 // 完了タスクも含めて表示
)

// hitTarget は描画フレーム上のクリック判定範囲。
// row は画面上の絶対行 (0-indexed)、col0/col1 は [col0, col1) の半開区間。
type hitTarget struct {
	row  int
	col0 int
	col1 int
	node *Node
}

// hitMap は最後にレンダリングしたフレームのクリック判定範囲を保持する。
// Model.View はバリュー受信なのでスライス直書きは反映されないが、ポインタ経由で
// 共有することで Update から参照できる。
type hitMap struct {
	targets []hitTarget
}

// linkItem はノードテキストから抽出した markdown リンク `[label](url)` の情報。
type linkItem struct {
	label string
	url   string
}

// emojiList は編集モーダル中に Ctrl+Shift+\ で開く絵文字ピッカーに表示する
// ユニコード絵文字の一覧。よく使うものを中心にカテゴリ順で並べている。
var emojiList = []string{
	// 表情
	"😀", "😃", "😄", "😁", "😆", "😅", "🤣", "😂",
	"🙂", "🙃", "😉", "😊", "😍", "🥰", "😘", "😎",
	"🤔", "😴", "😪", "😭", "😢", "😡", "😱", "🤯",
	// ジェスチャー / ハート
	"👍", "👎", "👏", "🙌", "🙏", "🤝", "💪", "👀",
	"❤", "🧡", "💛", "💚", "💙", "💜", "🖤", "🤍",
	// 記号 / 注意
	"🔥", "✨", "⭐", "🌟", "💫", "💯", "✅", "❎",
	"❌", "⚠", "❓", "❗", "💡", "📌", "🔖", "🔔",
	// 自然 / 動物
	"🌸", "🌷", "🌹", "🌻", "🍀", "🌱", "🌳", "🌙",
	"🐶", "🐱", "🐰", "🦊", "🐻", "🐼", "🐨", "🐧",
	// 飲食
	"🍎", "🍊", "🍌", "🍉", "🍇", "🍓", "🍰", "🍩",
	"☕", "🍵", "🍺", "🍷", "🍞", "🍙", "🍣", "🍜",
	// 仕事 / IT
	"📱", "💻", "🖥", "⌨", "🖱", "📷", "🎧", "🎮",
	"📚", "📖", "📝", "📅", "📊", "💼", "🎯", "🚀",
}

// ---- Styles ----

// 13 個のカラースロット。テーマで上書き可能。
// 既定値は applyTheme で代入される。
var (
	colorMain     lipgloss.Color // メイン (ロゴ・タイトル・カーソル)
	colorRoot     lipgloss.Color // ルート (root / 強調)
	colorDepth1   lipgloss.Color // 第 1 階層 (depth1 / ラベル)
	colorError    lipgloss.Color // エラー
	colorWarn     lipgloss.Color // 警告 (破棄確認枠)
	colorSuccess  lipgloss.Color // 成功
	colorInfo     lipgloss.Color // 情報 (fold permit 枠)
	colorText     lipgloss.Color // 通常テキスト
	colorSubtext  lipgloss.Color // 薄いテキスト (ヘルプ)
	colorOverlay  lipgloss.Color // さらに薄い (パス / ghost)
	colorSurface1 lipgloss.Color // タイトルバー背景
	colorSurface0 lipgloss.Color // ヘルプ/セレクション背景
	colorBase     lipgloss.Color // カーソル強調時の前景 (main 背景上)
)

var (
	titleStyle              lipgloss.Style
	selectedStyle           lipgloss.Style
	selectionStyle          lipgloss.Style
	rootNodeStyle           lipgloss.Style
	depth1NodeStyle         lipgloss.Style
	normalNodeStyle         lipgloss.Style
	dimStyle                lipgloss.Style
	ghostStyle              lipgloss.Style
	modalBorderStyle        lipgloss.Style
	confirmModalBorderStyle lipgloss.Style
	infoModalBorderStyle    lipgloss.Style
	inputLabelStyle         lipgloss.Style
	inputTextStyle          lipgloss.Style
	helpStyle               lipgloss.Style
	errStyle                lipgloss.Style
	okStyle                 lipgloss.Style
	tabBarStyle             lipgloss.Style
	tabActiveStyle          lipgloss.Style
	tabInactiveStyle        lipgloss.Style
)

// theme は配色テーマのカラースロット定義。
// 値は lipgloss.Color に渡せる文字列 (256 色番号 / "#RRGGBB" / 名前付き色)。
// SplashLogo / SplashSparkle はスプラッシュ画面で循環させる色配列。
type theme struct {
	Main     string
	Root     string
	Depth1   string
	Error    string
	Warn     string
	Success  string
	Info     string
	Text     string
	Subtext  string
	Overlay  string
	Surface1 string
	Surface0 string
	Base     string

	SplashLogo    []string // ロゴをカラム + フレームで循環させる色配列
	SplashSparkle []string // きらめき (sparkle) の色配列
}

// themeDark は Neovim 0.10+ 標準テーマ (background=dark) 準拠のプリセット。
// パレットは Nvim{Dark,Light}* (NvimDarkGray1〜4 / NvimLight* / NvimDarkCyan など) に準拠。
var themeDark = theme{
	Main:     "#a6dbff", // NvimLightBlue
	Root:     "#4fd6be", // Neovim ブランドのティール
	Depth1:   "#8cf8f7", // NvimLightCyan
	Error:    "#ffc0b9", // NvimLightRed
	Warn:     "#fce094", // NvimLightYellow
	Success:  "#b3f6c0", // NvimLightGreen
	Info:     "#a6dbff", // NvimLightBlue
	Text:     "#e0e2ea", // NvimLightGray2
	Subtext:  "#9b9ea4", // NvimLightGray4
	Overlay:  "#4f5258", // NvimDarkGray4
	Surface1: "#2c2e33", // NvimDarkGray3
	Surface0: "#14161b", // NvimDarkGray2
	Base:     "#07080d", // NvimDarkGray1

	// ティール → シアン → ブルー → グリーン → イエロー → レッド の波形。
	SplashLogo: []string{
		"#4fd6be", "#73e5cf", "#8cf8f7", "#a6dbff", "#a6dbff", "#b3f6c0", "#fce094", "#ffc0b9",
		"#ffc0b9", "#fce094", "#b3f6c0", "#a6dbff", "#8cf8f7", "#4fd6be", "#73e5cf", "#a6dbff",
	},
	SplashSparkle: []string{
		"#4fd6be", "#8cf8f7", "#a6dbff", "#b3f6c0", "#fce094", "#ffc0b9", "#e0e2ea",
	},
}

// themeLight は Neovim 0.10+ 標準テーマ (background=light) 準拠のプリセット。
var themeLight = theme{
	Main:     "#004c73", // NvimDarkBlue
	Root:     "#007373", // NvimDarkCyan
	Depth1:   "#005523", // NvimDarkGreen
	Error:    "#590008", // NvimDarkRed
	Warn:     "#6b5300", // NvimDarkYellow
	Success:  "#005523", // NvimDarkGreen
	Info:     "#004c73", // NvimDarkBlue
	Text:     "#07080d", // NvimDarkGray1
	Subtext:  "#4f5258", // NvimDarkGray4
	Overlay:  "#9b9ea4", // NvimLightGray4
	Surface1: "#c4c6cd", // NvimLightGray3
	Surface0: "#e0e2ea", // NvimLightGray2
	Base:     "#eef1f8", // NvimLightGray1

	// 暗色寄りパレットによる同形の波形。
	SplashLogo: []string{
		"#007373", "#005523", "#005523", "#004c73", "#004c73", "#6b5300", "#590008", "#590008",
		"#590008", "#6b5300", "#005523", "#004c73", "#007373", "#005523", "#004c73", "#007373",
	},
	SplashSparkle: []string{
		"#007373", "#005523", "#004c73", "#6b5300", "#590008", "#4f5258",
	},
}

// themePresets は設定ファイルで指定可能なプリセット名 → theme のマップ。
// 名前は小文字で比較する。
var themePresets = map[string]theme{
	"dark":  themeDark,
	"light": themeLight,
}

// applyTheme は与えられた theme をグローバルなカラー / スタイルへ適用する。
// 各色を再代入し、それを参照するスタイルを再構築する。
func applyTheme(t theme) {
	colorMain = lipgloss.Color(t.Main)
	colorRoot = lipgloss.Color(t.Root)
	colorDepth1 = lipgloss.Color(t.Depth1)
	colorError = lipgloss.Color(t.Error)
	colorWarn = lipgloss.Color(t.Warn)
	colorSuccess = lipgloss.Color(t.Success)
	colorInfo = lipgloss.Color(t.Info)
	colorText = lipgloss.Color(t.Text)
	colorSubtext = lipgloss.Color(t.Subtext)
	colorOverlay = lipgloss.Color(t.Overlay)
	colorSurface1 = lipgloss.Color(t.Surface1)
	colorSurface0 = lipgloss.Color(t.Surface0)
	colorBase = lipgloss.Color(t.Base)
	updateCodeAnsi()

	titleStyle = lipgloss.NewStyle().
		Background(colorSurface1).
		Foreground(colorMain).
		Bold(true).
		Padding(0, 1)

	selectedStyle = lipgloss.NewStyle().
		Background(colorMain).
		Foreground(colorBase).
		Bold(true)

	selectionStyle = lipgloss.NewStyle().
		Background(colorSurface1).
		Foreground(colorText)

	rootNodeStyle = lipgloss.NewStyle().
		Foreground(colorRoot).
		Bold(true)

	depth1NodeStyle = lipgloss.NewStyle().
		Foreground(colorMain).
		Bold(true)

	normalNodeStyle = lipgloss.NewStyle().
		Foreground(colorText)

	dimStyle = lipgloss.NewStyle().
		Foreground(colorOverlay)

	ghostStyle = lipgloss.NewStyle().
		Foreground(colorOverlay).
		Faint(true)

	modalBorderStyle = lipgloss.NewStyle().
		Border(lipgloss.RoundedBorder()).
		BorderForeground(colorMain).
		Padding(0, 1)

	confirmModalBorderStyle = lipgloss.NewStyle().
		Border(lipgloss.RoundedBorder()).
		BorderForeground(colorWarn).
		Padding(0, 1)

	infoModalBorderStyle = lipgloss.NewStyle().
		Border(lipgloss.RoundedBorder()).
		BorderForeground(colorInfo).
		Padding(0, 1)

	inputLabelStyle = lipgloss.NewStyle().
		Foreground(colorDepth1).
		Bold(true)

	inputTextStyle = lipgloss.NewStyle().
		Foreground(colorText)

	helpStyle = lipgloss.NewStyle().
		Background(colorSurface0).
		Foreground(colorSubtext).
		Padding(0, 1)

	errStyle = lipgloss.NewStyle().
		Foreground(colorError)

	okStyle = lipgloss.NewStyle().
		Foreground(colorSuccess)

	tabBarStyle = lipgloss.NewStyle().
		Background(colorSurface0)

	tabActiveStyle = lipgloss.NewStyle().
		Background(colorMain).
		Foreground(colorBase).
		Bold(true).
		Padding(0, 1)

	tabInactiveStyle = lipgloss.NewStyle().
		Background(colorSurface0).
		Foreground(colorSubtext).
		Padding(0, 1)

	// スプラッシュロゴ / きらめきの色はテーマ側で定義された波形を採用する。
	splashLogoColors = t.SplashLogo
	splashSparkleColors = t.SplashSparkle
}

func init() {
	// パッケージ初期化時点で既定テーマを適用しておく。
	// 設定ファイルでテーマ指定があれば main() で再適用される。
	applyTheme(themeDark)
}

// ---- Initialization ----

func newModel(filename string) Model {
	root := &Node{
		ID:       1,
		Text:     "New Content",
		Expanded: true,
	}
	m := Model{
		root:         root,
		cursor:       root,
		nextID:       1,
		filename:     filename,
		selectAnchor: -1,
		inputAnchor:  -1,
		hits:         &hitMap{},
		headerLevels: defaultHeaderLevels,
		viewMode:     ViewModeMmap,
	}
	m.buildFlat()
	m.savedSnapshot = m.serializeTree()
	return m
}

// effectiveRoot はカレントの可視ルートを返す。フォーカスモード中は focusRoot、
// 通常時は実際のツリールート。表示・操作系のロジックはここを基点にする。
func (m *Model) effectiveRoot() *Node {
	if m.focusRoot != nil {
		return m.focusRoot
	}
	return m.root
}

// buildFlat rebuilds the ordered slice of visible nodes and syncs cursorIdx.
func (m *Model) buildFlat() {
	m.flat = nil
	var visit func(*Node)
	visit = func(n *Node) {
		m.flat = append(m.flat, n)
		if n.Expanded {
			for _, child := range n.Children {
				visit(child)
			}
		}
	}
	visit(m.effectiveRoot())

	for i, n := range m.flat {
		if n == m.cursor {
			m.cursorIdx = i
			return
		}
	}
	m.cursorIdx = 0
	if len(m.flat) > 0 {
		m.cursor = m.flat[0]
	}
}

// ---- Undo/Redo ----

func (m *Model) snapshot() historyEntry {
	return historyEntry{
		root:     nodeToData(m.root),
		cursorID: m.cursor.ID,
		nextID:   m.nextID,
	}
}

// pushHistory saves the current state before a mutating operation.
func (m *Model) pushHistory() {
	m.undoStack = append(m.undoStack, m.snapshot())
	if len(m.undoStack) > maxHistorySize {
		m.undoStack = m.undoStack[1:]
	}
	m.redoStack = nil
}

func (m *Model) restoreEntry(e historyEntry) {
	m.root = dataToNode(e.root, nil)
	m.nextID = e.nextID
	m.cursor = m.root
	if found := findNodeByID(m.root, e.cursorID); found != nil {
		m.cursor = found
	}
	// フォーカスモード中は ID で再解決し直す。再構築されたツリーから対応ノードが
	// 見つからなければフォーカスは解除する。
	if m.focusRootID != 0 {
		if found := findNodeByID(m.root, m.focusRootID); found != nil {
			m.focusRoot = found
		} else {
			m.focusRoot = nil
			m.focusRootID = 0
		}
	}
	m.buildFlat()
}

func (m *Model) undo() {
	if len(m.undoStack) == 0 {
		m.message = "Nothing to undo"
		m.msgIsErr = true
		return
	}
	m.redoStack = append(m.redoStack, m.snapshot())
	e := m.undoStack[len(m.undoStack)-1]
	m.undoStack = m.undoStack[:len(m.undoStack)-1]
	m.restoreEntry(e)
	m.modified = m.serializeTree() != m.savedSnapshot
	m.message = "Undo"
	m.msgIsErr = false
}

func (m *Model) redo() {
	if len(m.redoStack) == 0 {
		m.message = "Nothing to redo"
		m.msgIsErr = true
		return
	}
	m.undoStack = append(m.undoStack, m.snapshot())
	e := m.redoStack[len(m.redoStack)-1]
	m.redoStack = m.redoStack[:len(m.redoStack)-1]
	m.restoreEntry(e)
	m.modified = m.serializeTree() != m.savedSnapshot
	m.message = "Redo"
	m.msgIsErr = false
}

// snapshotInput は現在の入力欄状態を inputSnapshot として返す。
func (m *Model) snapshotInput() inputSnapshot {
	return inputSnapshot{text: m.input, cursor: m.inputCursor, anchor: m.inputAnchor}
}

// resetInputHistory は編集モーダル用 undo/redo スタックをクリアする。
// モーダルを開く / 閉じる際に呼ぶ。
func (m *Model) resetInputHistory() {
	m.inputUndoStack = nil
	m.inputRedoStack = nil
}

// pushInputHistory は入力欄を変更する操作の直前に呼び、現在状態を undo スタックへ積む。
// redo スタックは破棄される。
func (m *Model) pushInputHistory() {
	m.inputUndoStack = append(m.inputUndoStack, m.snapshotInput())
	if len(m.inputUndoStack) > maxHistorySize {
		m.inputUndoStack = m.inputUndoStack[1:]
	}
	m.inputRedoStack = nil
}

// inputUndo は入力欄を 1 つ前の状態に戻す。現在状態は redo スタックへ積む。
func (m *Model) inputUndo() {
	if len(m.inputUndoStack) == 0 {
		return
	}
	m.inputRedoStack = append(m.inputRedoStack, m.snapshotInput())
	e := m.inputUndoStack[len(m.inputUndoStack)-1]
	m.inputUndoStack = m.inputUndoStack[:len(m.inputUndoStack)-1]
	m.input = e.text
	m.inputCursor = e.cursor
	m.inputAnchor = e.anchor
}

// inputRedo は直前に undo した入力欄状態を戻す。現在状態は undo スタックへ積む。
func (m *Model) inputRedo() {
	if len(m.inputRedoStack) == 0 {
		return
	}
	m.inputUndoStack = append(m.inputUndoStack, m.snapshotInput())
	e := m.inputRedoStack[len(m.inputRedoStack)-1]
	m.inputRedoStack = m.inputRedoStack[:len(m.inputRedoStack)-1]
	m.input = e.text
	m.inputCursor = e.cursor
	m.inputAnchor = e.anchor
}

func findNodeByID(n *Node, id int) *Node {
	if n.ID == id {
		return n
	}
	for _, child := range n.Children {
		if found := findNodeByID(child, id); found != nil {
			return found
		}
	}
	return nil
}

// ---- Copy/Paste ----

// topLevelSelectionNodes returns pointers to the top-level nodes of the current
// selection (or just the cursor node when there is no active selection).
// "Top-level" means a node whose parent is not itself in the selection — i.e.
// the minimal set that covers the selection without double-counting descendants.
func (m *Model) topLevelSelectionNodes() []*Node {
	if m.selectAnchor == -1 {
		return []*Node{m.cursor}
	}
	lo, hi := m.selectAnchor, m.cursorIdx
	if lo > hi {
		lo, hi = hi, lo
	}
	inSel := make(map[*Node]bool, hi-lo+1)
	for i := lo; i <= hi; i++ {
		inSel[m.flat[i]] = true
	}
	var result []*Node
	for i := lo; i <= hi; i++ {
		n := m.flat[i]
		if !inSel[n.Parent] {
			result = append(result, n)
		}
	}
	return result
}

// copySelection returns NodeData for the top-level nodes of the current selection
// (or just the cursor node when there is no active selection).
func (m *Model) copySelection() []NodeData {
	nodes := m.topLevelSelectionNodes()
	result := make([]NodeData, 0, len(nodes))
	for _, n := range nodes {
		result = append(result, nodeToData(n))
	}
	return result
}

// parseClipboardNodes reconstructs Node trees from indented plain text
// (the inverse of nodesToText). Each indentation step (leading spaces or tabs)
// introduces a child level. "- " / "* " bullet markers are stripped; blank
// lines are ignored. 行末に半角スペース 2 個 (markdown のハードブレーク) が
// 付いた行の次行は、インデントが同じか深ければ同一ノードの継続行として連結し、
// 改行を含むノードをコピー & ペーストしても階層が崩れないようにする。
// The returned top-level nodes have Parent == nil; their
// descendants have Parent set to their in-tree parent. IDs are allocated from
// m.nextID and every node is created with Expanded = true.
func (m *Model) parseClipboardNodes(text string) []*Node {
	// Excel など表形式データ (TSV) は markdown テーブルへ整形して 1 ノードにまとめる。
	if rows, ok := detectTSV(text); ok {
		m.nextID++
		return []*Node{{ID: m.nextID, Text: tsvToMarkdownTable(rows), Expanded: true}}
	}
	type frame struct {
		node   *Node
		indent int
	}
	var stack []frame
	var top []*Node
	// 直前に確定したノードとその行のインデント幅。継続行はこのノードへ連結する。
	var lastNode *Node
	lastIndent := 0
	// 直前の行がハードブレーク (行末に半角スペース 2 個) で終わっていたか。
	contPending := false

	for _, raw := range strings.Split(text, "\n") {
		line := strings.TrimRight(raw, "\r")
		trimmed := strings.TrimLeft(line, " \t")
		indent := len(line) - len(trimmed)
		isBlank := trimmed == ""
		// 継続行の判定は「直前行がハードブレーク」かつ「インデントが直前ノード以上」。
		// 空行かどうかより先に判定する — ノード内部の空行もハードブレーク後は
		// インデント幅の空白だけの行として書き出されるため、ここで先に拾わないと
		// 単なる区切りの空行と区別できず消えてしまう。
		// 判定後に、この行が次行の継続元になるかを更新する。
		isCont := contPending && lastNode != nil && indent >= lastIndent
		contPending = strings.HasSuffix(line, "  ")
		if isCont {
			lastNode.Text += "\n" + strings.TrimRight(trimmed, " \t")
			continue
		}
		if isBlank {
			// ノード区切りの空行 (継続対象外)。
			continue
		}

		if strings.HasPrefix(trimmed, "- ") || strings.HasPrefix(trimmed, "* ") {
			trimmed = strings.TrimSpace(trimmed[2:])
		} else {
			trimmed = strings.TrimRight(trimmed, " \t")
		}
		if trimmed == "" {
			contPending = false
			continue
		}

		for len(stack) > 0 && stack[len(stack)-1].indent >= indent {
			stack = stack[:len(stack)-1]
		}

		m.nextID++
		n := &Node{ID: m.nextID, Text: trimmed, Expanded: true}
		if len(stack) == 0 {
			top = append(top, n)
		} else {
			parent := stack[len(stack)-1].node
			n.Parent = parent
			parent.Children = append(parent.Children, n)
		}
		stack = append(stack, frame{node: n, indent: indent})
		lastNode = n
		lastIndent = indent
	}
	return top
}

// nodesToMarkdown は NodeData サブツリー群を markdown 形式 (serializeTree と
// 同等) に整形して返す。headerLevels (1〜6) はトップレベルから何階層を `#` 系
// 見出しとして扱うかを指定する。それより深い階層はインデント付き bullet。
// 改行を含むノードはハンギングインデントで継続行を出力する。
func nodesToMarkdown(nodes []NodeData, headerLevels int) string {
	// コピー用途では 0 (=見出しなし、全行 bullet) も許容する。
	if headerLevels < 0 {
		headerLevels = 0
	} else if headerLevels > maxHeaderLevels {
		headerLevels = maxHeaderLevels
	}
	var sb strings.Builder
	writeBody := func(body string, leader, contIndent string) {
		lines := strings.Split(body, "\n")
		trail := ""
		if len(lines) > 1 {
			trail = "  "
		}
		sb.WriteString(leader + lines[0] + trail + "\n")
		for i, l := range lines[1:] {
			suffix := trail
			if i == len(lines)-2 {
				suffix = ""
			}
			sb.WriteString(contIndent + l + suffix + "\n")
		}
	}
	var write func(d NodeData, depth int)
	write = func(d NodeData, depth int) {
		body := d.Text
		if !d.Expanded && len(d.Children) > 0 {
			body = body + " " + foldTag
		}
		switch {
		case depth < headerLevels:
			leader := strings.Repeat("#", depth+1) + " "
			contIndent := strings.Repeat(" ", len(leader))
			if depth > 0 {
				sb.WriteString("\n")
			}
			writeBody(body, leader, contIndent)
		default:
			bulletIndent := strings.Repeat("  ", depth-headerLevels)
			writeBody(body, bulletIndent+"- ", bulletIndent+"  ")
		}
		for _, child := range d.Children {
			write(child, depth+1)
		}
	}
	for i, n := range nodes {
		if i > 0 {
			sb.WriteString("\n")
		}
		write(n, 0)
	}
	return strings.TrimRight(sb.String(), "\n")
}

// nodesToText converts a slice of NodeData subtrees to an indented plain-text
// representation suitable for pasting into other applications.
// 改行を含むノードは継続行をノードと同じインデントに揃え、行末に半角スペース
// 2 個 (markdown のハードブレーク) を付けて出力する。これにより貼り付け時に
// 1 ノードとして復元でき、ツリー構造が崩れない。
func nodesToText(nodes []NodeData) string {
	var sb strings.Builder
	var write func(d NodeData, indent int)
	write = func(d NodeData, indent int) {
		pad := strings.Repeat("  ", indent)
		lines := strings.Split(d.Text, "\n")
		for i, l := range lines {
			suffix := "  "
			if i == len(lines)-1 {
				suffix = ""
			}
			sb.WriteString(pad + l + suffix + "\n")
		}
		for _, child := range d.Children {
			write(child, indent+1)
		}
	}
	for _, n := range nodes {
		write(n, 0)
	}
	return strings.TrimRight(sb.String(), "\n")
}

// toUTF16LE encodes s as UTF-16 LE with a BOM prefix.
// This avoids a dependency on encoding/utf16 from the standard library.
func toUTF16LE(s string) []byte {
	var buf bytes.Buffer
	buf.WriteByte(0xFF) // BOM (little-endian marker)
	buf.WriteByte(0xFE)
	for _, r := range s {
		if r < 0x10000 {
			buf.WriteByte(byte(r))
			buf.WriteByte(byte(r >> 8))
		} else {
			// Encode as surrogate pair.
			r -= 0x10000
			high := uint16(0xD800 + (r>>10)&0x3FF)
			low := uint16(0xDC00 + r&0x3FF)
			buf.WriteByte(byte(high))
			buf.WriteByte(byte(high >> 8))
			buf.WriteByte(byte(low))
			buf.WriteByte(byte(low >> 8))
		}
	}
	return buf.Bytes()
}

// stripBOM removes all U+FEFF (byte-order mark / zero-width no-break space)
// occurrences from s. Clipboard sources on Windows/WSL2 and some IMEs can
// inject BOMs mid-stream as well as at the head, so we strip globally.
func stripBOM(s string) string {
	if !strings.ContainsRune(s, '\ufeff') {
		return s
	}
	return strings.ReplaceAll(s, "\ufeff", "")
}

// writeSystemClipboard writes text to the system clipboard.
// On WSL2, clip.exe is used with UTF-16 LE + BOM to avoid encoding corruption.
func writeSystemClipboard(text string) error {
	if _, ok := os.LookupEnv("WSL_DISTRO_NAME"); ok {
		// clip.exe interprets plain UTF-8 as the system code page (e.g. CP932),
		// so we encode as UTF-16 LE with BOM instead.
		buf := bytes.NewBuffer(toUTF16LE(text))
		cmd := exec.Command("clip.exe")
		cmd.Stdin = buf
		return cmd.Run()
	}
	return clipboard.WriteAll(text)
}

// readSystemClipboard reads text from the system clipboard.
// On WSL2, PowerShell is used to avoid encoding issues.
func readSystemClipboard() (string, error) {
	if _, ok := os.LookupEnv("WSL_DISTRO_NAME"); ok {
		text, err := readClipboardWSL()
		return stripBOM(text), err
	}
	text, err := clipboard.ReadAll()
	return stripBOM(text), err
}

func readClipboardWSL() (string, error) {
	// 1. win32yank.exe — near-instant (common in WSL2 neovim setups).
	if out, err := exec.Command("win32yank.exe", "-o", "--lf").Output(); err == nil {
		return strings.TrimRight(string(out), "\n"), nil
	}

	// 2. Choose PowerShell executable: pwsh.exe (Core) starts faster than powershell.exe.
	ps := "powershell.exe"
	if _, err := exec.LookPath("pwsh.exe"); err == nil {
		ps = "pwsh.exe"
	}
	out, err := exec.Command(
		ps, "-NoProfile", "-NonInteractive", "-Command",
		"[Console]::OutputEncoding = [System.Text.Encoding]::UTF8; Get-Clipboard",
	).Output()
	if err != nil {
		return "", err
	}
	text := strings.ReplaceAll(string(out), "\r\n", "\n")
	return strings.TrimRight(text, "\n"), nil
}

// readClipboardImagePNG はシステムクリップボードから画像を取得し PNG として
// destPath に保存する。クリップボードに画像が無い、または取得方法が利用できない
// 場合はエラーを返す。
//   - Windows: PowerShell の System.Windows.Forms.Clipboard を使う
//   - WSL2: PowerShell の System.Windows.Forms.Clipboard を使う (wslpath で変換)
//   - Linux X11: xclip -selection clipboard -t image/png -o
//   - Linux Wayland: wl-paste --type image/png
func readClipboardImagePNG(destPath string) error {
	// WSL2 (Windows のクリップボードへ PowerShell でアクセスする)
	if _, ok := os.LookupEnv("WSL_DISTRO_NAME"); ok {
		return readClipboardImageWSL(destPath)
	}
	// Native Windows (PowerShell / cmd 上で動かす場合)
	if runtime.GOOS == "windows" {
		return readClipboardImageWindows(destPath)
	}
	// Wayland
	if _, ok := os.LookupEnv("WAYLAND_DISPLAY"); ok {
		if _, err := exec.LookPath("wl-paste"); err == nil {
			return runClipboardCmdToFile(destPath, exec.Command("wl-paste", "--type", "image/png"))
		}
	}
	// X11
	if _, err := exec.LookPath("xclip"); err == nil {
		return runClipboardCmdToFile(destPath, exec.Command("xclip", "-selection", "clipboard", "-t", "image/png", "-o"))
	}
	if _, err := exec.LookPath("wl-paste"); err == nil {
		return runClipboardCmdToFile(destPath, exec.Command("wl-paste", "--type", "image/png"))
	}
	return fmt.Errorf("no clipboard image tool available (need xclip / wl-paste)")
}

// runClipboardCmdToFile はコマンドの標準出力を destPath に書き込む。
// stderr に何か出ているか出力が空ならエラーを返す。
func runClipboardCmdToFile(destPath string, cmd *exec.Cmd) error {
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		if stderr.Len() > 0 {
			return fmt.Errorf("%v: %s", err, strings.TrimSpace(stderr.String()))
		}
		return err
	}
	if len(out) == 0 {
		return fmt.Errorf("clipboard does not contain an image")
	}
	return os.WriteFile(destPath, out, 0o644)
}

// readClipboardImageWSL は WSL2 上で Windows クリップボードから画像を取得する。
// PowerShell に System.Windows.Forms.Clipboard.GetImage() でビットマップを取得させ、
// PNG として直接 destPath に保存する。Linux 側のパスを Windows 側パスへ変換するために
// wslpath を使用する。
func readClipboardImageWSL(destPath string) error {
	abs, err := filepath.Abs(destPath)
	if err != nil {
		return err
	}
	winPath, err := exec.Command("wslpath", "-w", abs).Output()
	if err != nil {
		return fmt.Errorf("wslpath failed: %w", err)
	}
	return savePNGViaPowerShell(strings.TrimSpace(string(winPath)), destPath)
}

// readClipboardImageWindows は native Windows (PowerShell / cmd など) 上で
// 動作している場合に、Windows クリップボードから画像を取得して PNG 保存する。
func readClipboardImageWindows(destPath string) error {
	abs, err := filepath.Abs(destPath)
	if err != nil {
		return err
	}
	return savePNGViaPowerShell(abs, abs)
}

// savePNGViaPowerShell は PowerShell に System.Windows.Forms.Clipboard.GetImage()
// でクリップボード画像を取得させ、winPath (PowerShell から見たパス) に PNG 保存する。
// statPath は保存後の検証 (Go 側から見える同一ファイルのパス) に使う。
func savePNGViaPowerShell(winPath, statPath string) error {
	// PowerShell スクリプト内のシングルクォートをエスケープする
	escaped := strings.ReplaceAll(winPath, "'", "''")

	ps := "powershell.exe"
	if _, err := exec.LookPath("pwsh.exe"); err == nil {
		ps = "pwsh.exe"
	}
	script := `Add-Type -AssemblyName System.Windows.Forms;` +
		`Add-Type -AssemblyName System.Drawing;` +
		`$img = [System.Windows.Forms.Clipboard]::GetImage();` +
		`if ($img -eq $null) { Write-Error 'no image'; exit 2 };` +
		`$img.Save('` + escaped + `', [System.Drawing.Imaging.ImageFormat]::Png);`

	cmd := exec.Command(ps, "-NoProfile", "-NonInteractive", "-Command", script)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if strings.Contains(msg, "no image") {
			return fmt.Errorf("clipboard does not contain an image")
		}
		if msg != "" {
			return fmt.Errorf("%v: %s", err, msg)
		}
		return err
	}
	if info, err := os.Stat(statPath); err != nil || info.Size() == 0 {
		return fmt.Errorf("clipboard image save produced empty file")
	}
	return nil
}

// openWithDefaultApp は OS の標準アプリでファイルを開く。
//   - WSL2: explorer.exe + wslpath で Windows 側既定アプリへ委譲
//   - macOS: open
//   - Linux: xdg-open
//   - Windows: rundll32 (cmd start ではなく) ではなく cmd /c start
//
// 子プロセスは detached で起動 (TUI のスタンダードストリームに干渉させない)。
func openWithDefaultApp(path string) error {
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	if _, err := os.Stat(abs); err != nil {
		return err
	}
	if _, ok := os.LookupEnv("WSL_DISTRO_NAME"); ok {
		winPath, werr := exec.Command("wslpath", "-w", abs).Output()
		if werr != nil {
			return fmt.Errorf("wslpath failed: %w", werr)
		}
		w := strings.TrimSpace(string(winPath))
		// explorer.exe は終了コード 1 を返すことがあるが起動自体は成功するので無視する。
		_ = exec.Command("explorer.exe", w).Start()
		return nil
	}
	switch runtime.GOOS {
	case "darwin":
		return exec.Command("open", abs).Start()
	case "windows":
		return exec.Command("cmd", "/c", "start", "", abs).Start()
	default: // linux, bsd, etc.
		if _, err := exec.LookPath("xdg-open"); err == nil {
			return exec.Command("xdg-open", abs).Start()
		}
		return fmt.Errorf("no opener available (install xdg-utils)")
	}
}

// pastedImageNamePrefix はクリップボード画像を保存するときのファイル名プレフィックス。
// タイムスタンプ付きで一意なファイル名を生成する。
const pastedImageNamePrefix = "img-"

// pasteClipboardImage はシステムクリップボードから画像を取り出し、編集中の md
// ファイルと同じ階層に img-yyyymmdd-HHMMSS.SSS.png として保存する。
// 成功時は保存ファイル名 (ディレクトリを含まないベース名) を返す。
// 編集中ファイル名が未設定 (新規 / 未保存) の場合は呼び出し側で事前に弾くこと。
func (m *Model) pasteClipboardImage() (string, error) {
	if m.filename == "" {
		return "", fmt.Errorf("file is unsaved")
	}
	now := time.Now()
	name := fmt.Sprintf("%s%s.%03d.png",
		pastedImageNamePrefix,
		now.Format("20060102-150405"),
		now.Nanosecond()/1_000_000)
	dir := filepath.Dir(m.filename)
	full := filepath.Join(dir, name)
	if err := readClipboardImagePNG(full); err != nil {
		return "", err
	}
	return name, nil
}

// foldTag はマークダウン中でノードを折り畳み状態として指示する目印。
// 読み込み時に検出されるとそのノードの子要素は折り畳まれた状態で表示される。
// 保存時は折り畳まれた状態のノード (子を持ち !Expanded) に自動付加される。
const foldTag = "[FOLD]"

// stripFoldTag は text 内のすべての [FOLD] を除去し、各行ごとに連続する空白を
// 1 つに畳んで行末の空白をトリムする。改行そのものは温存する。タグが 1 つでも
// 含まれていたかを第 2 戻り値で返す。
func stripFoldTag(text string) (string, bool) {
	if !strings.Contains(text, foldTag) {
		return text, false
	}
	cleaned := strings.ReplaceAll(text, foldTag, " ")
	lines := strings.Split(cleaned, "\n")
	for i, l := range lines {
		lines[i] = strings.TrimRight(strings.Join(strings.Fields(l), " "), " ")
	}
	return strings.TrimSpace(strings.Join(lines, "\n")), true
}

// nodeFirstLine は node の 1 行目 (改行直前まで) を返す。
func nodeFirstLine(n *Node) string {
	if n == nil {
		return ""
	}
	t := n.Text
	if i := strings.IndexByte(t, '\n'); i >= 0 {
		return t[:i]
	}
	return t
}

// isTodoNode は node の 1 行目が markdown チェックボックス (`[ ]` / `[x]` / `[X]`)
// で始まるかどうかを返す。TODO 一覧の収集に使う。
func isTodoNode(n *Node) bool {
	t := nodeFirstLine(n)
	return strings.HasPrefix(t, "[ ]") || strings.HasPrefix(t, "[x]") || strings.HasPrefix(t, "[X]")
}

// collectTodos はサブツリー全体を走査し、チェックボックス始まりのノードを順序保持で返す。
// includeDone が false の場合はチェック済み (`[x]` / `[X]`) を除外するが、
// sticky に含まれるノードは未完了フィルタ中であっても残す (誤チェック直後の取り消し操作のため)。
func collectTodos(root *Node, includeDone bool, sticky map[*Node]bool) []*Node {
	var out []*Node
	var walk func(*Node)
	walk = func(n *Node) {
		if n == nil {
			return
		}
		if isTodoNode(n) && (includeDone || !isCheckedNode(n) || sticky[n]) {
			out = append(out, n)
		}
		for _, c := range n.Children {
			walk(c)
		}
	}
	walk(root)
	return out
}

// toggleTodoChecked は node の先頭 `[ ]` を `[x]` に、`[x]`/`[X]` を `[ ]` に
// 反転する。先頭がチェックボックスでない場合は何もしない。
func toggleTodoChecked(n *Node) {
	if n == nil {
		return
	}
	text := n.Text
	rest := ""
	if i := strings.IndexByte(text, '\n'); i >= 0 {
		rest = text[i:]
		text = text[:i]
	}
	switch {
	case strings.HasPrefix(text, "[ ]"):
		text = "[x]" + text[3:]
	case strings.HasPrefix(text, "[x]"), strings.HasPrefix(text, "[X]"):
		text = "[ ]" + text[3:]
	default:
		return
	}
	n.Text = text + rest
}

// isCheckedNode は node の 1 行目が markdown のチェック済みチェックボックス
// (`[x]` / `[X]`) で始まるかどうかを返す。tree / mmap の描画で取り消し線を
// 適用するか判定するのに使う。
func isCheckedNode(n *Node) bool {
	if n == nil {
		return false
	}
	t := n.Text
	if i := strings.IndexByte(t, '\n'); i >= 0 {
		t = t[:i]
	}
	return strings.HasPrefix(t, "[x]") || strings.HasPrefix(t, "[X]")
}

// nodeMarkdownText はマークダウンに書き出すときのノードテキストを返す。
// 折り畳み状態の親ノードには " [FOLD]" を付加して永続化する。
func nodeMarkdownText(n *Node) string {
	if !n.Expanded && len(n.Children) > 0 {
		return n.Text + " " + foldTag
	}
	return n.Text
}

// serializeTree returns the markdown representation of the current tree,
// identical to what save() writes to disk.
// ノードテキストに改行が含まれる場合は 2 行目以降を継続行としてテキスト開始列に
// ハンギングインデントで書き出す (読み込み時に同一ノードへ結合される)。
func (m *Model) serializeTree() string {
	var sb strings.Builder
	writeBody := func(body string, leader, contIndent string) {
		lines := strings.Split(body, "\n")
		// 複数行ノードは各行末尾に半角スペース 2 個を付けて
		// markdown プレビュー時にも改行が保持されるようにする。
		trail := ""
		if len(lines) > 1 {
			trail = "  "
		}
		sb.WriteString(leader + lines[0] + trail + "\n")
		for i, l := range lines[1:] {
			suffix := trail
			if i == len(lines)-2 {
				suffix = ""
			}
			sb.WriteString(contIndent + l + suffix + "\n")
		}
	}
	headerLevels := m.headerLevels
	if headerLevels < minHeaderLevels {
		headerLevels = defaultHeaderLevels
	} else if headerLevels > maxHeaderLevels {
		headerLevels = maxHeaderLevels
	}
	var write func(n *Node, depth int)
	write = func(n *Node, depth int) {
		body := nodeMarkdownText(n)
		switch {
		case depth < headerLevels:
			leader := strings.Repeat("#", depth+1) + " "
			contIndent := strings.Repeat(" ", len(leader))
			if depth > 0 {
				sb.WriteString("\n")
			}
			writeBody(body, leader, contIndent)
		default:
			bulletIndent := strings.Repeat("  ", depth-headerLevels)
			writeBody(body, bulletIndent+"- ", bulletIndent+"  ")
		}
		for _, child := range n.Children {
			write(child, depth+1)
		}
	}
	write(m.root, 0)
	return sb.String()
}

// ---- Move ----

// selectionGroup returns the parent node and the [startIdx, endIdx] range
// in parent.Children that corresponds to the current cursor or selection.
// Returns ok=false when the operation is not valid (e.g. root selected,
// different parents across selection).
func (m *Model) selectionGroup() (parent *Node, startIdx, endIdx int, ok bool) {
	if m.selectAnchor == -1 {
		// Single node: just the cursor.
		p := m.cursor.Parent
		if p == nil {
			return nil, 0, 0, false
		}
		for i, child := range p.Children {
			if child == m.cursor {
				return p, i, i, true
			}
		}
		return nil, 0, 0, false
	}

	// Multi-selection: gather top-level nodes (parent not in selection set).
	lo, hi := m.selectAnchor, m.cursorIdx
	if lo > hi {
		lo, hi = hi, lo
	}
	inSel := make(map[*Node]bool, hi-lo+1)
	for i := lo; i <= hi; i++ {
		inSel[m.flat[i]] = true
	}
	var topLevel []*Node
	for i := lo; i <= hi; i++ {
		n := m.flat[i]
		if !inSel[n.Parent] {
			topLevel = append(topLevel, n)
		}
	}
	if len(topLevel) == 0 {
		return nil, 0, 0, false
	}
	sharedParent := topLevel[0].Parent
	if sharedParent == nil {
		return nil, 0, 0, false
	}
	for _, n := range topLevel[1:] {
		if n.Parent != sharedParent {
			return nil, 0, 0, false
		}
	}

	// Find contiguous range in sharedParent.Children.
	topSet := make(map[*Node]bool, len(topLevel))
	for _, n := range topLevel {
		topSet[n] = true
	}
	first, last := -1, -1
	for i, child := range sharedParent.Children {
		if topSet[child] {
			if first == -1 {
				first = i
			}
			last = i
		}
	}
	// Verify contiguity.
	for i := first; i <= last; i++ {
		if !topSet[sharedParent.Children[i]] {
			return nil, 0, 0, false
		}
	}
	return sharedParent, first, last, true
}

func (m *Model) moveNodeUp() {
	parent, start, end, ok := m.selectionGroup()
	if !ok {
		m.message = "Cannot move: select siblings sharing the same parent"
		m.msgIsErr = true
		return
	}
	if start == 0 {
		return // already at top
	}
	// Save anchor node by pointer so we can restore the selection index after buildFlat.
	var anchorNode *Node
	if m.selectAnchor != -1 {
		anchorNode = m.flat[m.selectAnchor]
	}
	m.pushHistory()
	m.modified = true
	above := parent.Children[start-1]
	for i := start; i <= end; i++ {
		parent.Children[i-1] = parent.Children[i]
	}
	parent.Children[end] = above
	m.buildFlat()
	if anchorNode != nil {
		for i, n := range m.flat {
			if n == anchorNode {
				m.selectAnchor = i
				break
			}
		}
	}
}

func (m *Model) moveNodeDown() {
	parent, start, end, ok := m.selectionGroup()
	if !ok {
		m.message = "Cannot move: select siblings sharing the same parent"
		m.msgIsErr = true
		return
	}
	if end == len(parent.Children)-1 {
		return // already at bottom
	}
	var anchorNode *Node
	if m.selectAnchor != -1 {
		anchorNode = m.flat[m.selectAnchor]
	}
	m.pushHistory()
	m.modified = true
	below := parent.Children[end+1]
	for i := end; i >= start; i-- {
		parent.Children[i+1] = parent.Children[i]
	}
	parent.Children[start] = below
	m.buildFlat()
	if anchorNode != nil {
		for i, n := range m.flat {
			if n == anchorNode {
				m.selectAnchor = i
				break
			}
		}
	}
}

// moveNodeOut promotes the selected nodes one level up: they become siblings of
// their current parent, inserted immediately after it. 子孫はそのまま付いていく。
func (m *Model) moveNodeOut() {
	parent, start, end, ok := m.selectionGroup()
	if !ok {
		m.message = "Cannot move: select siblings sharing the same parent"
		m.msgIsErr = true
		return
	}
	grand := parent.Parent
	if grand == nil || parent == m.effectiveRoot() {
		// フォーカスモード中は focusRoot を超えて外側へは出せない。
		m.message = "Cannot move out: already at top level"
		m.msgIsErr = true
		return
	}
	parentIdx := -1
	for i, c := range grand.Children {
		if c == parent {
			parentIdx = i
			break
		}
	}
	if parentIdx < 0 {
		return
	}
	var anchorNode *Node
	if m.selectAnchor != -1 {
		anchorNode = m.flat[m.selectAnchor]
	}
	m.pushHistory()
	m.modified = true

	moved := make([]*Node, end-start+1)
	copy(moved, parent.Children[start:end+1])
	parent.Children = append(parent.Children[:start], parent.Children[end+1:]...)
	for _, n := range moved {
		n.Parent = grand
	}
	insertAt := parentIdx + 1
	newChildren := make([]*Node, 0, len(grand.Children)+len(moved))
	newChildren = append(newChildren, grand.Children[:insertAt]...)
	newChildren = append(newChildren, moved...)
	newChildren = append(newChildren, grand.Children[insertAt:]...)
	grand.Children = newChildren

	m.buildFlat()
	if anchorNode != nil {
		for i, n := range m.flat {
			if n == anchorNode {
				m.selectAnchor = i
				break
			}
		}
	}
}

// moveNodeIn demotes the selected nodes one level down: they become the last
// children of the previous sibling. 子孫はそのまま付いていく。
func (m *Model) moveNodeIn() {
	parent, start, end, ok := m.selectionGroup()
	if !ok {
		m.message = "Cannot move: select siblings sharing the same parent"
		m.msgIsErr = true
		return
	}
	if start == 0 {
		m.message = "Cannot move in: no previous sibling"
		m.msgIsErr = true
		return
	}
	var anchorNode *Node
	if m.selectAnchor != -1 {
		anchorNode = m.flat[m.selectAnchor]
	}
	m.pushHistory()
	m.modified = true

	newParent := parent.Children[start-1]
	moved := make([]*Node, end-start+1)
	copy(moved, parent.Children[start:end+1])
	parent.Children = append(parent.Children[:start], parent.Children[end+1:]...)
	for _, n := range moved {
		n.Parent = newParent
	}
	newParent.Children = append(newParent.Children, moved...)
	newParent.Expanded = true

	m.buildFlat()
	if anchorNode != nil {
		for i, n := range m.flat {
			if n == anchorNode {
				m.selectAnchor = i
				break
			}
		}
	}
}

// depth はノードの可視深さを返す。stop が非 nil の場合はそのノードを深さ 0 として扱う
// (フォーカスモードで focusRoot を実質ルートとみなして prefix/depth を計算するため)。
func depth(n, stop *Node) int {
	d := 0
	for n != stop && n.Parent != nil {
		d++
		n = n.Parent
	}
	return d
}

// treePrefix returns the box-drawing prefix for a node based on its position.
// stop が非 nil の場合は、その祖先より上は辿らず、stop の直下から prefix を組み立てる。
func treePrefix(n, stop *Node) string {
	if n.Parent == nil || n == stop {
		return ""
	}

	// Build path from root's children down to n
	var path []*Node
	cur := n
	for cur != stop && cur.Parent != nil {
		path = append([]*Node{cur}, path...)
		cur = cur.Parent
	}

	prefix := ""
	for i, node := range path {
		isLast := isLastChild(node)
		if i == len(path)-1 {
			// Final connector
			if isLast {
				prefix += "└── "
			} else {
				prefix += "├── "
			}
		} else {
			// Continuation line
			if isLast {
				prefix += "    "
			} else {
				prefix += "│   "
			}
		}
	}
	return prefix
}

func isLastChild(n *Node) bool {
	p := n.Parent
	if p == nil || len(p.Children) == 0 {
		return false
	}
	return p.Children[len(p.Children)-1] == n
}

// insertionPrefix computes the tree-drawing prefix for a ghost node that will
// be inserted as a child of parent. isLast indicates whether the ghost will be
// the last sibling among its siblings. stop が非 nil の場合は、その祖先までしか
// 辿らない (フォーカスモードで focusRoot を実質ルートとみなすため)。
func insertionPrefix(parent *Node, isLast bool, stop *Node) string {
	if parent == nil {
		return ""
	}
	// Collect the path from root down to parent (same as treePrefix continuation).
	var path []*Node
	cur := parent
	for cur != stop && cur.Parent != nil {
		path = append([]*Node{cur}, path...)
		cur = cur.Parent
	}
	prefix := ""
	for _, node := range path {
		if isLastChild(node) {
			prefix += "    "
		} else {
			prefix += "│   "
		}
	}
	if isLast {
		prefix += "└── "
	} else {
		prefix += "├── "
	}
	return prefix
}

// ---- bubbletea interface ----

// splashTickMsg はスプラッシュアニメーションを 1 フレーム進めるための tick。
type splashTickMsg time.Time

func splashTick() tea.Cmd {
	return tea.Tick(100*time.Millisecond, func(t time.Time) tea.Msg {
		return splashTickMsg(t)
	})
}

func (m Model) Init() tea.Cmd {
	if m.splash {
		return splashTick()
	}
	return nil
}

func (m Model) Update(msg tea.Msg) (tea.Model, tea.Cmd) {
	switch msg := msg.(type) {
	case tea.WindowSizeMsg:
		m.width = msg.Width
		m.height = msg.Height
	case splashTickMsg:
		if m.splash {
			m.splashFrame++
			return m, splashTick()
		}
		return m, nil
	case previewDoneMsg:
		if msg.err != nil {
			m.message = "Preview failed: " + msg.err.Error()
			m.msgIsErr = true
		}
		return m, nil
	case findResultsMsg:
		// 入力中に上書きされた古いクエリの結果は破棄する。
		if msg.gen == m.findGen {
			m.findResults = msg.results
			m.findBusy = false
			m.findSel = 0
		}
		return m, nil
	case tea.MouseMsg:
		return m.updateMouse(msg)
	case tea.KeyMsg:
		if m.splash {
			return m.updateSplash(msg)
		}
		if m.confirmNoSignature {
			return m.updateConfirmNoSignature(msg)
		}
		if m.confirmQuit {
			return m.updateConfirmQuit(msg)
		}
		if m.confirmFoldPersist {
			return m.updateConfirmFoldPersist(msg)
		}
		if m.searching {
			return m.updateSearch(msg)
		}
		if m.emojiPicker {
			return m.updateEmojiPicker(msg)
		}
		if m.findFiles {
			return m.updateFindFiles(msg)
		}
		if m.linkPicker {
			return m.updateLinkPicker(msg)
		}
		if m.headerLevelPicker {
			return m.updateHeaderLevelPicker(msg)
		}
		if m.todoMode != todoHidden && m.mode == ModeNormal {
			return m.updateTodo(msg)
		}
		if m.easyMotion && m.mode == ModeNormal {
			return m.updateEasyMotion(msg)
		}
		if m.mode == ModeNormal {
			return m.updateNormal(msg)
		}
		return m.updateInput(msg)
	}
	return m, nil
}

// updateSplash handles key input during the startup splash screen.
// y/Y/Enter starts editing; n/N/Esc/q/Ctrl+C quits the app.
func (m Model) updateSplash(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "y", "Y", "enter":
		m.splash = false
		return m, nil
	case "n", "N", "esc", "q", "ctrl+c":
		m.wantClose = true
		return m, nil
	}
	return m, nil
}

// updateMouse は MouseMsg を処理する。左クリックでカーソル移動、
// ホイールで上下移動、移動イベントでホバーノードの追跡を行う。
// スプラッシュ・モーダル・編集モード中は無視する。
func (m Model) updateMouse(msg tea.MouseMsg) (tea.Model, tea.Cmd) {
	if m.splash || m.confirmNoSignature || m.confirmQuit || m.confirmFoldPersist ||
		m.searching || m.emojiPicker || m.linkPicker || m.headerLevelPicker || m.findFiles || m.mode != ModeNormal {
		if m.hoverNode != nil {
			m.hoverNode = nil
		}
		return m, nil
	}

	// ホバー追跡: ボタン押下中の motion も含めて、ポインタ位置のノードを記録する。
	// 該当ノードが無い場合は nil に戻す。クリック処理の前に更新しておく。
	if msg.Action == tea.MouseActionMotion || msg.Button == tea.MouseButtonNone {
		newHover := m.lookupHit(msg.X, msg.Y)
		if newHover != m.hoverNode {
			m.hoverNode = newHover
		}
	}

	// Mmap 表示の左ボタンはドラッグでパン操作する。Press で候補を保留し、
	// 閾値を超えた Motion でドラッグ開始、Release でドラッグ中なら何もせず終了、
	// そうでなければクリックとしてノード選択する。
	if m.viewMode == ViewModeMmap && msg.Button == tea.MouseButtonLeft {
		switch msg.Action {
		case tea.MouseActionPress:
			m.mmapDragLeftDown = true
			m.mmapDragActive = false
			m.mmapDragStartX = msg.X
			m.mmapDragStartY = msg.Y
			m.mmapDragBasePanX = m.mmapPanX
			m.mmapDragBasePanY = m.mmapPanY
			m.mmapClickNode = nil
			if node := m.lookupHit(msg.X, msg.Y); node != nil {
				for i, n := range m.flat {
					if n == node {
						m.mmapClickNode = n
						m.mmapClickIdx = i
						break
					}
				}
			}
			return m, nil
		case tea.MouseActionMotion:
			if !m.mmapDragLeftDown {
				return m, nil
			}
			dx := msg.X - m.mmapDragStartX
			dy := msg.Y - m.mmapDragStartY
			if !m.mmapDragActive {
				// 1 セル以上の動きでドラッグ開始 (X は横幅が狭いセル前提で 2 とする)。
				if dx >= 2 || dx <= -2 || dy >= 1 || dy <= -1 {
					m.mmapDragActive = true
					m.mmapClickNode = nil // クリック確定をキャンセル
				}
			}
			if m.mmapDragActive {
				m.mmapPanX = m.mmapDragBasePanX + dx
				m.mmapPanY = m.mmapDragBasePanY - dy
			}
			return m, nil
		case tea.MouseActionRelease:
			wasDrag := m.mmapDragActive
			m.mmapDragLeftDown = false
			m.mmapDragActive = false
			if !wasDrag && m.mmapClickNode != nil {
				m.cursorIdx = m.mmapClickIdx
				m.cursor = m.mmapClickNode
				m.selectAnchor = -1
				m.message = ""
				// 手動パンをリセットして autoPan に任せ、選択ノードが中央寄せされた
				// 位置で再描画されるようにする。
				m.mmapPanX = 0
				m.mmapPanY = 0
			}
			m.mmapClickNode = nil
			return m, nil
		}
		return m, nil
	}

	switch msg.Button {
	case tea.MouseButtonWheelUp:
		if msg.Action != tea.MouseActionPress {
			return m, nil
		}
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(-1)
		} else if m.cursorIdx > 0 {
			m.cursorIdx--
		}
		if m.cursorIdx < len(m.flat) {
			m.cursor = m.flat[m.cursorIdx]
		}
		m.selectAnchor = -1
		m.message = ""
		return m, nil
	case tea.MouseButtonWheelDown:
		if msg.Action != tea.MouseActionPress {
			return m, nil
		}
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(1)
		} else if m.cursorIdx < len(m.flat)-1 {
			m.cursorIdx++
		}
		if m.cursorIdx < len(m.flat) {
			m.cursor = m.flat[m.cursorIdx]
		}
		m.selectAnchor = -1
		m.message = ""
		return m, nil
	case tea.MouseButtonLeft:
		if msg.Action != tea.MouseActionPress {
			return m, nil
		}
		// ヒット判定は前フレームの描画結果に基づくので、押下イベントのみ処理する。
		if node := m.lookupHit(msg.X, msg.Y); node != nil {
			for i, n := range m.flat {
				if n == node {
					m.cursorIdx = i
					m.cursor = n
					m.selectAnchor = -1
					m.message = ""
					return m, nil
				}
			}
		}
	}
	return m, nil
}

// lookupHit は前フレームで描画されたヒット領域から (x, y) を含むノードを返す。
// 該当が無ければ nil。
func (m Model) lookupHit(x, y int) *Node {
	if m.hits == nil {
		return nil
	}
	for _, t := range m.hits.targets {
		if y == t.row && x >= t.col0 && x < t.col1 {
			return t.node
		}
	}
	return nil
}

// updateTodo は TODO フロートパネル表示中のキー入力を処理する。
//   - alt+T: 未完了のみ ↔ 完了含む の 2 段階トグル (パネルは閉じない)
//   - Esc: パネルを閉じてメイン画面へ戻る
//   - Enter: カーソル位置のノードへジャンプし、パネルを閉じる
//   - j/k(↓↑) / g/G: 項目移動
//   - Space: チェック状態をトグル (未完了フィルタ中は対象が消えるためカーソルをクランプ)
func (m Model) updateTodo(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	m.message = ""

	switch msg.String() {
	case "alt+t", "alt+T", "alt+shift+t":
		// 未完了のみ ↔ 完了含む の 2 通りを行き来する。フィルタ切替は「リスト
		// 表示切り替え」に該当するため、sticky をリセットして表示を更新する。
		if m.todoMode == todoAll {
			m.todoMode = todoIncomplete
		} else {
			m.todoMode = todoAll
		}
		m.todoSticky = nil
		return m, nil
	case "esc":
		m.todoMode = todoHidden
		m.todoSticky = nil
		return m, nil
	}

	items := collectTodos(m.root, m.todoMode == todoAll, m.todoSticky)
	switch msg.String() {
	case "enter":
		if m.todoCursor >= 0 && m.todoCursor < len(items) {
			target := items[m.todoCursor]
			// 祖先を展開して対象を可視化してから flat を再構築し、カーソルを移す。
			for p := target.Parent; p != nil; p = p.Parent {
				if !p.Expanded {
					p.Expanded = true
				}
			}
			m.buildFlat()
			m.moveCursorTo(target)
			m.selectAnchor = -1
		}
		m.todoMode = todoHidden
		m.todoSticky = nil
		return m, nil
	case "j", "down":
		if len(items) > 0 {
			m.todoCursor++
			if m.todoCursor >= len(items) {
				m.todoCursor = len(items) - 1
			}
		}
	case "k", "up":
		if m.todoCursor > 0 {
			m.todoCursor--
		}
	case "g", "home":
		m.todoCursor = 0
	case "G", "end":
		if len(items) > 0 {
			m.todoCursor = len(items) - 1
		}
	case " ", "space":
		if m.todoCursor >= 0 && m.todoCursor < len(items) {
			target := items[m.todoCursor]
			m.pushHistory()
			m.modified = true
			toggleTodoChecked(target)
			if m.todoMode == todoIncomplete {
				// 誤チェック取り消しのため、当該セッション中はチェック済みでも
				// 一覧に残す。再度 Space で未チェックに戻したら sticky からも外す。
				if isCheckedNode(target) {
					if m.todoSticky == nil {
						m.todoSticky = make(map[*Node]bool)
					}
					m.todoSticky[target] = true
				} else if m.todoSticky != nil {
					delete(m.todoSticky, target)
				}
				newItems := collectTodos(m.root, false, m.todoSticky)
				if m.todoCursor >= len(newItems) {
					m.todoCursor = len(newItems) - 1
				}
				if m.todoCursor < 0 {
					m.todoCursor = 0
				}
			}
		}
	}
	return m, nil
}

// updateEasyMotion は EasyMotion 中のキー入力を処理する。
// 1〜2 文字でラベルが完成すれば該当ノードへカーソル移動し、
// Esc あるいはラベルに無い文字でキャンセルする。
func (m Model) updateEasyMotion(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	key := msg.String()
	if key == "esc" || key == "ctrl+c" || key == "q" {
		m.exitEasyMotion()
		return m, nil
	}
	// ラベルに使う 1 文字キー以外はキャンセル。
	if len([]rune(key)) != 1 || !strings.ContainsRune(easyMotionChars, []rune(key)[0]) {
		m.exitEasyMotion()
		return m, nil
	}
	candidate := m.easyPending + key
	if m.easyLabelLen == 1 {
		if target, ok := m.easyLabels[candidate]; ok {
			m.moveCursorTo(target)
		}
		m.exitEasyMotion()
		return m, nil
	}
	// labelLen == 2
	if len(candidate) == 1 {
		// 1 文字目: 該当ラベル接頭辞が存在するか確認。なければキャンセル。
		hasPrefix := false
		for lbl := range m.easyLabels {
			if strings.HasPrefix(lbl, candidate) {
				hasPrefix = true
				break
			}
		}
		if !hasPrefix {
			m.exitEasyMotion()
			return m, nil
		}
		m.easyPending = candidate
		return m, nil
	}
	// 2 文字目: ラベル完成。
	if target, ok := m.easyLabels[candidate]; ok {
		m.moveCursorTo(target)
	}
	m.exitEasyMotion()
	return m, nil
}

func (m Model) updateNormal(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	m.message = ""

	// alt+T で TODO フロートダイアログを開き、フォーカスを移す。既定では
	// 未完了のみ表示で開く。(以後のフィルタ切替は updateTodo 側で行う)。
	// alt+H でヘッダレベル選択モーダルを開く。
	switch msg.String() {
	case "alt+t", "alt+T", "alt+shift+t":
		m.todoMode = todoIncomplete
		m.todoCursor = 0
		m.todoScroll = 0
		m.todoSticky = nil
		return m, nil
	case "alt+h", "alt+H", "alt+shift+h":
		m.headerLevelPicker = true
		return m, nil
	case "f":
		// EasyMotion: 各ノードの先頭にラベルを表示し、1〜2 キーで対象ノードへ移動。
		m.enterEasyMotion()
		return m, nil
	case "z":
		// カーソル位置を画面中央へ揃える。mmap は手動パンをゼロに戻して
		// 自動センタリングロジックに委ねる (1 回押し動作)。
		// tree は センタリングモードをトグルする — 一度押すと以後のカーソル
		// 移動でも常に画面中央に追従し、再度押すと通常のスクロールに戻る。
		if m.viewMode == ViewModeMmap {
			m.mmapPanX = 0
			m.mmapPanY = 0
		} else {
			m.treeCenterCursor = !m.treeCenterCursor
			if m.treeCenterCursor {
				m.message = "Center cursor: on"
			} else {
				m.message = "Center cursor: off"
			}
			m.msgIsErr = false
		}
		return m, nil
	}

	// Shift+navigation: extend or start selection without clearing it.
	switch msg.String() {
	case "shift+up", "K":
		if m.selectAnchor == -1 {
			m.selectAnchor = m.cursorIdx
		}
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(-1)
		} else if m.cursorIdx > 0 {
			m.cursorIdx--
		}
		m.cursor = m.flat[m.cursorIdx]
		return m, nil
	case "shift+down", "J":
		if m.selectAnchor == -1 {
			m.selectAnchor = m.cursorIdx
		}
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(1)
		} else if m.cursorIdx < len(m.flat)-1 {
			m.cursorIdx++
		}
		m.cursor = m.flat[m.cursorIdx]
		return m, nil
	case "ctrl+k":
		m.moveNodeUp()
		return m, nil
	case "ctrl+j":
		m.moveNodeDown()
		return m, nil
	case "ctrl+h", "ctrl+left":
		// Mmap の左パネル側ではカーソル基準の左右が反転しているため、
		// h/l と同様に ^h/^l の作用も入れ替える（^h → 子階層、^l → 親階層）。
		if m.viewMode == ViewModeMmap && m.mmapPanelSide() == "left" {
			m.moveNodeIn()
		} else {
			m.moveNodeOut()
		}
		return m, nil
	case "ctrl+l", "ctrl+right":
		if m.viewMode == ViewModeMmap && m.mmapPanelSide() == "left" {
			m.moveNodeOut()
		} else {
			m.moveNodeIn()
		}
		return m, nil
	case "y":
		// Read selection before clearing it.
		nodes := m.copySelection()
		text := nodesToText(nodes)
		if err := writeSystemClipboard(text); err != nil {
			m.message = fmt.Sprintf("Copied %d node(s) (system clipboard unavailable: %v)", len(nodes), err)
			m.msgIsErr = true
		} else {
			m.message = fmt.Sprintf("Copied %d node(s)", len(nodes))
			m.msgIsErr = false
		}
		m.selectAnchor = -1
		return m, nil
	case "Y":
		// Markdown コピーは毎回ヘッダレベルを尋ねる。picker を開いてキー入力を待つ。
		// 選択範囲は picker 完了/キャンセル時に応じてクリアする。
		m.headerLevelPicker = true
		m.mdCopyPicker = true
		return m, nil
	case "d", "x":
		// Delete cursor or all top-level nodes of the selection.
		// フォーカスモード中は focusRoot も削除禁止 (可視ルートが消えると表示が壊れるため)。
		effRoot := m.effectiveRoot()
		targets := m.topLevelSelectionNodes()
		var deletable []*Node
		for _, n := range targets {
			if n != m.root && n != effRoot {
				deletable = append(deletable, n)
			}
		}
		if len(deletable) == 0 {
			m.message = "Cannot delete the root node"
			m.msgIsErr = true
			m.selectAnchor = -1
			return m, nil
		}
		data := make([]NodeData, 0, len(deletable))
		for _, n := range deletable {
			data = append(data, nodeToData(n))
		}
		_ = writeSystemClipboard(nodesToText(data))
		m.pushHistory()
		m.modified = true
		for _, n := range deletable {
			m.deleteNode(n)
		}
		m.buildFlat()
		m.selectAnchor = -1
		m.msgIsErr = false
		m.message = fmt.Sprintf("Deleted %d node(s)", len(deletable))
		return m, nil
	}

	// All other keys clear the selection.
	m.selectAnchor = -1

	switch msg.String() {
	case "ctrl+c", "q":
		// フォーカスモード中の q は終了ではなくフォーカス解除に割り当てる。
		// ctrl+c は従来通り終了系として残す (緊急脱出用)。
		if msg.String() == "q" && m.focusRoot != nil {
			m.focusRoot = nil
			m.focusRootID = 0
			m.viewMode = m.focusPrevView
			m.mmapPanX = 0
			m.mmapPanY = 0
			m.selectAnchor = -1
			m.buildFlat()
			m.message = ""
			return m, nil
		}
		if m.modified {
			m.confirmQuit = true
			m.message = ""
			return m, nil
		}
		// 本文変更は無いが折り畳み状態だけ変わっている場合は、
		// [FOLD] を付与して永続化するか尋ねる。未保存ファイルはスキップ。
		if m.filename != "" && m.serializeTree() != m.savedSnapshot {
			m.confirmFoldPersist = true
			m.message = ""
			return m, nil
		}
		m.wantClose = true
		return m, nil

	case "up", "k":
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(-1)
			m.cursor = m.flat[m.cursorIdx]
		} else if m.cursorIdx > 0 {
			m.cursorIdx--
			m.cursor = m.flat[m.cursorIdx]
		}

	case "down", "j":
		if m.viewMode == ViewModeMmap {
			m.cursorIdx = m.mmapMoveIdx(1)
			m.cursor = m.flat[m.cursorIdx]
		} else if m.cursorIdx < len(m.flat)-1 {
			m.cursorIdx++
			m.cursor = m.flat[m.cursorIdx]
		}

	// 同一階層 (同じ親を持つ兄弟) ノードへカーソル移動。tree / mmap 共通。
	// mmap では左右パネルをまたがず、同じパネル側の兄弟のみを辿る。
	case "ctrl+p":
		m.cursorIdx = m.siblingMoveIdx(-1)
		m.cursor = m.flat[m.cursorIdx]

	case "ctrl+n":
		m.cursorIdx = m.siblingMoveIdx(1)
		m.cursor = m.flat[m.cursorIdx]

	case "alt+o":
		// カーソル位置のノードに markdown リンクが含まれていれば、
		// OS 既定のアプリで開く。複数ある場合は選択ピッカーを表示する。
		links := extractLinks(m.cursor.Text)
		if len(links) == 0 {
			m.message = "No link on this node"
			m.msgIsErr = true
			return m, nil
		}
		if len(links) == 1 {
			if err := openURL(links[0].url, m.filename); err != nil {
				m.message = "Open failed: " + err.Error()
				m.msgIsErr = true
				return m, nil
			}
			m.message = "Opened: " + links[0].url
			m.msgIsErr = false
			return m, nil
		}
		m.linkPicker = true
		m.linkPickerIdx = 0
		m.linkPickerLinks = links
		return m, nil

	case "alt+p":
		// カーソル位置のノードに markdown 画像リンクが含まれていれば
		// OS 既定の画像ビューアでプレビューする。
		path := extractImagePath(m.cursor.Text)
		if path == "" {
			m.message = "No image link on this node"
			m.msgIsErr = true
			return m, nil
		}
		abs := resolveImagePath(m.filename, path)
		if err := openWithDefaultApp(abs); err != nil {
			m.message = "Open failed: " + err.Error()
			m.msgIsErr = true
			return m, nil
		}
		m.message = "Opened: " + filepath.Base(abs)
		m.msgIsErr = false
		return m, nil

	case "alt+v":
		// クリップボードに画像があれば保存し、参照する markdown 画像リンクを
		// 子ノードとして追加する。md ファイル未保存の場合は警告して中止。
		if m.filename == "" {
			m.message = "Save the file first to paste clipboard images"
			m.msgIsErr = true
			return m, nil
		}
		name, err := m.pasteClipboardImage()
		if err != nil {
			m.message = "Image paste failed: " + err.Error()
			m.msgIsErr = true
			return m, nil
		}
		linkText := "![img](./" + name + ")"
		m.pushHistory()
		m.modified = true
		m.nextID++
		newN := &Node{
			ID:       m.nextID,
			Text:     linkText,
			Parent:   m.cursor,
			Expanded: true,
		}
		m.cursor.Children = append(m.cursor.Children, newN)
		m.cursor.Expanded = true
		m.buildFlat()
		m.moveCursorTo(newN)
		m.message = "Pasted image: " + name
		m.msgIsErr = false
		return m, nil

	case "tab", "o":
		// Add child node
		m.mode = ModeInsertChild
		m.input = ""
		m.inputCursor = 0
		m.inputAnchor = -1
		m.resetInputHistory()
		m.cursor.Expanded = true
		m.buildFlat()

	case "enter", "a":
		// Add sibling node
		// フォーカスモード中は focusRoot も「実質ルート」として兄弟追加禁止。
		if m.cursor == m.root || m.cursor == m.effectiveRoot() {
			m.message = "Cannot add a sibling to the root node"
			m.msgIsErr = true
		} else {
			m.mode = ModeInsertSibling
			m.input = ""
			m.inputCursor = 0
			m.inputAnchor = -1
			m.resetInputHistory()
		}

	case "i":
		// Edit current node
		m.mode = ModeEdit
		m.input = m.cursor.Text
		m.inputCursor = len([]rune(m.cursor.Text))
		m.inputAnchor = -1
		m.resetInputHistory()

	case "p", "P":
		text, err := readSystemClipboard()
		if err != nil {
			m.message = "Cannot read system clipboard: " + err.Error()
			m.msgIsErr = true
			break
		}
		newNodes := m.parseClipboardNodes(text)
		if len(newNodes) == 0 {
			m.message = "System clipboard is empty"
			m.msgIsErr = true
			break
		}
		m.pushHistory()
		m.modified = true
		if msg.String() == "p" || m.cursor == m.root || m.cursor == m.effectiveRoot() {
			// p: paste as children of current node.
			for _, n := range newNodes {
				n.Parent = m.cursor
			}
			m.cursor.Children = append(m.cursor.Children, newNodes...)
			m.cursor.Expanded = true
			m.message = fmt.Sprintf("Pasted %d node(s) as child", len(newNodes))
		} else {
			// P: paste as siblings after current node.
			parent := m.cursor.Parent
			for _, n := range newNodes {
				n.Parent = parent
			}
			for i, child := range parent.Children {
				if child == m.cursor {
					tail := make([]*Node, len(parent.Children[i+1:]))
					copy(tail, parent.Children[i+1:])
					parent.Children = append(parent.Children[:i+1], newNodes...)
					parent.Children = append(parent.Children, tail...)
					break
				}
			}
			m.message = fmt.Sprintf("Pasted %d node(s) as sibling", len(newNodes))
		}
		m.msgIsErr = false
		m.buildFlat()

	case "u":
		m.undo()

	case "ctrl+r":
		m.redo()

	case "/":
		// インクリメンタルサーチ開始。Esc で復元できるよう開始ノードを保存。
		m.searching = true
		m.searchQuery = ""
		m.searchStartNode = m.cursor
		m.tempExpanded = nil
		m.message = ""

	case "n":
		// 最後に確定した検索語で次のマッチへ進む。
		m.searchNext(1)

	case "N":
		// 最後に確定した検索語で前のマッチへ戻る (Shift+n)。
		m.searchNext(-1)

	case " ":
		// 画像リンクを含むノード上では sixel/アスキーアートのプレビューを開く。
		// それ以外は通常の expand/collapse トグル。
		if path := extractImagePath(m.cursor.Text); path != "" {
			abs := resolveImagePath(m.filename, path)
			if _, err := os.Stat(abs); err != nil {
				m.message = "Image not found: " + abs
				m.msgIsErr = true
				return m, nil
			}
			return m, previewImageCmd(abs)
		}
		if len(m.cursor.Children) > 0 {
			m.cursor.Expanded = !m.cursor.Expanded
			m.buildFlat()
		}

	case "s":
		// Save — 保存先が未設定なら Save As モーダルでパスを尋ねる。
		if m.filename == "" {
			m.mode = ModeSaveAs
			m.input = ""
			m.inputCursor = 0
			m.inputAnchor = -1
			m.resetInputHistory()
			m.message = ""
			return m, nil
		}
		if err := m.save(); err != nil {
			m.message = "Save failed: " + err.Error()
			m.msgIsErr = true
		} else {
			m.message = "Saved → " + m.filename
			m.msgIsErr = false
		}

	case ":":
		// ファイルを開く (vim の :e 相当)。パスは bash 風の Tab 補完と、
		// fzf 風のあいまい検索 (↑/↓ で候補選択) の両方に対応する。
		// 実際のタブ生成/切り替えは App 側 (pendingOpenPath) が行う。
		m.mode = ModeOpenFile
		m.input = ""
		m.inputCursor = 0
		m.inputAnchor = -1
		m.resetInputHistory()
		m.message = ""
		if wd, err := os.Getwd(); err == nil {
			m.openFileCandidates = gatherFileCandidates(wd)
		} else {
			m.openFileCandidates = nil
		}
		m.openFileSel = 0
		return m, nil

	case "g":
		// Find in Files (rg + fzf 相当)。ディレクトリ配下のファイル内容を
		// あいまい検索し、ヒットした行から直接ファイルを開いてジャンプする。
		m.findFiles = true
		m.findQuery = ""
		m.findCursor = 0
		m.findResults = nil
		m.findSel = 0
		m.findGen++
		m.findBusy = false
		if wd, err := os.Getwd(); err == nil {
			m.findCandidates = gatherFileCandidates(wd)
		} else {
			m.findCandidates = nil
		}
		m.message = ""
		return m, nil

	case "L":
		// Load
		if m.filename == "" {
			m.message = "No file to load (launched without a filename)"
			m.msgIsErr = true
			return m, nil
		}
		if err := m.load(); err != nil {
			m.message = "Load failed: " + err.Error()
			m.msgIsErr = true
		} else {
			m.buildFlat()
			m.message = "Loaded ← " + m.filename
			m.msgIsErr = false
		}

	case "R":
		// 放射状表示とツリー表示をトグル。フォーカスモード中は mmap 化を禁止する。
		if m.focusRoot != nil {
			m.message = "Mmap view is disabled in focus mode"
			m.msgIsErr = true
			break
		}
		if m.viewMode == ViewModeTree {
			m.viewMode = ViewModeMmap
		} else {
			m.viewMode = ViewModeTree
		}

	case "F":
		// フォーカスモードのトグル。
		// 通常時: カーソルノードを可視ルートとした focus 表示に入る (mmap 中なら tree に戻す)。
		// フォーカス中: 解除し、カーソルはそのまま。「フォーカス中にさらにフォーカスはできない」
		// 仕様のため、焦点を別ノードへ付け替える挙動はしない。
		if m.focusRoot == nil {
			if m.cursor == nil || m.cursor == m.root {
				m.message = "Already at root; nothing to focus"
				m.msgIsErr = true
				break
			}
			m.focusRoot = m.cursor
			m.focusRootID = m.cursor.ID
			m.focusRoot.Expanded = true
			m.focusPrevView = m.viewMode
			m.viewMode = ViewModeTree
			m.mmapPanX = 0
			m.mmapPanY = 0
			m.selectAnchor = -1
			m.buildFlat()
			m.message = ""
		} else {
			m.focusRoot = nil
			m.focusRootID = 0
			m.viewMode = m.focusPrevView
			m.mmapPanX = 0
			m.mmapPanY = 0
			m.selectAnchor = -1
			m.buildFlat()
			m.message = ""
		}

	case "left", "h":
		if m.viewMode != ViewModeMmap {
			break
		}
		switch m.mmapPanelSide() {
		case "":
			if len(m.root.Children) >= 2 {
				m.navigateTo(m.root.Children[1])
			}
		case "right":
			if m.cursor.Parent != nil {
				m.navigateTo(m.cursor.Parent)
			}
		case "left":
			if len(m.cursor.Children) > 0 {
				m.navigateTo(m.cursor.Children[0])
			}
		}

	case "right", "l":
		if m.viewMode != ViewModeMmap {
			break
		}
		switch m.mmapPanelSide() {
		case "":
			if len(m.root.Children) >= 1 {
				m.navigateTo(m.root.Children[0])
			}
		case "right":
			if len(m.cursor.Children) > 0 {
				m.navigateTo(m.cursor.Children[0])
			}
		case "left":
			if m.cursor.Parent != nil {
				m.navigateTo(m.cursor.Parent)
			}
		}

	case "alt+left":
		if m.viewMode == ViewModeMmap {
			m.mmapPanX += mmapPanStep
		}

	case "alt+right":
		if m.viewMode == ViewModeMmap {
			m.mmapPanX -= mmapPanStep
		}

	case "alt+up":
		if m.viewMode == ViewModeMmap {
			m.mmapPanY -= mmapPanStepY
		}

	case "alt+down":
		if m.viewMode == ViewModeMmap {
			m.mmapPanY += mmapPanStepY
		}
	}
	return m, nil
}

// mmapPanelSideOf は放射状表示における任意ノードのパネル側を返す。
// "root" / "right" / "left" のいずれか。root 以下でない孤立ノードに対しては "" を返す。
func (m *Model) mmapPanelSideOf(n *Node) string {
	if n == m.root {
		return "root"
	}
	anc := n
	for anc.Parent != nil && anc.Parent != m.root {
		anc = anc.Parent
	}
	if anc.Parent != m.root {
		return ""
	}
	for i, c := range m.root.Children {
		if c == anc {
			if i%2 == 0 {
				return "right"
			}
			return "left"
		}
	}
	return ""
}

// mmapPanelSide は放射状表示でのカーソル位置のパネル側を返す。
// "right": 右パネル / "left": 左パネル / "": カーソルが root
func (m *Model) mmapPanelSide() string {
	s := m.mmapPanelSideOf(m.cursor)
	if s == "root" {
		return ""
	}
	return s
}

// mmapMoveIdx は放射状表示で j/k 方向にカーソルを動かす際の次の flat index を返す。
// カーソルが左/右パネル内にある場合は同じパネルのノードだけを辿る。root にいる場合は
// 通常の flat 順に従う（最初に踏み出す方向のパネルに入る）。
// dir は +1（下）または -1（上）。移動できなければ現在の cursorIdx を返す。
func (m *Model) mmapMoveIdx(dir int) int {
	side := m.mmapPanelSideOf(m.cursor)
	if side == "" || side == "root" {
		i := m.cursorIdx + dir
		if i < 0 || i >= len(m.flat) {
			return m.cursorIdx
		}
		return i
	}
	for i := m.cursorIdx + dir; i >= 0 && i < len(m.flat); i += dir {
		if m.mmapPanelSideOf(m.flat[i]) == side {
			return i
		}
	}
	return m.cursorIdx
}

// siblingMoveIdx はカーソルと同じ親を持つノードのうち、flat 上で dir 方向に
// ある最も近いノードの index を返す。tree / mmap 共通の「同一階層移動」用。
// mmap モードでは加えて、左右パネルをまたがないよう同一パネル側の兄弟のみを
// 対象にする (root の子は親が共通でも左右に振り分けられるため)。
// dir は +1（下）または -1（上）。カーソルが root か親を持たない、あるいは
// 該当する兄弟が flat 内に無い場合は現在の cursorIdx を返す。
func (m *Model) siblingMoveIdx(dir int) int {
	cur := m.cursor
	if cur == nil || cur.Parent == nil {
		return m.cursorIdx
	}
	parent := cur.Parent
	mmap := m.viewMode == ViewModeMmap
	var side string
	if mmap {
		side = m.mmapPanelSideOf(cur)
	}
	for i := m.cursorIdx + dir; i >= 0 && i < len(m.flat); i += dir {
		n := m.flat[i]
		if n.Parent != parent {
			continue
		}
		if mmap && m.mmapPanelSideOf(n) != side {
			continue
		}
		return i
	}
	return m.cursorIdx
}

// navigateTo は n までの祖先を展開してからカーソルを n へ移動する。
func (m *Model) navigateTo(n *Node) {
	for p := n.Parent; p != nil; p = p.Parent {
		p.Expanded = true
	}
	m.cursor = n
	m.buildFlat()
}

func (m Model) updateInput(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	// 選択範囲 [lo, hi) を正規化して返す。選択が無いか空範囲なら ok=false。
	selRange := func() (lo, hi int, ok bool) {
		if m.inputAnchor == -1 {
			return 0, 0, false
		}
		lo, hi = m.inputAnchor, m.inputCursor
		if lo > hi {
			lo, hi = hi, lo
		}
		return lo, hi, lo != hi
	}
	// 選択範囲を削除してカーソルを lo に合わせる。削除したかを返す。
	deleteSelection := func() bool {
		lo, hi, ok := selRange()
		if !ok {
			m.inputAnchor = -1
			return false
		}
		r := []rune(m.input)
		m.input = string(r[:lo]) + string(r[hi:])
		m.inputCursor = lo
		m.inputAnchor = -1
		return true
	}
	// selection-extending 系キー以外では anchor を解除する。
	clearSel := func() { m.inputAnchor = -1 }

	// vertCursor は上下移動 (dir=-1 で上、+1 で下) 後の inputCursor 位置を返す。
	// 単一行入力では行頭 / 行末へジャンプし、複数行入力では列を保ったまま前後行へ移動する。
	// 端 (最初の行の上・最終行の下) では単一行と同様に行頭 / 行末へ寄せる。
	vertCursor := func(dir int) int {
		runes := []rune(m.input)
		hasNewline := strings.IndexByte(m.input, '\n') >= 0
		lineStart := m.inputCursor
		for lineStart > 0 && runes[lineStart-1] != '\n' {
			lineStart--
		}
		lineEnd := m.inputCursor
		for lineEnd < len(runes) && runes[lineEnd] != '\n' {
			lineEnd++
		}
		if !hasNewline {
			if dir < 0 {
				return 0
			}
			return len(runes)
		}
		if dir < 0 {
			if lineStart == 0 {
				return 0
			}
			col := m.inputCursor - lineStart
			prevEnd := lineStart - 1
			prevStart := prevEnd
			for prevStart > 0 && runes[prevStart-1] != '\n' {
				prevStart--
			}
			if prevLen := prevEnd - prevStart; col > prevLen {
				col = prevLen
			}
			return prevStart + col
		}
		if lineEnd >= len(runes) {
			return len(runes)
		}
		col := m.inputCursor - lineStart
		nextStart := lineEnd + 1
		nextEnd := nextStart
		for nextEnd < len(runes) && runes[nextEnd] != '\n' {
			nextEnd++
		}
		if nextLen := nextEnd - nextStart; col > nextLen {
			col = nextLen
		}
		return nextStart + col
	}

	switch msg.String() {
	case "enter":
		text := strings.TrimSpace(m.input)
		if m.mode == ModeSaveAs {
			if text == "" {
				m.message = "Filename required"
				m.msgIsErr = true
				return m, nil
			}
			m.filename = expandTilde(text)
			if err := m.save(); err != nil {
				m.message = "Save failed: " + err.Error()
				m.msgIsErr = true
			} else {
				m.message = "Saved → " + m.filename
				m.msgIsErr = false
			}
			m.mode = ModeNormal
			m.input = ""
			m.inputCursor = 0
			m.inputAnchor = -1
			m.resetInputHistory()
			return m, nil
		}
		if m.mode == ModeOpenFile {
			// あいまい検索候補が選択されていれば入力テキストより優先する
			// (fzf の Enter と同じ挙動)。候補が無ければ入力テキストをそのまま使う。
			if matches := m.openFileMatches(m.input); len(matches) > 0 {
				sel := m.openFileSel
				if sel < 0 || sel >= len(matches) {
					sel = 0
				}
				text = matches[sel].text
			}
			if text == "" {
				m.message = "Filename required"
				m.msgIsErr = true
				return m, nil
			}
			// 実際にタブを開く処理は Model の外 (App) が pendingOpenPath を見て行う。
			m.pendingOpenPath = expandTilde(text)
			m.mode = ModeNormal
			m.input = ""
			m.inputCursor = 0
			m.inputAnchor = -1
			m.resetInputHistory()
			return m, nil
		}
		if text != "" {
			m.pushHistory()
			m.modified = true
			switch m.mode {
			case ModeInsertChild:
				m.nextID++
				newN := &Node{
					ID:       m.nextID,
					Text:     text,
					Parent:   m.cursor,
					Expanded: true,
				}
				m.cursor.Children = append(m.cursor.Children, newN)
				m.cursor.Expanded = true
				m.buildFlat()
				m.moveCursorTo(newN)

			case ModeInsertSibling:
				m.nextID++
				newN := &Node{
					ID:       m.nextID,
					Text:     text,
					Parent:   m.cursor.Parent,
					Expanded: true,
				}
				parent := m.cursor.Parent
				for i, child := range parent.Children {
					if child == m.cursor {
						tail := make([]*Node, len(parent.Children[i+1:]))
						copy(tail, parent.Children[i+1:])
						parent.Children = append(parent.Children[:i+1], newN)
						parent.Children = append(parent.Children, tail...)
						break
					}
				}
				m.buildFlat()
				m.moveCursorTo(newN)

			case ModeEdit:
				m.cursor.Text = text
			}
		}
		m.mode = ModeNormal
		m.input = ""
		m.inputCursor = 0
		m.inputAnchor = -1
		m.resetInputHistory()

	case "esc":
		m.mode = ModeNormal
		m.input = ""
		m.inputCursor = 0
		m.inputAnchor = -1
		m.resetInputHistory()

	case "shift+left":
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		if m.inputCursor > 0 {
			m.inputCursor--
		}

	case "shift+right":
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		if m.inputCursor < len([]rune(m.input)) {
			m.inputCursor++
		}

	case "shift+home":
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		runes := []rune(m.input)
		ls := m.inputCursor
		for ls > 0 && runes[ls-1] != '\n' {
			ls--
		}
		m.inputCursor = ls

	case "shift+end":
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		runes := []rune(m.input)
		le := m.inputCursor
		for le < len(runes) && runes[le] != '\n' {
			le++
		}
		m.inputCursor = le

	case "left", "ctrl+b":
		if m.inputCursor > 0 {
			m.inputCursor--
		}
		clearSel()

	case "right", "ctrl+f":
		if m.inputCursor < len([]rune(m.input)) {
			m.inputCursor++
		}
		clearSel()

	case "home", "ctrl+a":
		// 複数行入力時は現在行の行頭まで戻る (テキスト全体の先頭ではない)。
		runes := []rune(m.input)
		ls := m.inputCursor
		for ls > 0 && runes[ls-1] != '\n' {
			ls--
		}
		m.inputCursor = ls
		clearSel()

	case "end", "ctrl+e":
		// 複数行入力時は現在行の行末まで進む (テキスト全体の末尾ではない)。
		runes := []rune(m.input)
		le := m.inputCursor
		for le < len(runes) && runes[le] != '\n' {
			le++
		}
		m.inputCursor = le
		clearSel()

	case "up", "ctrl+p":
		// Open File モーダルでは、単一行のパス入力より あいまい検索候補リストの
		// 選択移動の方が有用なため、上下キーを候補選択に転用する。
		if m.mode == ModeOpenFile {
			if n := len(m.openFileMatches(m.input)); n > 0 {
				m.openFileSel--
				if m.openFileSel < 0 {
					m.openFileSel = n - 1
				}
			}
			return m, nil
		}
		// 単一行入力では行頭へ、複数行入力では列を保ったまま前行へ移動 (最初の行では行頭へ)。
		m.inputCursor = vertCursor(-1)
		clearSel()

	case "down", "ctrl+n":
		if m.mode == ModeOpenFile {
			if n := len(m.openFileMatches(m.input)); n > 0 {
				m.openFileSel = (m.openFileSel + 1) % n
			}
			return m, nil
		}
		// 単一行入力では行末へ、複数行入力では列を保ったまま次行へ移動 (最終行では行末へ)。
		m.inputCursor = vertCursor(1)
		clearSel()

	case "shift+up":
		// 上下移動と同じだが、選択範囲を維持・拡張する。
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		m.inputCursor = vertCursor(-1)

	case "shift+down":
		if m.inputAnchor == -1 {
			m.inputAnchor = m.inputCursor
		}
		m.inputCursor = vertCursor(1)

	case "backspace", "ctrl+h":
		if _, _, ok := selRange(); ok {
			m.pushInputHistory()
			deleteSelection()
		} else if m.inputCursor > 0 {
			m.pushInputHistory()
			runes := []rune(m.input)
			m.input = string(runes[:m.inputCursor-1]) + string(runes[m.inputCursor:])
			m.inputCursor--
		}

	case "delete", "ctrl+d":
		if _, _, ok := selRange(); ok {
			m.pushInputHistory()
			deleteSelection()
		} else {
			runes := []rune(m.input)
			if m.inputCursor < len(runes) {
				m.pushInputHistory()
				m.input = string(runes[:m.inputCursor]) + string(runes[m.inputCursor+1:])
			}
		}

	case "ctrl+c":
		if lo, hi, ok := selRange(); ok {
			r := []rune(m.input)
			_ = writeSystemClipboard(string(r[lo:hi]))
		}

	case "ctrl+x":
		if lo, hi, ok := selRange(); ok {
			m.pushInputHistory()
			r := []rune(m.input)
			_ = writeSystemClipboard(string(r[lo:hi]))
			m.input = string(r[:lo]) + string(r[hi:])
			m.inputCursor = lo
			m.inputAnchor = -1
		}

	case "ctrl+k":
		// emacs kill-line: カーソル位置から論理行末まで切り取りクリップボードへ。
		// 行頭からカーソル前に内容があり、後続が改行のみ (= 行末) の場合は
		// 改行そのものを 1 文字切り取り、次行とマージする (Emacs / VS Code 互換)。
		// 複数行ノードの場合に行をまたいでノード末尾まで消えてしまうのを避けるため、
		// 検索範囲はあくまで「次の \n まで」。
		r := []rune(m.input)
		if m.inputCursor < len(r) {
			nl := m.inputCursor
			for nl < len(r) && r[nl] != '\n' {
				nl++
			}
			killEnd := nl
			if nl == m.inputCursor && nl < len(r) {
				// カーソルが \n の直前 (= 行末) なら改行を 1 文字だけ削除。
				killEnd = nl + 1
			}
			if killEnd > m.inputCursor {
				m.pushInputHistory()
				_ = writeSystemClipboard(string(r[m.inputCursor:killEnd]))
				m.input = string(r[:m.inputCursor]) + string(r[killEnd:])
			}
		}
		m.inputAnchor = -1

	case "ctrl+z":
		// 編集モーダル入力欄の undo。ツリーの undo/redo とは独立。
		m.inputUndo()

	case "ctrl+y":
		// 編集モーダル入力欄の redo。
		m.inputRedo()

	case "ctrl+\\", "ctrl+shift+\\":
		// 編集モーダル中のみ絵文字ピッカーを開く。Save As では無効。
		if m.mode == ModeInsertChild || m.mode == ModeInsertSibling || m.mode == ModeEdit {
			m.emojiPicker = true
			m.emojiPickerIdx = 0
		}

	case "ctrl+v":
		text, err := readSystemClipboard()
		if err == nil && text != "" {
			// 改行を保持する (Save As / Open File 入力時のみ改行を空白に潰す)。
			text = strings.ReplaceAll(text, "\r\n", "\n")
			text = strings.ReplaceAll(text, "\r", "\n")
			switch {
			case m.mode == ModeSaveAs, m.mode == ModeOpenFile:
				text = strings.ReplaceAll(text, "\n", " ")
			default:
				if rows, ok := detectTSV(text); ok {
					text = tsvToMarkdownTable(rows)
				}
			}
			m.pushInputHistory()
			deleteSelection()
			runes := []rune(m.input)
			clip := []rune(text)
			m.input = string(runes[:m.inputCursor]) + text + string(runes[m.inputCursor:])
			m.inputCursor += len(clip)
		}

	case "alt+enter", "shift+enter", "ctrl+j":
		// ノード編集モーダル中のみ改行を挿入できる。Save As では無効。
		if m.mode == ModeInsertChild || m.mode == ModeInsertSibling || m.mode == ModeEdit {
			m.pushInputHistory()
			deleteSelection()
			runes := []rune(m.input)
			m.input = string(runes[:m.inputCursor]) + "\n" + string(runes[m.inputCursor:])
			m.inputCursor++
		}

	case "tab":
		// Save As / Open File モーダル中の bash 風パス補完。
		// カーソル直前のテキストをパスとみなして補完し、補完結果に置換する。
		// それ以外のモードでは tab を通常文字としては扱わず無視する。
		if m.mode != ModeSaveAs && m.mode != ModeOpenFile {
			return m, nil
		}
		runes := []rune(m.input)
		pre := string(runes[:m.inputCursor])
		post := string(runes[m.inputCursor:])
		newPre, listing, ok := completePath(pre)
		if !ok {
			m.message = "No completion"
			m.msgIsErr = true
			return m, nil
		}
		if newPre == pre && listing == "" {
			return m, nil
		}
		if newPre != pre {
			m.pushInputHistory()
		}
		m.input = newPre + post
		m.inputCursor = len([]rune(newPre))
		m.inputAnchor = -1
		if listing != "" {
			m.message = listing
			m.msgIsErr = false
		} else {
			m.message = ""
		}
		return m, nil

	case "alt+v":
		// クリップボード画像を保存し markdown 画像リンクを入力欄に挿入する。
		// Save As (ファイル名入力中) では無効。
		if m.mode != ModeInsertChild && m.mode != ModeInsertSibling && m.mode != ModeEdit {
			return m, nil
		}
		if m.filename == "" {
			m.message = "Save the file first to paste clipboard images"
			m.msgIsErr = true
			return m, nil
		}
		name, err := m.pasteClipboardImage()
		if err != nil {
			m.message = "Image paste failed: " + err.Error()
			m.msgIsErr = true
			return m, nil
		}
		linkText := "![img](./" + name + ")"
		m.pushInputHistory()
		deleteSelection()
		runes := []rune(m.input)
		ins := []rune(linkText)
		m.input = string(runes[:m.inputCursor]) + linkText + string(runes[m.inputCursor:])
		m.inputCursor += len(ins)

	default:
		if len(msg.Runes) > 0 {
			var filtered []rune
			for _, r := range msg.Runes {
				// NUL (端末由来のゴミ) と U+FEFF (BOM / ゼロ幅ノーブレークスペース)
				// を除外する。BOM はクリップボードや IME 経由で混入することがある。
				if r == 0 || r == '\ufeff' {
					continue
				}
				filtered = append(filtered, r)
			}
			if len(filtered) > 0 {
				m.pushInputHistory()
				deleteSelection()
				runes := []rune(m.input)
				ch := string(filtered)
				m.input = string(runes[:m.inputCursor]) + ch + string(runes[m.inputCursor:])
				m.inputCursor += len(filtered)
			}
		}
	}
	return m, nil
}

// emojiPickerCols は絵文字ピッカーのグリッド列数。
const emojiPickerCols = 8

// updateEmojiPicker handles key input while the emoji picker overlay is shown
// during edit/insert modes. Arrow keys navigate; Enter inserts the selected
// emoji into the input; Esc cancels.
func (m Model) updateEmojiPicker(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "esc", "ctrl+\\", "ctrl+shift+\\", "ctrl+c":
		m.emojiPicker = false
		return m, nil

	case "enter":
		if m.emojiPickerIdx >= 0 && m.emojiPickerIdx < len(emojiList) {
			emoji := emojiList[m.emojiPickerIdx]
			m.pushInputHistory()
			runes := []rune(m.input)
			// 選択範囲があれば置換する。
			lo, hi := m.inputCursor, m.inputCursor
			if m.inputAnchor != -1 {
				lo, hi = m.inputAnchor, m.inputCursor
				if lo > hi {
					lo, hi = hi, lo
				}
			}
			ins := []rune(emoji)
			m.input = string(runes[:lo]) + emoji + string(runes[hi:])
			m.inputCursor = lo + len(ins)
			m.inputAnchor = -1
		}
		m.emojiPicker = false
		return m, nil

	case "left", "ctrl+b":
		if m.emojiPickerIdx > 0 {
			m.emojiPickerIdx--
		}
	case "right", "ctrl+f":
		if m.emojiPickerIdx < len(emojiList)-1 {
			m.emojiPickerIdx++
		}
	case "up", "ctrl+p":
		if m.emojiPickerIdx-emojiPickerCols >= 0 {
			m.emojiPickerIdx -= emojiPickerCols
		}
	case "down", "ctrl+n":
		if m.emojiPickerIdx+emojiPickerCols < len(emojiList) {
			m.emojiPickerIdx += emojiPickerCols
		}
	case "home":
		m.emojiPickerIdx = 0
	case "end":
		m.emojiPickerIdx = len(emojiList) - 1
	}
	return m, nil
}

// updateLinkPicker は alt+o で開いたリンク選択モーダル中のキー入力を処理する。
// j/k/↑/↓ で移動、Enter で選択したリンクを開き、Esc でキャンセルする。
func (m Model) updateLinkPicker(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "esc", "q", "ctrl+c":
		m.linkPicker = false
		m.linkPickerLinks = nil
		return m, nil

	case "enter":
		if m.linkPickerIdx >= 0 && m.linkPickerIdx < len(m.linkPickerLinks) {
			link := m.linkPickerLinks[m.linkPickerIdx]
			m.linkPicker = false
			m.linkPickerLinks = nil
			if err := openURL(link.url, m.filename); err != nil {
				m.message = "Open failed: " + err.Error()
				m.msgIsErr = true
				return m, nil
			}
			m.message = "Opened: " + link.url
			m.msgIsErr = false
			return m, nil
		}
		m.linkPicker = false
		m.linkPickerLinks = nil
		return m, nil

	case "up", "k", "ctrl+p":
		if m.linkPickerIdx > 0 {
			m.linkPickerIdx--
		}
	case "down", "j", "ctrl+n":
		if m.linkPickerIdx < len(m.linkPickerLinks)-1 {
			m.linkPickerIdx++
		}
	case "home", "g":
		m.linkPickerIdx = 0
	case "end", "G":
		m.linkPickerIdx = len(m.linkPickerLinks) - 1
	}
	return m, nil
}

// updateHeaderLevelPicker は alt+h (ファイル設定) または Shift+Y (md コピー) で
// 開いたヘッダレベル選択モーダル中のキー入力を処理する。
// ファイル設定モードでは 1〜6 でレベルを即時適用。
// md コピー モードでは 0〜6 で対応レベルの markdown をクリップボードへコピー。
// Esc でキャンセル。
func (m Model) updateHeaderLevelPicker(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "esc", "q", "ctrl+c":
		m.headerLevelPicker = false
		m.mdCopyPicker = false
		return m, nil
	case "0", "1", "2", "3", "4", "5", "6":
		n := int(msg.String()[0] - '0')
		if m.mdCopyPicker {
			if n > maxHeaderLevels {
				n = maxHeaderLevels
			}
			if n < 0 {
				n = 0
			}
			nodes := m.copySelection()
			text := nodesToMarkdown(nodes, n)
			if err := writeSystemClipboard(text); err != nil {
				m.message = fmt.Sprintf("Copied %d node(s) as markdown H%d (system clipboard unavailable: %v)", len(nodes), n, err)
				m.msgIsErr = true
			} else {
				m.message = fmt.Sprintf("Copied %d node(s) as markdown (H%d)", len(nodes), n)
				m.msgIsErr = false
			}
			m.selectAnchor = -1
			m.headerLevelPicker = false
			m.mdCopyPicker = false
			return m, nil
		}
		// ファイル設定モードは 0 不可 (1〜6 のみ受け付け)。
		if n < minHeaderLevels {
			return m, nil
		}
		if n != m.headerLevels {
			m.headerLevels = n
			// シリアライズ結果が変わるため modified 判定を更新する
			// (savedSnapshot は serializeTree の結果と比較されるため)。
			m.modified = m.serializeTree() != m.savedSnapshot
			m.message = fmt.Sprintf("Header levels: %d", n)
			m.msgIsErr = false
		}
		m.headerLevelPicker = false
		return m, nil
	}
	return m, nil
}

// restartFindSearch は findQuery の変更後に呼び、選択位置をリセットして
// (クエリが短すぎる場合を除き) 新しい非同期検索コマンドを発行する。
// findGen をインクリメントすることで、後から届く古いクエリの結果を
// findResultsMsg 側で破棄できるようにする。
func (m Model) restartFindSearch() (tea.Model, tea.Cmd) {
	m.findGen++
	m.findSel = 0
	if len([]rune(strings.TrimSpace(m.findQuery))) < minFindQueryLen {
		m.findResults = nil
		m.findBusy = false
		return m, nil
	}
	m.findBusy = true
	return m, findFilesCmd(m.findCandidates, m.findQuery, m.findGen)
}

// updateFindFiles handles key input for the "Find in Files" picker (g キー)。
// クエリ入力は非同期の grepCandidates 検索をトリガーし (findResultsMsg で結果を
// 受け取る)、↑/↓ で結果を選択、Enter で選択行のファイルを開いてその行へジャンプする。
func (m Model) updateFindFiles(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "esc", "ctrl+c":
		m.findFiles = false
		m.findQuery = ""
		m.findResults = nil
		m.findBusy = false
		m.message = ""
		return m, nil

	case "enter":
		if len(m.findResults) == 0 {
			return m, nil
		}
		sel := m.findSel
		if sel < 0 || sel >= len(m.findResults) {
			sel = 0
		}
		hit := m.findResults[sel]
		m.findFiles = false
		m.findQuery = ""
		m.findResults = nil
		m.findBusy = false
		m.message = ""
		// 実際にタブを開き該当行へ移動する処理は App 側 (pendingOpenPath /
		// pendingOpenLine) が行う。
		m.pendingOpenPath = hit.path
		m.pendingOpenLine = hit.text
		return m, nil

	case "up", "ctrl+p":
		if n := len(m.findResults); n > 0 {
			m.findSel--
			if m.findSel < 0 {
				m.findSel = n - 1
			}
		}
		return m, nil

	case "down", "ctrl+n":
		if n := len(m.findResults); n > 0 {
			m.findSel = (m.findSel + 1) % n
		}
		return m, nil

	case "backspace", "ctrl+h":
		if r := []rune(m.findQuery); len(r) > 0 {
			m.findQuery = string(r[:len(r)-1])
			m.findCursor = len([]rune(m.findQuery))
		}
		return m.restartFindSearch()

	default:
		if len(msg.Runes) > 0 {
			var sb strings.Builder
			for _, r := range msg.Runes {
				if r == 0 || r == '\ufeff' {
					continue
				}
				sb.WriteRune(r)
			}
			if sb.Len() > 0 {
				m.findQuery += sb.String()
				m.findCursor = len([]rune(m.findQuery))
				return m.restartFindSearch()
			}
		}
		return m, nil
	}
}

// updateConfirmNoSignature handles key input for the "no LimnFlow signature"
// warning modal shown right after opening a file without the signature.
// y/Y continues editing; n/N/Esc/q/Ctrl+C closes this tab without touching the file.
func (m Model) updateConfirmNoSignature(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "y", "Y", "enter":
		m.confirmNoSignature = false
		m.message = ""
		return m, nil
	case "n", "N", "esc", "q", "ctrl+c":
		m.wantClose = true
		return m, nil
	}
	return m, nil
}

// updateConfirmQuit handles key input while the discard-confirmation modal is
// shown. y/Y closes this tab without saving; n/N/Esc/q cancels and returns to editing.
func (m Model) updateConfirmQuit(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "y", "Y":
		m.wantClose = true
		return m, nil
	case "n", "N", "esc", "q", "ctrl+c":
		m.confirmQuit = false
		m.message = ""
		return m, nil
	}
	return m, nil
}

// searchNext advances the cursor to the next / previous node (across the
// whole tree, including collapsed subtrees) matching lastSearchQuery.
// dir == +1 forward, -1 backward; wraps around. Expands any collapsed
// ancestors of the match permanently — n/N is used after the incremental
// search has been confirmed, so unfolds are no longer "temporary".
func (m *Model) searchNext(dir int) {
	if m.lastSearchQuery == "" {
		m.message = "No previous search"
		m.msgIsErr = true
		return
	}
	if m.root == nil {
		return
	}
	all := flattenAll(m.effectiveRoot())
	if len(all) == 0 {
		return
	}
	// カーソル位置を all 内のインデックスに変換。見つからなければ 0 から走査。
	cur := 0
	for i, n := range all {
		if n == m.cursor {
			cur = i
			break
		}
	}
	q := strings.ToLower(m.lastSearchQuery)
	for i := 1; i <= len(all); i++ {
		idx := ((cur+dir*i)%len(all) + len(all)) % len(all)
		if strings.Contains(strings.ToLower(all[idx].Text), q) {
			match := all[idx]
			for p := match.Parent; p != nil; p = p.Parent {
				if !p.Expanded {
					p.Expanded = true
				}
			}
			m.buildFlat()
			m.moveCursorTo(match)
			m.message = ""
			m.msgIsErr = false
			return
		}
	}
	m.message = "No match: " + m.lastSearchQuery
	m.msgIsErr = true
}

// flattenAll returns every node in the tree in pre-order (ignores Expanded).
func flattenAll(root *Node) []*Node {
	var out []*Node
	var visit func(*Node)
	visit = func(n *Node) {
		out = append(out, n)
		for _, c := range n.Children {
			visit(c)
		}
	}
	visit(root)
	return out
}

// jumpToNodeText は text を含む最初のノードへカーソルを移動する。折り畳まれた
// 祖先があれば展開する。見つかれば true を返す。Find in Files でジャンプ先の
// ノードを特定するために使う。text は grep 結果の生の Markdown 行 (先頭に
// "# " や "- " 等のマーカーを含みうる) を想定しており、parseMarkdown が
// マーカーを取り除いた後の Node.Text と比較できるよう同様に取り除く。
func (m *Model) jumpToNodeText(text string) bool {
	if m.root == nil {
		return false
	}
	target := strings.TrimSpace(text)
	target = strings.TrimLeft(target, "#")
	target = strings.TrimPrefix(target, " ")
	if strings.HasPrefix(target, "- ") || strings.HasPrefix(target, "* ") {
		target = target[2:]
	}
	target = strings.TrimSpace(target)
	if target == "" {
		return false
	}
	for _, n := range flattenAll(m.root) {
		if strings.Contains(n.Text, target) {
			for p := n.Parent; p != nil; p = p.Parent {
				p.Expanded = true
			}
			m.buildFlat()
			m.moveCursorTo(n)
			return true
		}
	}
	return false
}

// collapseTempExpanded re-folds every node previously unfolded by the search,
// clears the tracking list, and rebuilds the flat list.
func (m *Model) collapseTempExpanded() {
	for _, n := range m.tempExpanded {
		n.Expanded = false
	}
	m.tempExpanded = nil
	m.buildFlat()
}

// runSearch scans the full tree (including collapsed subtrees) for the first
// node whose text contains searchQuery (case-insensitive), starting at the
// search start node and wrapping once. Any collapsed ancestors of the match
// are temporarily expanded and tracked in tempExpanded so ESC can restore
// them. Sets m.message when no match is found.
func (m *Model) runSearch() {
	// 前回の検索ヒットで一時展開したノードをいったん畳み直す。
	m.collapseTempExpanded()

	if m.root == nil {
		return
	}
	if m.searchQuery == "" {
		// 開始ノードへ戻す。
		if m.searchStartNode != nil {
			m.moveCursorTo(m.searchStartNode)
		}
		m.message = ""
		m.msgIsErr = false
		return
	}
	all := flattenAll(m.effectiveRoot())
	if len(all) == 0 {
		return
	}
	startIdx := 0
	if m.searchStartNode != nil {
		for i, n := range all {
			if n == m.searchStartNode {
				startIdx = i
				break
			}
		}
	}
	q := strings.ToLower(m.searchQuery)
	for i := 0; i < len(all); i++ {
		idx := (startIdx + i) % len(all)
		if strings.Contains(strings.ToLower(all[idx].Text), q) {
			match := all[idx]
			// ヒットノードを表示するため、折り畳まれた祖先を一時展開する。
			for p := match.Parent; p != nil; p = p.Parent {
				if !p.Expanded {
					p.Expanded = true
					m.tempExpanded = append(m.tempExpanded, p)
				}
			}
			m.buildFlat()
			m.moveCursorTo(match)
			m.message = ""
			m.msgIsErr = false
			return
		}
	}
	// マッチ無し: カーソルは開始ノードへ戻す。
	if m.searchStartNode != nil {
		m.moveCursorTo(m.searchStartNode)
	}
	m.message = "No match"
	m.msgIsErr = true
}

// updateSearch handles key input while the incremental search prompt is
// active. Enter accepts the current position; Esc/Ctrl+C restores the
// original cursor position.
func (m Model) updateSearch(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "enter":
		// 確定: 一時展開を "永続的な展開" として扱い、tempExpanded はクリア。
		// n/N で再利用できるよう最後のクエリを保存する。
		if m.searchQuery != "" {
			m.lastSearchQuery = m.searchQuery
		}
		m.tempExpanded = nil
		m.searching = false
		m.searchQuery = ""
		m.searchStartNode = nil
		m.message = ""
		m.msgIsErr = false
		return m, nil
	case "esc", "ctrl+c":
		// キャンセル: 一時展開したノードを畳み直し、カーソルを開始ノードへ戻す。
		// lastSearchQuery は変更しない (前回の検索語を維持)。
		m.collapseTempExpanded()
		if m.searchStartNode != nil {
			m.moveCursorTo(m.searchStartNode)
		}
		m.searching = false
		m.searchQuery = ""
		m.searchStartNode = nil
		m.message = ""
		m.msgIsErr = false
		return m, nil
	case "backspace", "ctrl+h":
		if r := []rune(m.searchQuery); len(r) > 0 {
			m.searchQuery = string(r[:len(r)-1])
		}
		m.runSearch()
		return m, nil
	default:
		if len(msg.Runes) > 0 {
			var sb strings.Builder
			for _, r := range msg.Runes {
				if r == 0 || r == '\ufeff' {
					continue
				}
				sb.WriteRune(r)
			}
			if sb.Len() > 0 {
				m.searchQuery += sb.String()
				m.runSearch()
			}
		}
		return m, nil
	}
}

// updateConfirmFoldPersist handles key input for the fold-state persistence
// prompt. y/Y saves with [FOLD] tags and closes the tab; n/N closes without
// saving; Esc (or q) returns to editing.
func (m Model) updateConfirmFoldPersist(msg tea.KeyMsg) (tea.Model, tea.Cmd) {
	switch msg.String() {
	case "y", "Y":
		if err := m.save(); err != nil {
			m.confirmFoldPersist = false
			m.message = "Save failed: " + err.Error()
			m.msgIsErr = true
			return m, nil
		}
		m.wantClose = true
		return m, nil
	case "n", "N":
		m.wantClose = true
		return m, nil
	case "esc", "q", "ctrl+c":
		m.confirmFoldPersist = false
		m.message = ""
		return m, nil
	}
	return m, nil
}

func (m *Model) moveCursorTo(n *Node) {
	for i, node := range m.flat {
		if node == n {
			m.cursorIdx = i
			m.cursor = n
			return
		}
	}
}

// easyMotionChars は EasyMotion でラベルに使う文字セット。ホームロー優先。
const easyMotionChars = "asdfghjkl;"

// easyMotionBadgeWidth は描画上のラベルバッジが占めるセル幅。"[ab] " 形式で 5 セル。
const easyMotionBadgeWidth = 5

// enterEasyMotion は EasyMotion を有効化する。可視ノード (m.flat) から
// カーソル以外を対象に 1〜2 文字のラベルを割り当てる。
func (m *Model) enterEasyMotion() {
	targets := make([]*Node, 0, len(m.flat))
	for _, n := range m.flat {
		if n == m.cursor {
			continue
		}
		targets = append(targets, n)
	}
	if len(targets) == 0 {
		m.message = "No nodes to jump"
		m.msgIsErr = true
		return
	}
	labels := make(map[string]*Node)
	chars := []rune(easyMotionChars)
	labelLen := 1
	if len(targets) > len(chars) {
		labelLen = 2
	}
	if labelLen == 1 {
		for i, n := range targets {
			labels[string(chars[i])] = n
		}
	} else {
		// 2 文字ラベル: 最大 len(chars)^2 ノードまで割当て、超過分は無視する。
		i := 0
		for _, c1 := range chars {
			for _, c2 := range chars {
				if i >= len(targets) {
					break
				}
				labels[string(c1)+string(c2)] = targets[i]
				i++
			}
			if i >= len(targets) {
				break
			}
		}
	}
	m.easyMotion = true
	m.easyPending = ""
	m.easyLabelLen = labelLen
	m.easyLabels = labels
	m.message = ""
}

// exitEasyMotion は EasyMotion 状態を解除する。
func (m *Model) exitEasyMotion() {
	m.easyMotion = false
	m.easyPending = ""
	m.easyLabelLen = 0
	m.easyLabels = nil
}

// easyMotionLabelFor はノードに割り当てられたラベル文字列を返す。未割当てなら "" と false。
// easyPending が空でないとき、その文字で始まるラベルだけを返す (絞り込み表示用)。
func (m Model) easyMotionLabelFor(n *Node) (string, bool) {
	if !m.easyMotion || n == nil {
		return "", false
	}
	for lbl, target := range m.easyLabels {
		if target != n {
			continue
		}
		if m.easyPending != "" && !strings.HasPrefix(lbl, m.easyPending) {
			return "", false
		}
		return lbl, true
	}
	return "", false
}

// easyMotionBadge はラベル文字列を ANSI 装飾した表示文字列を返す。
// outerFG は外側スタイルの前景色 SGR (空なら 39m リセット) を渡す。
// バッジ後のスペース 1 文字を含む合計 5 セルを返す。
func easyMotionBadge(label, outerFG string, outerBold, outerStrike, outerUnderline bool) string {
	warnFG := sgrFG(colorWarn)
	off := outerFG
	if off == "" {
		off = "\x1b[39m"
	}
	boldOff := "\x1b[22m"
	if outerBold {
		boldOff = "\x1b[1m"
	}
	// 外側スタイルが取り消し線 / 下線を持つ場合、ラベル文字が読みにくくなるので
	// バッジ範囲だけ一時的に解除し、末尾で再有効化する。
	var strikeOff, strikeOn, underlineOff, underlineOn string
	if outerStrike {
		strikeOff = "\x1b[29m"
		strikeOn = "\x1b[9m"
	}
	if outerUnderline {
		underlineOff = "\x1b[24m"
		underlineOn = "\x1b[4m"
	}
	// 太字 + 警告色で "[label]" を描画し、その後外側 fg + 太字 + 取り消し線/下線へ復帰する。
	// バッジ末尾のスペースは外側スタイルで塗られる (bg は変更していないので連続)。
	return strikeOff + underlineOff + warnFG + "\x1b[1m[" + label + "]" + boldOff + off + strikeOn + underlineOn + " "
}

func (m *Model) deleteNode(n *Node) {
	parent := n.Parent
	if parent == nil {
		return
	}
	prevIdx := -1
	for i, child := range parent.Children {
		if child == n {
			parent.Children = append(parent.Children[:i], parent.Children[i+1:]...)
			prevIdx = i - 1
			break
		}
	}
	// Move cursor to previous sibling or parent
	if prevIdx >= 0 && prevIdx < len(parent.Children) {
		m.cursor = parent.Children[prevIdx]
	} else {
		m.cursor = parent
	}
}

// limnflowSignatureLine は現在のヘッダ階層数を埋め込んだシグネチャ行を返す。
func limnflowSignatureLine(headerLevels int) string {
	return fmt.Sprintf("<!-- limnflow headers=%d -->", headerLevels)
}

// parseLimnflowSignature はソースから LimnFlow シグネチャを検出し、
// 検出有無とそこに記録された見出し階層数 (記載なしまたは範囲外は default) を返す。
func parseLimnflowSignature(src string) (hasSig bool, headerLevels int) {
	m := limnflowSigRe.FindStringSubmatch(src)
	if m == nil {
		return false, defaultHeaderLevels
	}
	attrs := m[1]
	if a := limnflowHeadersAttrRe.FindStringSubmatch(attrs); a != nil {
		n := 0
		for _, c := range a[1] {
			if c < '0' || c > '9' {
				n = -1
				break
			}
			n = n*10 + int(c-'0')
			if n > maxHeaderLevels {
				break
			}
		}
		if n >= minHeaderLevels && n <= maxHeaderLevels {
			return true, n
		}
	}
	return true, defaultHeaderLevels
}

func (m *Model) save() error {
	content := m.serializeTree()
	payload := limnflowSignatureLine(m.headerLevels) + "\n\n" + content
	if err := os.WriteFile(m.filename, []byte(payload), 0644); err != nil {
		return err
	}
	m.savedSnapshot = content
	m.modified = false
	return nil
}

func (m *Model) load() error {
	b, err := os.ReadFile(m.filename)
	if err != nil {
		return err
	}
	src := string(b)
	hasSignature, headerLevels := parseLimnflowSignature(src)
	m.headerLevels = headerLevels
	root, nextID, err := parseMarkdown(src, headerLevels)
	if err != nil {
		return err
	}
	m.root = root
	m.cursor = root
	m.nextID = nextID
	m.savedSnapshot = m.serializeTree()
	m.modified = false
	m.confirmNoSignature = !hasSignature
	return nil
}

// parseMarkdown builds a Node tree from a Markdown file. headerLevels (1〜6) は
// 何階層を `#` 系見出しとして扱うかを決め、それ以降の階層は bullet (`- ` / `* `) の
// インデント幅に従って深さが決まる。
//
// 例 (headerLevels = 2):
//   - "# text"      → depth 0
//   - "## text"     → depth 1
//   - "- text"      → depth 2 (bullet ベース深さ = headerLevels)
//   - "  - text"    → depth 3 (2 スペース毎に +1)
//
// 見出しは記載階層 (`#` の数 - 1) に従って depth が決まり、bullet は
// 記載インデントに headerLevels を足したものになる。
func parseMarkdown(src string, headerLevels int) (*Node, int, error) {
	if headerLevels < minHeaderLevels {
		headerLevels = minHeaderLevels
	} else if headerLevels > maxHeaderLevels {
		headerLevels = maxHeaderLevels
	}
	type frame struct {
		node  *Node
		depth int
	}

	// マッチさせるヘッダプレフィックスを長い順に並べた配列。
	// `###### ` から `# ` まで headerLevels 個。
	headingPrefixes := make([]string, headerLevels)
	for i := 0; i < headerLevels; i++ {
		headingPrefixes[i] = strings.Repeat("#", headerLevels-i) + " "
	}

	nextID := 0
	var root *Node
	var stack []frame
	// 直前に作成したノードと、その継続行が満たすべき最小インデント幅。
	// (継続行はマーカー行のテキスト開始列に揃える — 例: "- x" なら 2 列目以降、
	// "  - x" なら 4 列目以降。) lastContIndent < 0 のときはまだ継続対象が無い状態。
	var lastNode *Node
	var lastContIndent int = -1
	// ノード 1 件の生文字列を lines スライスで積み上げ、次のノード / 終端で確定する。
	// 改行を温存するために継続行は最後の行として追記する。
	appendLine := func(n *Node, raw string) {
		n.Text = n.Text + "\n" + raw
	}

	for _, line := range strings.Split(src, "\n") {
		// 空行は基本的に読み飛ばすが、直前ノードの継続中 (=行頭からマーカーの
		// テキスト開始列までが空白/タブで埋まっている) 場合は、それがノード内部の
		// 空行として書き出されたものである可能性があるため、先に継続判定を行う
		// (下の isMarker==false ブロック)。ここで無条件に continue すると、
		// ノード本文中の空行を継続行判定より先に読み飛ばしてしまい、
		// 複数行ノードの内部空行が消えてしまう。
		if strings.TrimSpace(line) == "" && (lastNode == nil || lastContIndent < 0 || len(line) < lastContIndent) {
			continue
		}

		var depth int
		var text string
		var contIndent int

		isMarker := false
		// 見出しを長い (深い) ものから順に判定。`###### ` の方が `# ` より先にヒットさせる必要がある。
		for i, prefix := range headingPrefixes {
			if strings.HasPrefix(line, prefix) {
				depth = headerLevels - 1 - i // 例: headerLevels=2 で i=0 → depth 1, i=1 → depth 0
				text = strings.TrimRight(line[len(prefix):], " \t")
				contIndent = len(prefix)
				isMarker = true
				break
			}
		}
		if !isMarker {
			// List item: measure indent then strip marker.
			trimmed := strings.TrimLeft(line, " \t")
			spaces := len(line) - len(trimmed)
			if strings.HasPrefix(trimmed, "- ") {
				text = strings.TrimRight(trimmed[2:], " \t")
				isMarker = true
				depth = headerLevels + spaces/2
				contIndent = spaces + 2
			} else if strings.HasPrefix(trimmed, "* ") {
				text = strings.TrimRight(trimmed[2:], " \t")
				isMarker = true
				depth = headerLevels + spaces/2
				contIndent = spaces + 2
			}
		}

		if !isMarker {
			// マーカー行でなければ、直前のノードの継続行として扱う。
			// インデントが継続下限以上 (= マーカーのテキスト開始列以上) を要求する。
			if lastNode != nil && lastContIndent >= 0 {
				if len(line) >= lastContIndent {
					prefix := line[:lastContIndent]
					// 継続行のインデントはすべて空白/タブである必要がある。
					allSpace := true
					for _, c := range prefix {
						if c != ' ' && c != '\t' {
							allSpace = false
							break
						}
					}
					if allSpace {
						appendLine(lastNode, strings.TrimRight(line[lastContIndent:], " \t"))
						continue
					}
				}
			}
			continue // stray line — skip.
		}

		if text == "" {
			continue
		}

		// [FOLD] は継続行に現れることもあるため、ノード確定後にまとめて処理する。
		// ここではマーカー行のテキストのみをそのまま保持し、Expanded はとりあえず true。
		nextID++
		node := &Node{ID: nextID, Text: text, Expanded: true}

		if depth == 0 || len(stack) == 0 {
			root = node
			stack = []frame{{node: node, depth: 0}}
		} else {
			for len(stack) > 1 && stack[len(stack)-1].depth >= depth {
				stack = stack[:len(stack)-1]
			}
			parent := stack[len(stack)-1].node
			node.Parent = parent
			parent.Children = append(parent.Children, node)
			stack = append(stack, frame{node: node, depth: depth})
		}
		lastNode = node
		lastContIndent = contIndent
	}

	if root == nil {
		return nil, 0, fmt.Errorf("no content found in file")
	}
	// 継続行も含めて蓄積された Text から [FOLD] をまとめて除去し、Expanded を確定する。
	var postProcess func(n *Node)
	postProcess = func(n *Node) {
		if cleaned, hasFold := stripFoldTag(n.Text); hasFold {
			n.Text = cleaned
			n.Expanded = false
		}
		for _, c := range n.Children {
			postProcess(c)
		}
	}
	postProcess(root)
	return root, nextID, nil
}

// ---- Modal overlay helpers ----

// stripANSI removes CSI escape sequences so we can measure display width.
func stripANSI(s string) string {
	var result strings.Builder
	i := 0
	for i < len(s) {
		if s[i] == '\x1b' && i+1 < len(s) && s[i+1] == '[' {
			i += 2
			for i < len(s) && (s[i] < 0x40 || s[i] > 0x7E) {
				i++
			}
			if i < len(s) {
				i++
			}
		} else {
			result.WriteByte(s[i])
			i++
		}
	}
	return result.String()
}

// overlayLine replaces srcWidth display columns starting at startCol in
// bgLine with srcLine (which may contain ANSI codes). Widths are measured
// in terminal cells so wide characters (CJK, emoji) in the background do
// not push the modal out of alignment and break its borders.
func overlayLine(bgLine, srcLine string, startCol int) string {
	srcWidth := lipgloss.Width(srcLine)
	bgWidth := lipgloss.Width(bgLine)

	// Left: background up to startCol columns, padded to exactly startCol.
	var left string
	if bgWidth >= startCol {
		left = ansi.Truncate(bgLine, startCol, "")
	} else {
		left = bgLine
	}
	if pad := startCol - lipgloss.Width(left); pad > 0 {
		left += strings.Repeat(" ", pad)
	}

	// Right: background beyond (startCol + srcWidth) columns, if any.
	right := ""
	endCol := startCol + srcWidth
	if bgWidth > endCol {
		right = truncateLeftANSI(bgLine, endCol)
	}

	return left + srcLine + right
}

// overlayCenter places the multi-line modal string centered over the multi-line
// bg string. Row 0 (title bar) is never overwritten.
func overlayCenter(bg, modal string, screenW, screenH int) string {
	bgLines := strings.Split(bg, "\n")
	modalLines := strings.Split(modal, "\n")
	modalH := len(modalLines)
	modalW := 0
	for _, l := range modalLines {
		if w := lipgloss.Width(l); w > modalW {
			modalW = w
		}
	}
	startRow := (screenH - modalH) / 2
	if startRow < 1 {
		startRow = 1
	}
	startCol := (screenW - modalW) / 2
	if startCol < 0 {
		startCol = 0
	}
	for mi, mLine := range modalLines {
		bgRow := startRow + mi
		if bgRow < 0 || bgRow >= len(bgLines) {
			continue
		}
		bgLines[bgRow] = overlayLine(bgLines[bgRow], mLine, startCol)
	}
	return strings.Join(bgLines, "\n")
}

// buildModal renders the floating input modal box for insert/edit modes.
func (m Model) buildModal() string {
	modalW := m.width
	if modalW < 24 {
		modalW = 24
	}
	innerW := modalW - 4 // border (1+1) + padding (1+1)

	// 警告・エラー系の確認モーダルと Save As (ファイル名入力) モーダルは
	// 横幅を画面幅の半分 (最低 28 カラム) に抑える。ノード編集モーダルは
	// 長文編集のためフル幅のまま。
	confirmInnerW := innerW
	if m.confirmQuit || m.confirmFoldPersist || m.confirmNoSignature || m.mode == ModeSaveAs || m.mode == ModeOpenFile {
		halfW := m.width / 2
		if halfW < 28 {
			halfW = 28
		}
		if halfW > modalW {
			halfW = modalW
		}
		confirmInnerW = halfW - 4
	}

	// LimnFlow シグネチャ無しファイルを開いた際の警告モーダル。
	// データ破損の可能性があるため、編集を継続するか確認する。
	if m.confirmNoSignature {
		titleLine := inputLabelStyle.Render("No LimnFlow signature")
		bodyLine := inputTextStyle.Render("This file may not be LimnFlow-compatible; data could be corrupted. Continue editing?")
		hintLine := dimStyle.Render("y/Enter: edit anyway   n/Esc: close tab")
		content := titleLine + "\n" + bodyLine + "\n" + hintLine
		return confirmModalBorderStyle.Width(confirmInnerW).Render(content)
	}

	// 終了前の未保存変更破棄確認モーダル。入力欄は持たず、メッセージと
	// y/n ヒントだけを表示する。
	if m.confirmQuit {
		titleLine := inputLabelStyle.Render("Unsaved changes")
		bodyLine := inputTextStyle.Render("Discard changes and close this tab?")
		hintLine := dimStyle.Render("y: discard & close   n/Esc: keep editing")
		content := titleLine + "\n" + bodyLine + "\n" + hintLine
		return confirmModalBorderStyle.Width(confirmInnerW).Render(content)
	}

	// 折り畳み状態だけが変わった状態で終了しようとしたときの確認モーダル。
	// 永続化するかどうかを尋ねる (破壊的ではないため別枠色)。
	if m.confirmFoldPersist {
		titleLine := inputLabelStyle.Render("Fold state changed")
		bodyLine := inputTextStyle.Render("Persist fold state with [FOLD] tags?")
		hintLine := dimStyle.Render("y: save & close   n: close without saving   Esc: keep editing")
		content := titleLine + "\n" + bodyLine + "\n" + hintLine
		return infoModalBorderStyle.Width(confirmInnerW).Render(content)
	}

	var title, hint string
	switch m.mode {
	case ModeInsertChild:
		title = "Add Child"
	case ModeInsertSibling:
		title = "Add Sibling"
	case ModeEdit:
		title = "Edit"
	case ModeSaveAs:
		title = "Save As — enter filename"
		hint = "Enter: save  Tab: complete path  Esc: cancel"
	case ModeOpenFile:
		title = "Open File (:e) — enter path"
		hint = "Enter: open  ↑/↓: select  Tab: complete path  Esc: cancel"
	}
	if hint == "" {
		hint = "Enter: confirm  Alt+Enter/Ctrl+J: newline  Esc: cancel  Ctrl+\\: emoji  Ctrl+z/y: undo/redo"
	}

	titleLine := inputLabelStyle.Render(title)
	inputLine := renderInput(m.input, m.inputCursor, m.inputAnchor, inputTextStyle)
	hintLine := dimStyle.Render(hint)

	middle := inputLine
	if m.mode == ModeOpenFile {
		if matches := m.openFileMatches(m.input); len(matches) > 0 {
			sel := m.openFileSel
			if sel < 0 || sel >= len(matches) {
				sel = 0
			}
			listW := confirmInnerW
			var lines []string
			for i, mt := range matches {
				line := ansi.Truncate(mt.text, listW, "…")
				if lipgloss.Width(line) < listW {
					line += strings.Repeat(" ", listW-lipgloss.Width(line))
				}
				if i == sel {
					line = selectedStyle.Render(line)
				} else {
					line = dimStyle.Render(line)
				}
				lines = append(lines, line)
			}
			middle = inputLine + "\n" + strings.Join(lines, "\n")
		}
	}

	content := titleLine + "\n" + middle + "\n" + hintLine
	renderW := innerW
	if m.mode == ModeSaveAs || m.mode == ModeOpenFile {
		renderW = confirmInnerW
	}
	return modalBorderStyle.Width(renderW).Render(content)
}

// buildTodoPanel は画面右上に重ねるフロート TODO 一覧を描画する。
// items は描画した TODO ノードのスライスで、updateTodo がカーソル位置の
// ノードを参照するために使う。todoMode が hidden の場合は空文字列を返す。
// カーソル/スクロールはローカル変数でクランプし、Model を変更しない。
func (m Model) buildTodoPanel() (string, []*Node) {
	if m.todoMode == todoHidden {
		return "", nil
	}
	includeDone := m.todoMode == todoAll
	items := collectTodos(m.root, includeDone, m.todoSticky)

	// パネル幅: 画面幅の 1/3、最低 24、最大 60。タイトル/ヘルプバーで使う 2 行を控除。
	panelW := m.width / 3
	if panelW < 24 {
		panelW = 24
	}
	if panelW > 60 {
		panelW = 60
	}
	if panelW > m.width-2 {
		panelW = m.width - 2
	}
	innerW := panelW - 4 // ボーダー左右 + パディング左右
	if innerW < 10 {
		innerW = 10
	}

	// 表示できる本文行数: 画面高さからタイトル/ヘルプ/ボーダー/タイトル行を引く
	availH := m.height - 5
	if availH < 3 {
		availH = 3
	}
	bodyH := availH - 2 // タイトル行 + ヘルプ行
	if bodyH < 1 {
		bodyH = 1
	}

	// カーソルとスクロールをクランプ (描画用のローカル値; Model 自体は更新しない)
	cursor := m.todoCursor
	scroll := m.todoScroll
	if cursor < 0 {
		cursor = 0
	}
	if cursor >= len(items) {
		cursor = len(items) - 1
	}
	if cursor < 0 {
		cursor = 0
	}
	if scroll > cursor {
		scroll = cursor
	}
	if cursor-scroll >= bodyH {
		scroll = cursor - bodyH + 1
	}
	if scroll < 0 {
		scroll = 0
	}

	// タイトル
	modeLabel := "TODO"
	if m.todoMode == todoAll {
		modeLabel = "TODO (all)"
	}
	title := inputLabelStyle.Render(fmt.Sprintf("%s  %d", modeLabel, len(items)))

	// 本文
	var body strings.Builder
	if len(items) == 0 {
		empty := "(no TODOs)"
		if lipgloss.Width(empty) > innerW {
			empty = ansi.Truncate(empty, innerW, "")
		}
		empty += strings.Repeat(" ", innerW-lipgloss.Width(empty))
		body.WriteString(dimStyle.Render(empty))
		// 本文行数を bodyH に揃えるため空行を埋める
		for i := 1; i < bodyH; i++ {
			body.WriteString("\n" + strings.Repeat(" ", innerW))
		}
	} else {
		end := scroll + bodyH
		if end > len(items) {
			end = len(items)
		}
		for i := scroll; i < end; i++ {
			n := items[i]
			line := nodeFirstLine(n)
			truncated := ansi.Truncate(line, innerW, "…")
			if w := lipgloss.Width(truncated); w < innerW {
				truncated += strings.Repeat(" ", innerW-w)
			}
			switch {
			case i == cursor:
				truncated = selectedStyle.Render(truncated)
			case isCheckedNode(n):
				truncated = dimStyle.Strikethrough(true).Render(truncated)
			}
			if i > scroll {
				body.WriteString("\n")
			}
			body.WriteString(truncated)
		}
		// 行数を bodyH に揃える (パネル下端を固定するため)
		for i := end - scroll; i < bodyH; i++ {
			body.WriteString("\n" + strings.Repeat(" ", innerW))
		}
	}

	// ヘルプ行
	hint := "j/k:move  Space:check  Enter:jump  alt+T:filter  Esc:close"
	if lipgloss.Width(hint) > innerW {
		hint = ansi.Truncate(hint, innerW, "")
	}
	hintLine := dimStyle.Render(hint)

	content := title + "\n" + body.String() + "\n" + hintLine
	// lipgloss は Width に padding を含めて wrapAt = Width - padding を計算するため、
	// innerW (実コンテンツ幅) ぴったりの行を `Width(innerW)` で渡すと末尾語が次行に
	// 折り返される。padding 分を Width に足して wrapAt を innerW に揃える。
	return modalBorderStyle.Width(innerW + 2).Render(content), items
}

// applyTodoPanel は m.todoMode が hidden 以外なら背景に TODO パネルを重ねる。
// アクティブな入力モーダル中はパネルを抑止する (中央モーダルが見やすいため)。
func (m Model) applyTodoPanel(bg string) string {
	if m.todoMode == todoHidden {
		return bg
	}
	if m.mode != ModeNormal || m.confirmQuit || m.confirmFoldPersist || m.confirmNoSignature || m.linkPicker || m.emojiPicker || m.headerLevelPicker {
		return bg
	}
	panel, _ := m.buildTodoPanel()
	return overlayTopRight(bg, panel, m.width)
}

// overlayTopRight は panel を bg の右上 (タイトル行直下) に重ねる。
// panel が空文字列の場合は bg をそのまま返す。
func overlayTopRight(bg, panel string, screenW int) string {
	if panel == "" {
		return bg
	}
	bgLines := strings.Split(bg, "\n")
	panelLines := strings.Split(panel, "\n")
	panelW := 0
	for _, l := range panelLines {
		if w := lipgloss.Width(l); w > panelW {
			panelW = w
		}
	}
	startCol := screenW - panelW - 1
	if startCol < 0 {
		startCol = 0
	}
	startRow := 1 // タイトル行直下
	for mi, mLine := range panelLines {
		bgRow := startRow + mi
		if bgRow < 0 || bgRow >= len(bgLines) {
			continue
		}
		bgLines[bgRow] = overlayLine(bgLines[bgRow], mLine, startCol)
	}
	return strings.Join(bgLines, "\n")
}

// buildHeaderLevelPicker は alt+h / Shift+Y で表示するヘッダレベル選択モーダルを描画する。
// alt+h: 1〜6 の階層数を横並び表示し、現在値を強調する。
// Shift+Y: 0〜6 の階層数 (0 は全 bullet) を横並び表示する。
func (m Model) buildHeaderLevelPicker() string {
	innerW := 36
	if innerW > m.width-4 {
		innerW = m.width - 4
		if innerW < 18 {
			innerW = 18
		}
	}
	var titleLine, hintLine string
	low := minHeaderLevels
	if m.mdCopyPicker {
		low = 0
		titleLine = inputLabelStyle.Render("Copy as markdown  (header levels)")
		hintLine = dimStyle.Render("0-6: copy   Esc: cancel")
	} else {
		titleLine = inputLabelStyle.Render(fmt.Sprintf("Header levels  (current: %d)", m.headerLevels))
		hintLine = dimStyle.Render("1-6: select   Esc: cancel")
	}

	var row strings.Builder
	for i := low; i <= maxHeaderLevels; i++ {
		cell := fmt.Sprintf(" %d ", i)
		if !m.mdCopyPicker && i == m.headerLevels {
			cell = selectedStyle.Render(cell)
		} else {
			cell = inputTextStyle.Render(cell)
		}
		if i > low {
			row.WriteString(" ")
		}
		row.WriteString(cell)
	}
	rowStr := row.String()
	if w := lipgloss.Width(rowStr); w < innerW {
		rowStr += strings.Repeat(" ", innerW-w)
	}
	content := titleLine + "\n" + rowStr + "\n" + hintLine
	return modalBorderStyle.Width(innerW).Render(content)
}

// buildLinkPicker は alt+o で表示するリンク選択モーダルを描画する。
// ノードに含まれる markdown リンクをラベル + URL 形式で縦並びに一覧表示する。
func (m Model) buildLinkPicker() string {
	// モーダル幅は画面幅の 2/3 (最低 40 カラム)。
	modalW := m.width * 2 / 3
	if modalW < 40 {
		modalW = 40
	}
	if modalW > m.width-4 {
		modalW = m.width - 4
	}
	innerW := modalW - 4
	if innerW < 20 {
		innerW = 20
	}

	titleLine := inputLabelStyle.Render(fmt.Sprintf("Open link  (%d/%d)", m.linkPickerIdx+1, len(m.linkPickerLinks)))

	var body strings.Builder
	for i, link := range m.linkPickerLinks {
		line := link.label + "  " + dimStyle.Render(link.url)
		// 幅を innerW に揃えてから選択行だけ反転させる。
		truncated := ansi.Truncate(line, innerW, "…")
		if lipgloss.Width(truncated) < innerW {
			truncated += strings.Repeat(" ", innerW-lipgloss.Width(truncated))
		}
		if i == m.linkPickerIdx {
			truncated = selectedStyle.Render(truncated)
		}
		body.WriteString(truncated)
		if i < len(m.linkPickerLinks)-1 {
			body.WriteString("\n")
		}
	}

	hintLine := dimStyle.Render("↑↓/j/k: move   Enter: open   Esc: cancel")
	content := titleLine + "\n" + body.String() + "\n" + hintLine
	return modalBorderStyle.Width(innerW).Render(content)
}

// buildFindFilesPicker renders the "Find in Files" (g キー) オーバーレイ。
// 入力欄 + 非同期検索結果のリスト (ファイルパス:行番号 + 一致行) を表示する。
func (m Model) buildFindFilesPicker() string {
	modalW := m.width * 3 / 4
	if modalW < 50 {
		modalW = 50
	}
	if modalW > m.width-4 {
		modalW = m.width - 4
	}
	innerW := modalW - 4
	if innerW < 30 {
		innerW = 30
	}

	titleLine := inputLabelStyle.Render("Find in Files (g)")
	queryLine := renderInput(m.findQuery, m.findCursor, -1, inputTextStyle)

	var body strings.Builder
	switch {
	case len([]rune(strings.TrimSpace(m.findQuery))) < minFindQueryLen:
		body.WriteString(dimStyle.Render(fmt.Sprintf("Type at least %d characters…", minFindQueryLen)))
	case m.findBusy && len(m.findResults) == 0:
		body.WriteString(dimStyle.Render("Searching…"))
	case len(m.findResults) == 0:
		body.WriteString(dimStyle.Render("No matches"))
	default:
		for i, r := range m.findResults {
			loc := fmt.Sprintf("%s:%d", r.path, r.line)
			line := loc + "  " + r.text
			truncated := ansi.Truncate(line, innerW, "…")
			if lipgloss.Width(truncated) < innerW {
				truncated += strings.Repeat(" ", innerW-lipgloss.Width(truncated))
			}
			if i == m.findSel {
				truncated = selectedStyle.Render(truncated)
			}
			body.WriteString(truncated)
			if i < len(m.findResults)-1 {
				body.WriteString("\n")
			}
		}
	}

	hintLine := dimStyle.Render("↑↓: select   Enter: open   Esc: cancel")
	content := titleLine + "\n" + queryLine + "\n" + body.String() + "\n" + hintLine
	return modalBorderStyle.Width(innerW).Render(content)
}

// buildEmojiPicker renders the emoji picker overlay shown above the edit
// modal when toggled with Ctrl+\. Selected cell is highlighted.
func (m Model) buildEmojiPicker() string {
	// セル幅 6: 端末によって絵文字が幅 2〜3 でレンダリングされるばらつきを
	// 吸収するためのバッファ込み (理論幅 4 + 余白 2)。狭いと折返しが起きる。
	const cellW = 6
	innerW := emojiPickerCols * cellW

	titleLine := inputLabelStyle.Render("Emoji  (" + fmt.Sprintf("%d/%d", m.emojiPickerIdx+1, len(emojiList)) + ")")

	var grid strings.Builder
	for i, e := range emojiList {
		cell := " " + e + " "
		// 絵文字によって表示幅が 1 になることがある (異体字セレクタ無し)。
		// セル幅 cellW に揃えるためパディング。
		for lipgloss.Width(cell) < cellW {
			cell += " "
		}
		if i == m.emojiPickerIdx {
			cell = selectedStyle.Render(cell)
		}
		grid.WriteString(cell)
		if (i+1)%emojiPickerCols == 0 && i != len(emojiList)-1 {
			grid.WriteString("\n")
		}
	}

	hintLine := dimStyle.Render("←↑↓→: move   Enter: insert   Esc: cancel")
	content := titleLine + "\n" + grid.String() + "\n" + hintLine
	return modalBorderStyle.Width(innerW).Render(content)
}

// ---- Splash screen ----

// splashLogo is the ASCII banner rendered at the center of the splash screen.
// 69 columns wide, 6 rows tall.
var splashLogo = []string{
	"██╗     ██╗███╗   ███╗███╗   ██╗███████╗██╗      ██████╗ ██╗    ██╗",
	"██║     ██║████╗ ████║████╗  ██║██╔════╝██║     ██╔═══██╗██║    ██║",
	"██║     ██║██╔████╔██║██╔██╗ ██║█████╗  ██║     ██║   ██║██║ █╗ ██║",
	"██║     ██║██║╚██╔╝██║██║╚██╗██║██╔══╝  ██║     ██║   ██║██║███╗██║",
	"███████╗██║██║ ╚═╝ ██║██║ ╚████║██║     ███████╗╚██████╔╝╚███╔███╔╝",
	"╚══════╝╚═╝╚═╝     ╚═╝╚═╝  ╚═══╝╚═╝     ╚══════╝ ╚═════╝  ╚══╝╚══╝ ",
}

// splashSparkleChars / splashSparkleColors are cycled by frame+seed.
var splashSparkleChars = []string{"·", "✦", "✧", "✨", "⋆", "*", "˖", "•"}

// splashSparkleColors / splashLogoColors はテーマ適用時 (applyTheme)
// に現在のカラースロットから組み直される。ロゴ・きらめき共にテーマの
// メイン系 (Root / Main / Depth1 / Info) を循環させる。
var splashSparkleColors = []string{}
var splashLogoColors = []string{}

// sparkleAt decides whether a sparkle is lit at (row, col) for the given
// frame, and if so returns the styled glyph. Uses a simple deterministic
// hash so the field "twinkles" without allocating state.
func sparkleAt(row, col, frame int) (string, bool) {
	seed := row*73 + col*19 + (row+col)*7
	cycle := 24
	phase := ((seed % cycle) + frame) % cycle
	if phase >= 3 {
		return "", false
	}
	ch := splashSparkleChars[(seed/5+frame/4)%len(splashSparkleChars)]
	color := splashSparkleColors[(seed/11+frame/3)%len(splashSparkleColors)]
	return lipgloss.NewStyle().Foreground(lipgloss.Color(color)).Render(ch), true
}

// renderSplash builds the animated splash screen. Logo in the center with a
// rainbow shimmer; twinkling sparkles scattered across the empty rows.
func (m Model) renderSplash() string {
	w, h := m.width, m.height
	if w < 40 || h < 10 {
		// Terminal too small for the fancy logo — fall back to text.
		fallback := lipgloss.NewStyle().Bold(true).Foreground(lipgloss.Color("213")).Render("✨ LimnFlow ✨")
		prompt := dimStyle.Render("Start editing? [y/Enter]   Quit [n/Esc/q]")
		pad := strings.Repeat("\n", max(0, h/2-1))
		return pad + centerLine(fallback, w) + "\n\n" + centerLine(prompt, w)
	}

	logoH := len(splashLogo)
	logoW := 0
	for _, l := range splashLogo {
		if lw := lipgloss.Width(l); lw > logoW {
			logoW = lw
		}
	}
	logoStartRow := (h - logoH - 6) / 2
	if logoStartRow < 1 {
		logoStartRow = 1
	}
	logoStartCol := (w - logoW) / 2
	if logoStartCol < 0 {
		logoStartCol = 0
	}

	// Prompt lines go 3 rows below the logo.
	prompt1Row := logoStartRow + logoH + 2
	prompt2Row := prompt1Row + 1

	// Pre-render prompts (cycle brightness so they pulse gently).
	promptColor := "229"
	if (m.splashFrame/5)%2 == 0 {
		promptColor = "228"
	}
	prompt1 := lipgloss.NewStyle().Bold(true).Foreground(lipgloss.Color(promptColor)).Render("✨ Start editing? ✨")
	prompt2 := dimStyle.Render("[y / Enter] yes       [n / Esc / q] quit")

	// キラキラを表示する縦範囲をロゴの上下 sparkleBand 行ずつに限定する。
	const sparkleBand = 2
	// ロゴ周辺の横方向マージン — ロゴの左右 sparkleSideMargin 列だけに絞る
	// (画面全幅に出さず、ロゴ幅より少し広い帯で出す)。
	const sparkleSideMargin = 6
	sparkleLeft := logoStartCol - sparkleSideMargin
	if sparkleLeft < 0 {
		sparkleLeft = 0
	}
	sparkleRight := logoStartCol + logoW + sparkleSideMargin
	if sparkleRight > w {
		sparkleRight = w
	}
	topBandStart := logoStartRow - sparkleBand
	if topBandStart < 0 {
		topBandStart = 0
	}
	bottomBandEnd := logoStartRow + logoH + sparkleBand

	renderBand := func(row int) string {
		var sb strings.Builder
		sb.WriteString(strings.Repeat(" ", sparkleLeft))
		for c := sparkleLeft; c < sparkleRight; c++ {
			if glyph, ok := sparkleAt(row, c, m.splashFrame); ok {
				sb.WriteString(glyph)
			} else {
				sb.WriteRune(' ')
			}
		}
		return sb.String()
	}

	var sb strings.Builder
	for r := 0; r < h; r++ {
		switch {
		case r >= logoStartRow && r < logoStartRow+logoH:
			// Logo row — center and color each rune by (col + frame).
			line := splashLogo[r-logoStartRow]
			sb.WriteString(strings.Repeat(" ", logoStartCol))
			sb.WriteString(renderSplashLogoLine(line, m.splashFrame))
		case r == prompt1Row:
			sb.WriteString(centerLine(prompt1, w))
		case r == prompt2Row:
			sb.WriteString(centerLine(prompt2, w))
		case r >= topBandStart && r < logoStartRow:
			sb.WriteString(renderBand(r))
		case r >= logoStartRow+logoH && r < bottomBandEnd && r != prompt1Row && r != prompt2Row:
			sb.WriteString(renderBand(r))
		}
		if r < h-1 {
			sb.WriteString("\n")
		}
	}
	return sb.String()
}

// renderSplashLogoLine colors each non-space rune with a cycling hue based
// on column index and frame.
func renderSplashLogoLine(line string, frame int) string {
	var sb strings.Builder
	col := 0
	for _, r := range line {
		if r == ' ' {
			sb.WriteRune(r)
			col++
			continue
		}
		color := splashLogoColors[(col+frame/2)%len(splashLogoColors)]
		sb.WriteString(lipgloss.NewStyle().Foreground(lipgloss.Color(color)).Bold(true).Render(string(r)))
		col++
	}
	return sb.String()
}

// centerLine centers s within a row of w columns (measured by lipgloss.Width).
func centerLine(s string, w int) string {
	sw := lipgloss.Width(s)
	if sw >= w {
		return s
	}
	left := (w - sw) / 2
	right := w - sw - left
	return strings.Repeat(" ", left) + s + strings.Repeat(" ", right)
}

func max(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// ---- View ----

func (m Model) View() string {
	if m.width == 0 {
		return "Loading..."
	}

	if m.splash {
		return m.renderSplash()
	}

	// レンダラーの相対カーソル移動補正用に画面高さを記録する。
	imeScreenHeight.Store(int32(m.height))

	// マウス判定領域はフレーム単位で再構築する。renderMmap / ツリービュー
	// それぞれの描画ループで append される。
	if m.hits != nil {
		m.hits.targets = m.hits.targets[:0]
	}

	if m.viewMode == ViewModeMmap {
		return m.applyModal(m.applyTodoPanel(m.renderMmap()))
	}

	var sb strings.Builder

	// ── Help bar (rendered first to measure actual line count) ──
	helpText := "j/k:move  f:jump  Shift+↑↓/J/K:select  ^j/^k:reorder  ^h/^l:out/in  y:copy  Y:md-copy  p:paste(child)  P:paste(sibling)  o/Tab:child  a/Enter:sibling  i:edit  d:delete  u:undo  ^r:redo  Space:toggle/preview  alt+o:open link  /:search  n/N:next/prev  s:save  L:load  R:mmap  F:focus  ::open file  g:find in files  ]/[:switch tab  q:quit  Q:quit all"
	helpRendered := helpStyle.Width(m.width).Render(helpText)
	helpLines := strings.Count(helpRendered, "\n") + 1

	// ── Title bar ──
	filename := m.filename
	if filename == "" {
		filename = "(unsaved)"
	}
	modeLabel := ""
	switch m.mode {
	case ModeInsertChild:
		modeLabel = " [Add Child]"
	case ModeInsertSibling:
		modeLabel = " [Add Sibling]"
	case ModeEdit:
		modeLabel = " [Editing]"
	case ModeSaveAs:
		modeLabel = " [Save As]"
	case ModeOpenFile:
		modeLabel = " [Open File]"
	}
	if m.focusRoot != nil {
		modeLabel = " [Focus] " + modeLabel
	}
	modifiedMark := ""
	if m.modified {
		modifiedMark = "*"
	}
	titleText := fmt.Sprintf(" LimnFlow – %s%s [H%d]%s", modifiedMark, filename, m.headerLevels, modeLabel)
	sb.WriteString(titleStyle.Width(m.width).MaxWidth(m.width).Render(titleText) + "\n")

	// 各 View 行が必ず 1 ターミナル行に収まるよう、画面幅を超える内容は ANSI 対応で切り詰める。
	// これを怠ると lipgloss が Width(m.width) で内部 word-wrap を起こすか、ターミナル側で
	// 折り返しが発生し、複数行ノードや深いツリーのスクロール時に「描画残り」が出る。
	// さらに status / message / breadcrumb には複数行ノードの本文 (改行入り) が
	// nodePath 経由で流れ込み得るため、最初の改行で打ち切って 1 行に正規化する
	// (放置すると 1 sb.WriteString で複数視覚行を出力し linesRendered と実描画行数が
	// ずれて bubbletea の差分レンダラがトップ行を切り捨て、「上下のノード/パンくずが
	// 再描画されない」という症状を起こす)。
	clipLine := func(s string) string {
		if idx := strings.IndexByte(s, '\n'); idx >= 0 {
			s = s[:idx] + "…"
		}
		if m.width <= 0 {
			return s
		}
		if lipgloss.Width(s) <= m.width {
			return s
		}
		return ansi.Truncate(s, m.width, "")
	}

	// ── Tree area ──
	// Layout: 1 title + treeHeight + 1 input/msg + helpLines = height
	treeHeight := m.height - 2 - helpLines
	if treeHeight < 0 {
		treeHeight = 0
	}

	// Compute selection range for highlight.
	selLo, selHi := -1, -1
	if m.selectAnchor != -1 {
		selLo, selHi = m.selectAnchor, m.cursorIdx
		if selLo > selHi {
			selLo, selHi = selHi, selLo
		}
	}

	// ── Ghost node for insert modes ──
	// Compute the flat-list index where the ghost will appear, and its prefix.
	type ghostInfo struct {
		flatIdx int    // insert ghost before flat[flatIdx] (or at end when == len(flat))
		prefix  string // tree-drawing prefix for the ghost line
	}
	var ghost *ghostInfo
	effRoot := m.effectiveRoot()
	if m.mode == ModeInsertChild || m.mode == ModeInsertSibling {
		cursorDepth := depth(m.cursor, effRoot)
		gIdx := m.cursorIdx + 1
		for gIdx < len(m.flat) && depth(m.flat[gIdx], effRoot) > cursorDepth {
			gIdx++
		}
		var gPrefix string
		if m.mode == ModeInsertChild {
			gPrefix = insertionPrefix(m.cursor, true, effRoot)
		} else {
			gPrefix = insertionPrefix(m.cursor.Parent, isLastChild(m.cursor), effRoot)
		}
		ghost = &ghostInfo{flatIdx: gIdx, prefix: gPrefix}
	}

	// Scroll so that the ghost (if any) or cursor stays visible.
	// 各ノードは画像プレビューを持つと複数視覚行を占有するため、累積視覚行数で計算する
	// (旧実装は 1 ノード = 1 行前提だったので画像で行が増えるとカーソルが画面外へ滑り落ちていた)。
	visLinesAt := func(i int) int {
		if i < 0 || i >= len(m.flat) {
			return 0
		}
		// markdown テーブルはボックス罫線描画で行数が増え (N データ行 → N+4 行)、
		// コードフェンスはフェンス行が除去されて行数が減るため、raw の改行数では
		// 実描画行数を正しく測れない。nodeDisplayLines の結果長を使う。
		h := len(nodeDisplayLines(m.flat[i].Text))
		if h < 1 {
			h = 1
		}
		if path := extractImagePath(m.flat[i].Text); path != "" {
			if imgs, _ := getImagePreview(m.filename, path); len(imgs) > 0 {
				h += len(imgs)
			}
		}
		return h
	}
	bottomAnchor := m.cursorIdx
	if ghost != nil {
		bottomAnchor = ghost.flatIdx
	}
	// 末端 (cursor 行 or ghost 行) を 1 行ぶん必ず確保し、上方向にノードを足していけるだけ足す。
	// cursor 自身の画像行は画面外へ溢れて構わない (cursor 行さえ見えていれば OK)。
	scrollOffset := bottomAnchor
	acc := 1
	for i := bottomAnchor - 1; i >= 0; i-- {
		lc := visLinesAt(i)
		if acc+lc > treeHeight {
			break
		}
		acc += lc
		scrollOffset = i
	}
	// ghost 表示時に cursor が ghost より上にあるとき、ghost を bottomAnchor にすると
	// scrollOffset が cursor を追い抜いて cursor が画面外になることがある。cursor 表示優先。
	if scrollOffset > m.cursorIdx {
		scrollOffset = m.cursorIdx
	}
	// z キーによるカーソル中央寄せ: ghost が無いときに限り、cursor 行が
	// 画面中央付近に来るよう scrollOffset を引き上げる。
	if m.treeCenterCursor && ghost == nil && treeHeight > 0 {
		targetAbove := treeHeight / 2
		centerOffset := m.cursorIdx
		above := 0
		for i := m.cursorIdx - 1; i >= 0; i-- {
			lc := visLinesAt(i)
			if above+lc > targetAbove {
				break
			}
			above += lc
			centerOffset = i
		}
		scrollOffset = centerOffset
	}

	linesRendered := 0
	ghostRendered := false

	renderGhost := func() {
		if linesRendered >= treeHeight {
			return
		}
		// ghost では改行入力のプレビューとして 1 行目 + 省略記号のみ表示する。
		text := m.input
		if idx := strings.Index(text, "\n"); idx >= 0 {
			text = text[:idx] + "…"
		}
		line := clipLine(ghost.prefix + text + "▌")
		sb.WriteString(ghostStyle.Render(line) + "\n")
		linesRendered++
		ghostRendered = true
	}

	for i, n := range m.flat {
		// Inject ghost before flat[i] when we reach the insertion point.
		if ghost != nil && !ghostRendered && i == ghost.flatIdx && i >= scrollOffset {
			renderGhost()
		}

		if i < scrollOffset {
			continue
		}
		if linesRendered >= treeHeight {
			break
		}

		prefix := treePrefix(n, effRoot)
		expandMark := ""
		if len(n.Children) > 0 {
			if n.Expanded {
				expandMark = " ▾"
			} else {
				expandMark = " ▸"
			}
		}
		// 複数行ノードは 1 行目にプレフィックスを、2 行目以降は同幅の空白で揃える。
		// 展開マークは最終行にだけ付ける。markdown テーブルブロックはボックス罫線で描画する。
		textLines := nodeDisplayLines(n.Text)
		// EasyMotion 中はノード先頭にラベルバッジを差し込む。バッジ幅ぶん 2 行目以降の
		// インデント (contPad) も拡げて改行ありノードの整列を保つ。
		easyLabel, _ := m.easyMotionLabelFor(n)
		contPadW := lipgloss.Width(prefix)
		if easyLabel != "" {
			contPadW += easyMotionBadgeWidth
		}
		contPad := strings.Repeat(" ", contPadW)
		inSel := selLo != -1 && i >= selLo && i <= selHi
		nodeStartRow := linesRendered

		for li, tLine := range textLines {
			if linesRendered >= treeHeight {
				break
			}
			var linePrefix string
			if li == 0 {
				linePrefix = prefix
			} else {
				linePrefix = contPad
			}
			var suffix string
			if li == len(textLines)-1 {
				suffix = expandMark
			}
			isHover := n == m.hoverNode && n != m.cursor
			checked := isCheckedNode(n)
			var style lipgloss.Style
			var outerFG string
			switch {
			case n == m.cursor:
				style = selectedStyle.Width(m.width)
				outerFG = sgrFG(colorBase)
			case inSel:
				style = selectionStyle.Width(m.width)
				outerFG = sgrFG(colorText)
			case n == effRoot:
				style = rootNodeStyle
				outerFG = sgrFG(colorRoot)
			case depth(n, effRoot) == 1:
				style = depth1NodeStyle
				outerFG = sgrFG(colorMain)
			default:
				style = normalNodeStyle
				outerFG = sgrFG(colorText)
			}
			// チェック済みノードはダーク文字色で表示する (打消し線から変更)。
			// Foreground は lipgloss の useSpaceStyler を発火させないため
			// EasyMotion バッジ ANSI を破壊しない。インラインコード後の色復元用に
			// outerFG も dim 側へ揃える。cursor 行は selectedStyle の bg/fg で
			// 既に区別がつくため上書きしない (コントラスト維持)。
			if checked && n != m.cursor {
				style = style.Foreground(colorOverlay)
				outerFG = sgrFG(colorOverlay)
			}
			// hover の underline は lipgloss style に載せず手動 SGR で当てる。
			// (EasyMotion バッジ ANSI / OSC 8 ハイパーリンクなど内側の制御列を
			// lipgloss useSpaceStyler が破壊するのを避けるため。)
			// EasyMotion バッジは li==0 のとき prefix の直後に挿入する。
			badge := ""
			if li == 0 && easyLabel != "" {
				// badge 自体は strike/underline を受けない (=外側スタイルが両方無効)。
				badge = easyMotionBadge(easyLabel, outerFG, style.GetBold(), false, false)
			}
			processed := renderInlineCode(tLine, outerFG)
			processed = renderInlineBold(processed, style.GetBold())
			// 外側 strike は持たないので false を渡す (内側 ~~..~~ は通常通り適用)。
			processed = renderInlineStrike(processed, false)
			// hover はテキスト部分にだけ手動 SGR で underline を当てる。
			finalPrefix, finalBody, finalSuffix := linePrefix, processed, suffix
			if isHover {
				on := "\x1b[4m"
				off := "\x1b[24m"
				finalPrefix = on + linePrefix + off
				finalBody = on + processed + suffix + off
				finalSuffix = ""
			}
			line := clipLine(finalPrefix + badge + finalBody + finalSuffix)
			sb.WriteString(style.Render(line) + "\n")
			linesRendered++
		}

		// 画像プレビュー: ノードテキストに markdown 画像リンクが含まれていれば
		// ハーフブロックでレンダリングし、ノード行直下にインデント揃えで挿入する。
		if path := extractImagePath(n.Text); path != "" {
			if imgLines, _ := getImagePreview(m.filename, path); len(imgLines) > 0 {
				pad := strings.Repeat(" ", lipgloss.Width(prefix))
				for _, il := range imgLines {
					if linesRendered >= treeHeight {
						break
					}
					sb.WriteString(clipLine(pad+il) + "\n")
					linesRendered++
				}
			}
		}

		// このノードに割り当てた全表示行 (テキスト行 + 画像行) をクリック領域として登録。
		// 1 行目が画面外で打ち切られた場合は何も登録しない。
		// 画面行 = title(1) + linesRendered までに既にレンダリング済みの行数。
		if m.hits != nil && linesRendered > nodeStartRow {
			for r := nodeStartRow; r < linesRendered; r++ {
				m.hits.targets = append(m.hits.targets, hitTarget{
					row:  1 + r,
					col0: 0,
					col1: m.width,
					node: n,
				})
			}
		}
	}

	// Ghost at the end of the flat list (after all existing nodes).
	if ghost != nil && !ghostRendered && ghost.flatIdx >= scrollOffset {
		renderGhost()
	}

	// Fill remaining tree lines
	for linesRendered < treeHeight {
		sb.WriteString("\n")
		linesRendered++
	}

	// ── Input / Message line ──
	// 長いパス・メッセージで折り返しが発生すると help bar 行数の想定が狂うので
	// clipLine で必ず 1 行に収める。
	switch {
	case m.searching:
		// インクリメンタルサーチのプロンプト (no-match のときはエラー色にする)。
		line := " /" + m.searchQuery
		if m.msgIsErr && m.message != "" {
			sb.WriteString(errStyle.Render(clipLine(line+"   "+m.message)) + "\n")
		} else {
			sb.WriteString(okStyle.Render(clipLine(line)) + "\n")
		}
	case m.mode == ModeInsertChild || m.mode == ModeInsertSibling || m.mode == ModeEdit:
		sb.WriteString("\n") // blank placeholder — modal floats above
	default:
		if m.message != "" {
			if m.msgIsErr {
				sb.WriteString(errStyle.Render(clipLine(" "+m.message)) + "\n")
			} else {
				sb.WriteString(okStyle.Render(clipLine(" "+m.message)) + "\n")
			}
		} else {
			// Show current path
			path := nodePath(m.cursor)
			sb.WriteString(dimStyle.Render(clipLine(" "+path)) + "\n")
		}
	}

	// ── Help bar ──
	sb.WriteString(helpRendered)

	return m.applyModal(m.applyTodoPanel(sb.String()))
}

// applyModal overlays the input modal onto bg when in insert/edit mode.
// It also stores the IME cursor position so imeCursorWriter can move the
// terminal cursor to the input field after each frame flush.
func (m Model) applyModal(bg string) string {
	// リンク選択モーダルは他のモーダルとは独立に、通常モード中にも出る。
	if m.linkPicker {
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		return overlayCenter(bg, m.buildLinkPicker(), m.width, m.height)
	}
	if m.headerLevelPicker {
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		return overlayCenter(bg, m.buildHeaderLevelPicker(), m.width, m.height)
	}
	if m.findFiles {
		// Find in Files は入力欄を持つが、IME 変換パネル位置調整までは行わない
		// (検索クエリは基本 ASCII/コード片が中心のため、他のモーダルほど重要でない)。
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		return overlayCenter(bg, m.buildFindFilesPicker(), m.width, m.height)
	}
	if !m.confirmQuit && !m.confirmFoldPersist && !m.confirmNoSignature && m.mode != ModeInsertChild && m.mode != ModeInsertSibling && m.mode != ModeEdit && m.mode != ModeSaveAs && m.mode != ModeOpenFile {
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		return bg
	}
	modal := m.buildModal()
	modalLines := strings.Split(modal, "\n")
	modalH := len(modalLines)
	modalRenderW := 0
	for _, l := range modalLines {
		if w := lipgloss.Width(l); w > modalRenderW {
			modalRenderW = w
		}
	}
	startRow := (m.height - modalH) / 2
	if startRow < 1 {
		startRow = 1
	}
	startCol := (m.width - modalRenderW) / 2
	if startCol < 0 {
		startCol = 0
	}
	// 確認モーダルには入力欄が無いので IME カーソル配置は不要。
	if m.confirmQuit || m.confirmFoldPersist {
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		return overlayCenter(bg, modal, m.width, m.height)
	}
	// モーダル行構成: 0=上ボーダー, 1=タイトル, 2..=入力行(複数行可), ヒント, 下ボーダー
	// カーソル列: startCol + 1(左ボーダー) + 1(左パディング) + カーソル前テキスト幅
	// ANSI カーソル位置は 1-indexed。複数行入力ではカーソル行を数えて row に加算する。
	runesBefore := []rune(m.input)[:m.inputCursor]
	cursorLine := 0
	lineStart := 0
	for i, r := range runesBefore {
		if r == '\n' {
			cursorLine++
			lineStart = i + 1
		}
	}
	beforeOnLine := string(runesBefore[lineStart:])
	imeCursorRow.Store(int32(startRow + 2 + 1 + cursorLine))
	imeCursorCol.Store(int32(startCol + 2 + lipgloss.Width(beforeOnLine) + 1))
	withModal := overlayCenter(bg, modal, m.width, m.height)
	// 絵文字ピッカーは編集モーダルの上にさらに重ねる。表示中は IME 用の
	// カーソル位置調整も無効化する (入力欄は背後に隠れるため)。
	if m.emojiPicker {
		imeCursorRow.Store(0)
		imeCursorCol.Store(0)
		picker := m.buildEmojiPicker()
		withModal = overlayCenter(withModal, picker, m.width, m.height)
	}
	return withModal
}

// nodePath returns a breadcrumb path string for the node.
// renderInput renders the input string with a block cursor at pos and, if
// anchor != -1 and anchor != pos, a selection highlight over [min, max).
func renderInput(input string, pos, anchor int, style lipgloss.Style) string {
	runes := []rune(input)
	cursorStyle := lipgloss.NewStyle().
		Background(colorRoot).
		Foreground(colorBase)
	selStyle := lipgloss.NewStyle().
		Background(colorMain).
		Foreground(colorText)

	hasSel := anchor != -1 && anchor != pos
	selLo, selHi := 0, 0
	if hasSel {
		selLo, selHi = anchor, pos
		if selLo > selHi {
			selLo, selHi = selHi, selLo
		}
	}

	var sb strings.Builder
	cursorDrawn := false
	// ルーンを 1 つずつ検査し、改行は改行として、カーソル位置にはカーソルグリフを、
	// 選択範囲内のルーンには選択スタイルを当てて書き出す。改行はスタイルを当てない
	// (lipgloss.Render を横切ると改行が意図しない位置に書き出される可能性があるため)。
	for i, r := range runes {
		isCursor := i == pos && !cursorDrawn
		isSel := hasSel && i >= selLo && i < selHi

		if r == '\n' {
			if isCursor {
				sb.WriteString(cursorStyle.Render("▌"))
				cursorDrawn = true
			}
			sb.WriteString("\n")
			continue
		}

		switch {
		case isCursor:
			sb.WriteString(cursorStyle.Render(string(r)))
			cursorDrawn = true
		case isSel:
			sb.WriteString(selStyle.Render(string(r)))
		default:
			sb.WriteString(style.Render(string(r)))
		}
	}
	// 末尾にカーソルが残っている場合はブロックカーソルを追加表示する。
	if !cursorDrawn {
		sb.WriteString(cursorStyle.Render("▌"))
	}
	return sb.String()
}

// ---- Mmap view ----

// mmapGhost は挿入モード中にツリーへ仮挿入するプレースホルダ情報。
type mmapGhost struct {
	parent *Node // ghost が所属する親ノード
	idx    int   // parent.Children 内での挿入位置
	text   string
}

// flipBoxChar は罫線文字を左右反転した文字に変換する。
func flipBoxChar(r rune) rune {
	switch r {
	case '├':
		return '┤'
	case '┤':
		return '├'
	case '└':
		return '┘'
	case '┘':
		return '└'
	case '┌':
		return '┐'
	case '┐':
		return '┌'
	}
	return r
}

// mirrorPrefix はツリー描画プレフィックスを左右反転する。
// 例: "│   ├── " → " ──┤   │"
func mirrorPrefix(p string) string {
	runes := []rune(p)
	out := make([]rune, len(runes))
	for i, r := range runes {
		out[len(runes)-1-i] = flipBoxChar(r)
	}
	return string(out)
}

// mmapNodePos はサブツリー内でのカーソル位置を表す。
// lineIdx が -1 のままならカーソルはサブツリー外。
type mmapNodePos struct {
	lineIdx int // buildSubtreeLines が返す行スライス内の行番号
	col     int // その行内でノードテキストが始まる表示列オフセット
	width   int // ノードテキストの表示幅
}

// buildSubtreeLines は node とその展開済みサブツリーを表示行のスライスとして返す。
// 先頭行が node 自身、以降がインデント付きの子孫。
// mirror=true の場合、ツリー構造を左右反転してテキスト右端を基準に左側へ展開する。
// ghost が非 nil かつ ghost.parent がサブツリー内で展開済みの場合、
// ghost.idx の位置へ挿入プレビュー行を差し込む。
// cursorPos が非 nil かつサブツリー内でカーソルが見つかった場合、位置情報を書き込む。
// selectionSet に含まれるノードはカーソル以外でも選択スタイルで描画される。
// lineNodes は lines と同長で各行を所有するノードを返す (空白行・ghost 行は nil)。
func (m Model) buildSubtreeLines(n *Node, mirror bool, ghost *mmapGhost, cursorPos *mmapNodePos, selectionSet map[*Node]bool) ([]string, []*Node) {
	var lines []string
	var lineNodes []*Node

	styledLine := func(node *Node, raw string) string {
		isHover := node == m.hoverNode && node != m.cursor
		checked := isCheckedNode(node)
		var style lipgloss.Style
		var outerFG string
		switch {
		case node == m.cursor:
			style = selectedStyle
			outerFG = sgrFG(colorBase)
		case selectionSet[node]:
			style = selectionStyle
			outerFG = sgrFG(colorText)
		case depth(node, nil) == 1:
			style = depth1NodeStyle
			outerFG = sgrFG(colorMain)
		default:
			style = normalNodeStyle
			outerFG = sgrFG(colorText)
		}
		// チェック済みは打消し線ではなくダーク文字色で表現する。cursor 行は
		// selectedStyle のコントラストを保つため上書きしない。
		if checked && node != m.cursor {
			style = style.Foreground(colorOverlay)
			outerFG = sgrFG(colorOverlay)
		}
		processed := renderInlineCode(raw, outerFG)
		processed = renderInlineBold(processed, style.GetBold())
		processed = renderInlineStrike(processed, false)
		// hover の underline は lipgloss に任せず手動 SGR で当てる
		// (内側 OSC 8 ハイパーリンクや EasyMotion バッジを破壊しないため)。
		if isHover {
			processed = "\x1b[4m" + processed + "\x1b[24m"
		}
		return style.Render(processed)
	}

	// firstLineWidth は node のテキスト 1 行目 + (単一行なら展開マーク) の表示幅を返す。
	// 画像プレビュー幅調整やカーソル幅計算に使う。
	// markdown リンク `[label](url)` は linkifyText で label のみが描画されるため、
	// 生テキストではなく linkify 済みの幅で測る必要がある（URL が長いリンクで
	// カーソル中央計算が狂うのを防ぐ）。
	firstLineWidth := func(node *Node) int {
		lines := nodeDisplayLines(node.Text)
		first := ""
		if len(lines) > 0 {
			first = lines[0]
		}
		w := lipgloss.Width(first)
		if !strings.Contains(node.Text, "\n") && len(node.Children) > 0 {
			// " ▾" / " ▸" のぶん (スペース1 + 記号1 = 2)
			w += 2
		}
		return w
	}

	// contPrefix は複数行ノードの2行目以降・画像プレビュー行で使う継続インデントを返す。
	// prefix (祖先の縦線) はそのまま保持し、自ノード分の接続だけ conn に応じて
	// "│   " (兄弟がまだ続く) / "    " (自分が最後の兄弟) に差し替える。
	// 幅は prefix+conn と常に同じになるため、単純な空白パディングと置き換えても
	// レイアウト崩れは起きない。
	contPrefix := func(prefix, conn string) string {
		switch conn {
		case "├── ":
			return prefix + "│   "
		case "└── ":
			return prefix + "    "
		default:
			return strings.Repeat(" ", lipgloss.Width(prefix)+lipgloss.Width(conn))
		}
	}

	// emitNode は node のテキストを行ごとに展開して lines に追加する。
	// prefix, conn はツリー描画用の接続文字列 (非 mirror 時は左側、mirror 時は反転して右側)。
	// 複数行ノードの 2 行目以降は prefix+conn と同幅の空白でインデントする。
	// 展開マークは最終行にだけ付与する。カーソル位置は 1 行目基準で記録する。
	emitNode := func(node *Node, prefix, conn string) {
		mark := ""
		if len(node.Children) > 0 {
			if node.Expanded {
				mark = "▾"
			} else {
				mark = "▸"
			}
		}
		textLines := nodeDisplayLines(node.Text)
		prefW := lipgloss.Width(prefix) + lipgloss.Width(conn)

		// EasyMotion: ノードにラベルが割当てられていればバッジ文字列を構築する。
		// バッジ内の strike/underline は無効にし、後段でテキスト部分にのみ手動で
		// SGR を当てる (lipgloss の useSpaceStyler が rune ごとに SGR を巻いて
		// 内側 ANSI を破壊するのを避けるため)。
		easyLabel, _ := m.easyMotionLabelFor(node)
		var easyBadge string
		easyBadgeW := 0
		if easyLabel != "" {
			var outerFG string
			outerBold := false
			switch {
			case node == m.cursor:
				outerFG = sgrFG(colorBase)
				outerBold = true
			case selectionSet[node]:
				outerFG = sgrFG(colorText)
			case depth(node, nil) == 1:
				outerFG = sgrFG(colorMain)
				outerBold = true
			default:
				outerFG = sgrFG(colorText)
			}
			// チェック済みノード (cursor 行を除く) はバッジ後の復帰色も dim 側へ揃える。
			if isCheckedNode(node) && node != m.cursor {
				outerFG = sgrFG(colorOverlay)
			}
			easyBadge = easyMotionBadge(easyLabel, outerFG, outerBold, false, false)
			easyBadgeW = easyMotionBadgeWidth
		}

		// renderEasyMotionLine は li==0 で easymotion ラベルが付くノードの 1 行を
		// 描画する。style に Strikethrough/Underline を載せず、テキスト部分 (pre/post)
		// にのみ手動 SGR で適用するため、badge の ANSI が lipgloss useSpaceStyler に
		// 破壊されない。
		renderEasyMotionLine := func(pre, badge, post string) string {
			isHover := node == m.hoverNode && node != m.cursor
			checked := isCheckedNode(node)
			var style lipgloss.Style
			var outerFG string
			switch {
			case node == m.cursor:
				style = selectedStyle
				outerFG = sgrFG(colorBase)
			case selectionSet[node]:
				style = selectionStyle
				outerFG = sgrFG(colorText)
			case depth(node, nil) == 1:
				style = depth1NodeStyle
				outerFG = sgrFG(colorMain)
			default:
				style = normalNodeStyle
				outerFG = sgrFG(colorText)
			}
			// チェック済みは打消し線ではなくダーク文字色で表現する。Foreground は
			// useSpaceStyler を発火させないため EasyMotion バッジ ANSI を破壊しない。
			if checked && node != m.cursor {
				style = style.Foreground(colorOverlay)
				outerFG = sgrFG(colorOverlay)
			}
			processedPre := renderInlineCode(pre, outerFG)
			processedPre = renderInlineBold(processedPre, style.GetBold())
			processedPre = renderInlineStrike(processedPre, false)
			processedPost := renderInlineCode(post, outerFG)
			processedPost = renderInlineBold(processedPost, style.GetBold())
			processedPost = renderInlineStrike(processedPost, false)
			if isHover {
				on := "\x1b[4m"
				off := "\x1b[24m"
				processedPre = on + processedPre + off
				processedPost = on + processedPost + off
			}
			return style.Render(processedPre + badge + processedPost)
		}

		for li, raw := range textLines {
			tLine := raw // nodeDisplayLines が ANSI 装飾済みの行を返す
			isLast := li == len(textLines)-1
			var lineStr string
			useEasyMotionRender := li == 0 && easyBadge != ""
			var preBadge, postBadge string
			if mirror {
				markPart := ""
				if isLast && mark != "" {
					markPart = mark + " "
				}
				var rightPrefix string
				if li == 0 {
					rightPrefix = mirrorPrefix(conn) + mirrorPrefix(prefix)
				} else {
					rightPrefix = mirrorPrefix(contPrefix(prefix, conn))
				}
				if useEasyMotionRender {
					// mirror: テキストと右側コネクタの境界にバッジを差し込む。
					preBadge = markPart + tLine
					postBadge = rightPrefix
				} else if easyBadgeW > 0 {
					// 継続行は右辺アライメントを保つためテキスト先頭にバッジ幅ぶんの空白を入れる。
					lineStr = strings.Repeat(" ", easyBadgeW) + markPart + tLine + rightPrefix
				} else {
					lineStr = markPart + tLine + rightPrefix
				}
			} else {
				markPart := ""
				if isLast && mark != "" {
					markPart = " " + mark
				}
				var leftPrefix string
				if li == 0 {
					leftPrefix = prefix + conn
				} else {
					leftPrefix = contPrefix(prefix, conn)
				}
				if useEasyMotionRender {
					preBadge = leftPrefix
					postBadge = tLine + markPart
				} else if easyBadgeW > 0 {
					lineStr = leftPrefix + strings.Repeat(" ", easyBadgeW) + tLine + markPart
				} else {
					lineStr = leftPrefix + tLine + markPart
				}
			}
			if li == 0 && cursorPos != nil && cursorPos.lineIdx < 0 && node == m.cursor {
				cursorPos.lineIdx = len(lines)
				cursorPos.width = firstLineWidth(node)
				if mirror {
					cursorPos.col = 0
				} else {
					cursorPos.col = prefW
				}
			}
			if useEasyMotionRender {
				lines = append(lines, renderEasyMotionLine(preBadge, easyBadge, postBadge))
			} else {
				lines = append(lines, styledLine(node, lineStr))
			}
			lineNodes = append(lineNodes, node)
		}
	}

	// 画像プレビュー行をサブツリーへ追加するヘルパ。ノード行直後に呼び出す。
	// non-mirror: 左側に prefix 幅ぶんのスペースを入れて画像をノードテキスト位置へ揃える。
	// mirror    : 画像とノードテキストが共に左寄せになるよう、行全体の幅を nodeText+prefix
	//             に合わせて末尾を空白で埋める (画像が広い場合はそのまま)。
	appendImageLines := func(node *Node, prefix, conn string) {
		path := extractImagePath(node.Text)
		if path == "" {
			return
		}
		imgLines, imgW := getImagePreview(m.filename, path)
		if len(imgLines) == 0 {
			return
		}
		prefW := lipgloss.Width(prefix) + lipgloss.Width(conn)
		if mirror {
			totalW := firstLineWidth(node) + prefW
			connStr := mirrorPrefix(contPrefix(prefix, conn))
			for _, il := range imgLines {
				if imgW < totalW {
					gap := totalW - imgW
					if gap >= prefW {
						lines = append(lines, il+strings.Repeat(" ", gap-prefW)+connStr)
					} else {
						lines = append(lines, il+strings.Repeat(" ", gap))
					}
				} else {
					lines = append(lines, il)
				}
				lineNodes = append(lineNodes, node)
			}
		} else {
			pad := contPrefix(prefix, conn)
			for _, il := range imgLines {
				lines = append(lines, pad+il)
				lineNodes = append(lineNodes, node)
			}
		}
	}

	emitNode(n, "", "")
	appendImageLines(n, "", "")

	if n.Expanded {
		var walk func(node *Node, prefix string)
		walk = func(node *Node, prefix string) {
			hasGhost := ghost != nil && ghost.parent == node
			total := len(node.Children)
			if hasGhost {
				total++
			}
			for i := 0; i < total; i++ {
				isGhost := hasGhost && i == ghost.idx
				isLast := i == total-1
				conn := "├── "
				next := prefix + "│   "
				if isLast {
					conn = "└── "
					next = prefix + "    "
				}

				if isGhost {
					// ghost 行には改行プレビューを含めず、1 行目 + 省略記号のみを出す。
					ghostText := ghost.text
					if idx := strings.Index(ghostText, "\n"); idx >= 0 {
						ghostText = ghostText[:idx] + "…"
					}
					ghostBody := ghostText + "▌"
					var raw string
					if mirror {
						raw = ghostBody + mirrorPrefix(conn) + mirrorPrefix(prefix)
					} else {
						raw = prefix + conn + ghostBody
					}
					lines = append(lines, ghostStyle.Render(raw))
					lineNodes = append(lineNodes, nil)
					continue
				}

				childIdx := i
				if hasGhost && i > ghost.idx {
					childIdx = i - 1
				}
				child := node.Children[childIdx]
				emitNode(child, prefix, conn)
				appendImageLines(child, prefix, conn)
				if child.Expanded {
					walk(child, next)
				}
			}
		}
		walk(n, "")
	}
	return lines, lineNodes
}

// truncateLeftANSI は s から先頭 n カラム分の表示領域を取り除いた文字列を返す。
// ANSI エスケープシーケンス（CSI）は位置に関係なく全て保持する。
// カット境界を跨ぐワイド文字はルーンを破棄し、残った（カット境界より右側の）列数だけ
// 半角スペースで埋める。これにより出力の表示幅は常に naturalW - n になり、後続要素の
// 配置がずれない。
func truncateLeftANSI(s string, n int) string {
	if n <= 0 {
		return s
	}
	var out strings.Builder
	b := []byte(s)
	skipped := 0
	i := 0
	for i < len(b) {
		if b[i] == 0x1b {
			start := i
			i++
			if i < len(b) {
				switch b[i] {
				case '[':
					i++
					for i < len(b) {
						c := b[i]
						i++
						if c >= '@' && c <= '~' {
							break
						}
					}
				case ']':
					// OSC sequence: terminated by BEL (0x07) or ST (ESC\).
					i++
					for i < len(b) {
						c := b[i]
						if c == 0x07 {
							i++
							break
						}
						if c == 0x1b && i+1 < len(b) && b[i+1] == '\\' {
							i += 2
							break
						}
						i++
					}
				}
			}
			out.Write(b[start:i])
			continue
		}
		r, size := utf8.DecodeRune(b[i:])
		if skipped >= n {
			out.Write(b[i : i+size])
			i += size
			continue
		}
		w := runewidth.RuneWidth(r)
		if w == 0 {
			i += size
			continue
		}
		if skipped+w <= n {
			skipped += w
			i += size
			continue
		}
		// カット境界を跨ぐワイド文字：ルーンを破棄し、カット境界から右にはみ出した分だけ
		// 半角スペースで埋める。ルーンを残すと表示幅が 1 カラム余ってしまい、後段の配置が崩れる。
		for p := (skipped + w) - n; p > 0; p-- {
			out.WriteByte(' ')
		}
		skipped += w
		i += size
	}
	return out.String()
}

// placeMmapSegment は seg を displayStart 位置に配置し、[0, screenW) にクリップする。
// colOut は現時点までに書き込み済みの列数。必要に応じて空白パディングを挿入する。
// 返り値は新しい colOut（書き込み後の列位置）。
func placeMmapSegment(sb *strings.Builder, colOut int, seg string, displayStart, naturalW, screenW int) int {
	if naturalW <= 0 {
		return colOut
	}
	end := displayStart + naturalW
	if end <= 0 || displayStart >= screenW {
		return colOut
	}
	visStart := displayStart
	if visStart < 0 {
		visStart = 0
	}
	visEnd := end
	if visEnd > screenW {
		visEnd = screenW
	}
	if visStart > colOut {
		sb.WriteString(strings.Repeat(" ", visStart-colOut))
	}
	cutLeft := visStart - displayStart
	cutRight := end - visEnd
	out := seg
	if cutLeft > 0 {
		out = truncateLeftANSI(out, cutLeft)
	}
	targetW := naturalW - cutLeft - cutRight
	if targetW < 0 {
		targetW = 0
	}
	if cutRight > 0 {
		out = ansi.Truncate(out, targetW, "")
	}
	// ansi.Truncate や truncateLeftANSI がワイド文字を境界で丸ごと破棄すると
	// 表示幅が targetW より短くなり、後続セグメントの開始位置がずれる。末尾を
	// 半角スペースで埋めて必ず targetW カラムにそろえる。
	if actualW := lipgloss.Width(out); actualW < targetW {
		out += strings.Repeat(" ", targetW-actualW)
	}
	sb.WriteString(out)
	return visEnd
}

// renderMmap は放射状表示モードの画面文字列を返す。
// root を中央に配置し、奇数番目の子を右、偶数番目の子を左に展開する。
func (m Model) renderMmap() string {
	var sb strings.Builder

	// ── ヘルプバー ──
	helpText := "j/k:up/down  f:jump  J/K:select  h/l(←/→):parent/child  ^h/^l:out/in  y:copy  Y:md-copy  p/P:paste  d:delete  alt+←↑↓→:pan  Space:toggle  alt+o:open link  /:search  n/N:next/prev  s:save  R:tree mode  ::open file  g:find in files  ]/[:switch tab  q:quit  Q:quit all"
	helpRendered := helpStyle.Width(m.width).Render(helpText)
	helpLines := strings.Count(helpRendered, "\n") + 1

	// ── タイトルバー ──
	modifiedMark := ""
	if m.modified {
		modifiedMark = "*"
	}
	mmapFilename := m.filename
	if mmapFilename == "" {
		mmapFilename = "(unsaved)"
	}
	mmapModeLabel := " [Mmap]"
	if m.mode == ModeSaveAs {
		mmapModeLabel = " [Save As]"
	} else if m.mode == ModeOpenFile {
		mmapModeLabel = " [Open File]"
	}
	titleText := fmt.Sprintf(" LimnFlow – %s%s [H%d]%s", modifiedMark, mmapFilename, m.headerLevels, mmapModeLabel)
	sb.WriteString(titleStyle.Width(m.width).MaxWidth(m.width).Render(titleText) + "\n")

	// ── コンテンツ領域の高さ ──
	contentH := m.height - 2 - helpLines
	if contentH < 0 {
		contentH = 0
	}

	// 挿入モード中の ghost（仮挿入プレビュー）位置を算出
	var ghost *mmapGhost
	if m.mode == ModeInsertChild {
		ghost = &mmapGhost{
			parent: m.cursor,
			idx:    len(m.cursor.Children),
			text:   m.input,
		}
	} else if m.mode == ModeInsertSibling && m.cursor != m.root && m.cursor.Parent != nil {
		parent := m.cursor.Parent
		idx := len(parent.Children)
		for i, c := range parent.Children {
			if c == m.cursor {
				idx = i + 1
				break
			}
		}
		ghost = &mmapGhost{parent: parent, idx: idx, text: m.input}
	}

	// root の子を右（奇数番目 = index 0,2,4…）と左（偶数番目 = index 1,3,5…）に振り分け
	var rightChildren, leftChildren []*Node
	for i, child := range m.root.Children {
		if i%2 == 0 {
			rightChildren = append(rightChildren, child)
		} else {
			leftChildren = append(leftChildren, child)
		}
	}

	// 選択中ノードの集合を flat 上の [selectAnchor, cursorIdx] から構築する。
	selectionSet := map[*Node]bool{}
	if m.selectAnchor != -1 {
		lo, hi := m.selectAnchor, m.cursorIdx
		if lo > hi {
			lo, hi = hi, lo
		}
		for i := lo; i <= hi && i < len(m.flat); i++ {
			selectionSet[m.flat[i]] = true
		}
	}

	// カーソルがどのパネル（"root" / "right" / "left"）のどこに現れるかを追跡する。
	// buildSideLines 内で m.buildSubtreeLines から受け取った位置情報をパネル全体の行番号へ変換する。
	cursorSide := ""
	cursorLineIdx := -1
	cursorColInLine := 0
	cursorTextW := 0
	if m.cursor == m.root {
		cursorSide = "root"
	}

	buildSideLines := func(children []*Node, mirror bool, sideName string) ([]string, []*Node) {
		var lines []string
		var owners []*Node
		for i, child := range children {
			pos := mmapNodePos{lineIdx: -1}
			subLines, subOwners := m.buildSubtreeLines(child, mirror, ghost, &pos, selectionSet)
			if pos.lineIdx >= 0 && cursorSide == "" {
				cursorSide = sideName
				cursorLineIdx = len(lines) + pos.lineIdx
				cursorColInLine = pos.col
				cursorTextW = pos.width
			}
			lines = append(lines, subLines...)
			owners = append(owners, subOwners...)
			if i < len(children)-1 {
				lines = append(lines, "") // サブツリー間の空白行
				owners = append(owners, nil)
			}
		}
		return lines, owners
	}

	rightLines, rightOwners := buildSideLines(rightChildren, false, "right")
	leftLines, leftOwners := buildSideLines(leftChildren, true, "left")

	// ghost が root 直下の場合は buildSubtreeLines では検出されないので、
	// ghost.idx のパリティに応じたパネルへ単一行のプレビューを追加する。
	// 改行入力中はプレビューを 1 行 + 省略記号に丸め (複数行のまま流すと side panel
	// の lines 配列に \n を含む単一エントリが入り、レイアウト計算が崩れる)。
	if ghost != nil && ghost.parent == m.root {
		var ghostLine string
		ghostText := ghost.text
		if idx := strings.Index(ghostText, "\n"); idx >= 0 {
			ghostText = ghostText[:idx] + "…"
		}
		body := ghostText + "▌"
		if ghost.idx%2 == 0 {
			ghostLine = ghostStyle.Render(body)
			if len(rightLines) > 0 {
				rightLines = append(rightLines, "")
				rightOwners = append(rightOwners, nil)
			}
			rightLines = append(rightLines, ghostLine)
			rightOwners = append(rightOwners, nil)
		} else {
			ghostLine = ghostStyle.Render(body)
			if len(leftLines) > 0 {
				leftLines = append(leftLines, "")
				leftOwners = append(leftOwners, nil)
			}
			leftLines = append(leftLines, ghostLine)
			leftOwners = append(leftOwners, nil)
		}
	}

	// root ノードの表示 (Mmap の中央ブロックは 1 行前提のため、改行ありテキストは
	// 1 行目 + 省略記号に丸める。ツリー表示では全行が見られる。)
	rootFirstLine := m.root.Text
	if idx := strings.Index(rootFirstLine, "\n"); idx >= 0 {
		rootFirstLine = rootFirstLine[:idx] + "…"
	}
	rootTextPlain := linkifyText(rootFirstLine)
	rootHover := m.hoverNode == m.root && m.cursor != m.root
	rootChecked := isCheckedNode(m.root)
	var st lipgloss.Style
	var rootOuterFG string
	switch {
	case m.cursor == m.root:
		st = selectedStyle
		rootOuterFG = sgrFG(colorBase)
	case selectionSet[m.root]:
		st = selectionStyle
		rootOuterFG = sgrFG(colorText)
	default:
		st = rootNodeStyle
		rootOuterFG = sgrFG(colorRoot)
	}
	// チェック済み root はダーク文字色で表す (打消し線から変更)。
	// cursor が root に乗っている場合は selectedStyle のコントラストを保つため上書きしない。
	// インラインコード後の色復元用に outerFG も dim 側へ揃える。
	if rootChecked && m.cursor != m.root {
		st = st.Foreground(colorOverlay)
		rootOuterFG = sgrFG(colorOverlay)
	}
	rootTextPlain = renderInlineCode(rootTextPlain, rootOuterFG)
	// EasyMotion: root にラベルが割り当てられていれば先頭にバッジを挿入する。
	// 中央配置を保つため rootW にバッジ幅を加算する。
	rootEasyLabel, _ := m.easyMotionLabelFor(m.root)
	rootEasyBadge := ""
	if rootEasyLabel != "" {
		// バッジ自体には strike/underline を載せず、後段でテキスト部分にだけ手動 SGR で当てる。
		rootEasyBadge = easyMotionBadge(rootEasyLabel, rootOuterFG, st.GetBold(), false, false)
	}
	rootW := lipgloss.Width(rootTextPlain)
	if rootEasyBadge != "" {
		rootW += easyMotionBadgeWidth
	}
	rootTextPlain = renderInlineBold(rootTextPlain, st.GetBold())
	rootTextPlain = renderInlineStrike(rootTextPlain, false)
	// hover の underline は lipgloss に載せず手動 SGR でテキスト部分にだけ当てる
	// (内側 OSC 8 ハイパーリンクや EasyMotion バッジを破壊しないため)。
	if rootHover {
		on := "\x1b[4m"
		off := "\x1b[24m"
		rootTextPlain = on + rootTextPlain + off
	}
	rootRendered := st.Render(rootEasyBadge + rootTextPlain)

	// レイアウト計算
	centerX := m.width / 2
	rootCol := centerX - rootW/2
	if rootCol < 0 {
		rootCol = 0
	}

	// 縦方向の配置計算
	nRight := len(rightLines)
	nLeft := len(leftLines)
	totalH := nRight
	if nLeft > totalH {
		totalH = nLeft
	}
	if totalH < 1 {
		totalH = 1
	}
	rootRow := totalH / 2

	// 各サイドを rootRow を中心に上下均等配置
	rightStartRow := rootRow - nRight/2
	leftStartRow := rootRow - nLeft/2

	// 負にならないよう調整
	minStart := rightStartRow
	if leftStartRow < minStart {
		minStart = leftStartRow
	}
	if minStart < 0 {
		shift := -minStart
		rightStartRow += shift
		leftStartRow += shift
		rootRow += shift
	}

	// カーソルのコンテンツ座標（縦）と自然な表示開始カラム（横）を求める。
	// カーソル位置を画面中央へ持ってくるための自動パン量を算出するのに使う。
	var cursorContentRow int
	var cursorNaturalCol int
	cursorDisplayW := cursorTextW
	switch cursorSide {
	case "right":
		cursorContentRow = rightStartRow + cursorLineIdx
		cursorNaturalCol = rootCol + rootW + 1 + cursorColInLine
	case "left":
		cursorContentRow = leftStartRow + cursorLineIdx
		if cursorLineIdx >= 0 && cursorLineIdx < len(leftLines) {
			lw := lipgloss.Width(leftLines[cursorLineIdx])
			cursorNaturalCol = rootCol - 1 - lw + cursorColInLine
		} else {
			cursorNaturalCol = rootCol
		}
	default: // "root" またはフォールバック
		cursorContentRow = rootRow
		cursorNaturalCol = rootCol
		cursorDisplayW = rootW
	}

	// カーソルを画面中央に配置する自動パン量。
	// 手動パン（mmapPanX / mmapPanY）はこの上に加算される。
	autoPanX := m.width/2 - cursorDisplayW/2 - cursorNaturalCol
	panX := autoPanX + m.mmapPanX

	baseScrollOffset := cursorContentRow - contentH/2
	scrollOffset := baseScrollOffset + m.mmapPanY

	// クリップ後の表示範囲 [start,end) を画面範囲 [0,m.width) に丸めるヘルパ。
	clipRange := func(displayStart, naturalW int) (int, int, bool) {
		end := displayStart + naturalW
		if naturalW <= 0 || end <= 0 || displayStart >= m.width {
			return 0, 0, false
		}
		s := displayStart
		if s < 0 {
			s = 0
		}
		e := end
		if e > m.width {
			e = m.width
		}
		if s >= e {
			return 0, 0, false
		}
		return s, e, true
	}

	addHit := func(screenRow int, displayStart, naturalW int, node *Node) {
		if node == nil || m.hits == nil {
			return
		}
		s, e, ok := clipRange(displayStart, naturalW)
		if !ok {
			return
		}
		m.hits.targets = append(m.hits.targets, hitTarget{
			row:  screenRow,
			col0: s,
			col1: e,
			node: node,
		})
	}

	// コンテンツ行を生成
	for row := 0; row < contentH; row++ {
		dr := row + scrollOffset

		// 左パネルのテキスト（右寄せ）
		leftText := ""
		var leftNode *Node
		if li := dr - leftStartRow; li >= 0 && li < nLeft {
			leftText = leftLines[li]
			if li < len(leftOwners) {
				leftNode = leftOwners[li]
			}
		}

		// 右パネルのテキスト（左寄せ）
		rightText := ""
		var rightNode *Node
		if ri := dr - rightStartRow; ri >= 0 && ri < nRight {
			rightText = rightLines[ri]
			if ri < len(rightOwners) {
				rightNode = rightOwners[ri]
			}
		}

		// 中央（rootRow のみ root を表示）
		var centerText string
		centerW := rootW
		if dr == rootRow {
			centerText = rootRendered
		} else {
			centerText = strings.Repeat(" ", rootW)
		}

		lw := lipgloss.Width(leftText)
		rw := lipgloss.Width(rightText)

		// 論理配置（panX=0 のとき）
		//   左テキスト: [rootCol-1-lw, rootCol-1)
		//   root       : [rootCol, rootCol+rootW)
		//   右テキスト: [rootCol+rootW+1, rootCol+rootW+1+rw)
		// panX を加算して表示カラムに変換し、[0, m.width) にクリップする。
		var ls strings.Builder
		col := 0
		col = placeMmapSegment(&ls, col, leftText, rootCol-1-lw+panX, lw, m.width)
		col = placeMmapSegment(&ls, col, centerText, rootCol+panX, centerW, m.width)
		col = placeMmapSegment(&ls, col, rightText, rootCol+rootW+1+panX, rw, m.width)

		if col < m.width {
			ls.WriteString(strings.Repeat(" ", m.width-col))
		}

		// クリック判定領域を登録 (画面行 = タイトル分 +1)。
		screenRow := 1 + row
		addHit(screenRow, rootCol-1-lw+panX, lw, leftNode)
		if dr == rootRow {
			addHit(screenRow, rootCol+panX, rootW, m.root)
		}
		addHit(screenRow, rootCol+rootW+1+panX, rw, rightNode)

		sb.WriteString(ls.String() + "\n")
	}

	// ── ステータス行 ──
	// 長いメッセージ／パスが折り返して helpLines の想定を超えないよう、m.width で切り詰める。
	// 複数行ノードの本文が nodePath / m.message を経由して流れ込むと改行を含むので、
	// 最初の改行で打ち切って必ず 1 行に正規化する (流すと 1 sb.WriteString が複数視覚行を
	// 出力し View 全体が m.height 行を超えて bubbletea のレンダラが崩れる)。
	flatten := func(s string) string {
		if idx := strings.IndexByte(s, '\n'); idx >= 0 {
			s = s[:idx] + "…"
		}
		return s
	}
	statusLine := ""
	switch {
	case m.searching:
		line := " /" + m.searchQuery
		if m.msgIsErr && m.message != "" {
			statusLine = errStyle.Render(flatten(line + "   " + m.message))
		} else {
			statusLine = okStyle.Render(flatten(line))
		}
	case m.message != "":
		if m.msgIsErr {
			statusLine = errStyle.Render(flatten(" " + m.message))
		} else {
			statusLine = okStyle.Render(flatten(" " + m.message))
		}
	default:
		statusLine = dimStyle.Render(flatten(" " + nodePath(m.cursor)))
	}
	sb.WriteString(ansi.Truncate(statusLine, m.width, "") + "\n")

	// ── ヘルプバー ──
	sb.WriteString(helpRendered)
	return sb.String()
}

func nodePath(n *Node) string {
	var parts []string
	cur := n
	for cur != nil {
		parts = append([]string{cur.Text}, parts...)
		cur = cur.Parent
	}
	return strings.Join(parts, " > ")
}

// ---- App (multi-tab wrapper) ----
//
// App は複数の Model (＝タブ、1 ファイルにつき 1 つの編集状態) を束ね、
// 上部タブバーの描画と、タブ横断の操作 (":e" でのファイルオープン、
// タブ切り替え、"Q" での全タブ終了確認) を担当する。個々のタブの編集
// ロジックは一切変更せず、そのまま Model に委譲する。

// tabHit はタブバー上のクリック判定範囲。col は [start, end) の半開区間。
type tabHit struct {
	start, end, idx int
}

// tabHitMap は直近に描画したタブバーのクリック判定表を保持するポインタ。
// Model.hits と同じ理屈で、値レシーバの View() からでもポインタ越しに
// 書き換えて次の Update (マウスクリック) に反映できるようにする。
type tabHitMap struct {
	hits []tabHit
}

type App struct {
	tabs    []Model
	active  int
	width   int
	height  int
	tabHits *tabHitMap

	confirmQuitAll bool // true のとき "Q" による全タブ終了の破棄確認モーダルを表示中
}

func newApp(initial Model) App {
	return App{
		tabs:    []Model{initial},
		active:  0,
		tabHits: &tabHitMap{},
	}
}

// tabHeight はタブバー 1 行分を差し引いた、各タブに割り当てる高さを返す。
func (a App) tabHeight() int {
	h := a.height - 1
	if h < 0 {
		h = 0
	}
	return h
}

func (a App) anyModified() bool {
	for _, t := range a.tabs {
		if t.modified {
			return true
		}
	}
	return false
}

// openFile はパスを新規タブとして開き、アクティブタブにする。既に同じ
// ファイルを開いているタブがあればそれに切り替えるだけにする (vim の
// :e と同様、同一ファイルの重複タブは作らない)。ファイルが存在すれば
// 読み込み、存在しなければ (:e newfile.md のように) 空の新規文書として
// そのパスに紐付ける。読み込みに失敗した場合は、コマンドを実行した
// 側のタブ (呼び出し時点の a.active) にエラーメッセージを出し、タブは
// 増やさない。
// targetLine が空でなければ、開いた (または既に開いていた) タブの中から
// そのテキストを含むノードを探してカーソルを合わせる (Find in Files 用)。
func (a *App) openFile(path, targetLine string) {
	if path == "" {
		return
	}
	if absPath, err := filepath.Abs(path); err == nil {
		for i, t := range a.tabs {
			if t.filename == "" {
				continue
			}
			if tabAbs, err := filepath.Abs(t.filename); err == nil && tabAbs == absPath {
				a.active = i
				if targetLine != "" {
					a.tabs[i].jumpToNodeText(targetLine)
				}
				return
			}
		}
	}

	newTab := newModel(path)
	newTab.width = a.width
	newTab.height = a.tabHeight()
	if _, err := os.Stat(path); err == nil {
		if err := newTab.load(); err != nil {
			a.tabs[a.active].message = "Open failed: " + err.Error()
			a.tabs[a.active].msgIsErr = true
			return
		}
	}
	newTab.buildFlat()
	if targetLine != "" {
		newTab.jumpToNodeText(targetLine)
	}
	a.tabs = append(a.tabs, newTab)
	a.active = len(a.tabs) - 1
}

func (a App) Init() tea.Cmd {
	if len(a.tabs) == 0 {
		return nil
	}
	return a.tabs[a.active].Init()
}

// afterTabUpdate は個々のタブの Update 結果を受けて、タブ横断の後処理
// (新規タブオープン / タブを閉じる) を行う共通ヘルパー。
func (a App) afterTabUpdate(updated tea.Model, cmd tea.Cmd) (tea.Model, tea.Cmd) {
	newTab, ok := updated.(Model)
	if !ok {
		return a, cmd
	}

	if newTab.pendingOpenPath != "" {
		path := newTab.pendingOpenPath
		line := newTab.pendingOpenLine
		newTab.pendingOpenPath = ""
		newTab.pendingOpenLine = ""
		a.tabs[a.active] = newTab
		a.openFile(path, line)
		return a, nil
	}

	if newTab.wantClose {
		newTab.wantClose = false
		a.tabs = append(a.tabs[:a.active:a.active], a.tabs[a.active+1:]...)
		if len(a.tabs) == 0 {
			return a, tea.Quit
		}
		if a.active >= len(a.tabs) {
			a.active = len(a.tabs) - 1
		}
		return a, nil
	}

	a.tabs[a.active] = newTab
	return a, cmd
}

func (a App) Update(msg tea.Msg) (tea.Model, tea.Cmd) {
	if len(a.tabs) == 0 {
		return a, tea.Quit
	}

	switch msg := msg.(type) {
	case tea.WindowSizeMsg:
		a.width = msg.Width
		a.height = msg.Height
		inner := tea.WindowSizeMsg{Width: a.width, Height: a.tabHeight()}
		for i := range a.tabs {
			updated, _ := a.tabs[i].Update(inner)
			a.tabs[i] = updated.(Model)
		}
		return a, nil

	case tea.MouseMsg:
		if msg.Y == 0 {
			if !a.confirmQuitAll && msg.Action == tea.MouseActionPress && msg.Button == tea.MouseButtonLeft {
				if cur := a.tabs[a.active]; !cur.modalActive() {
					for _, h := range a.tabHits.hits {
						if msg.X >= h.start && msg.X < h.end && h.idx < len(a.tabs) {
							a.active = h.idx
							break
						}
					}
				}
			}
			return a, nil
		}
		msg.Y--
		updated, cmd := a.tabs[a.active].Update(msg)
		return a.afterTabUpdate(updated, cmd)

	case tea.KeyMsg:
		if a.confirmQuitAll {
			switch msg.String() {
			case "y", "Y":
				return a, tea.Quit
			case "n", "N", "esc", "ctrl+c":
				a.confirmQuitAll = false
			}
			return a, nil
		}

		if cur := a.tabs[a.active]; !cur.modalActive() {
			switch msg.String() {
			case "ctrl+tab", "]":
				if len(a.tabs) > 1 {
					a.active = (a.active + 1) % len(a.tabs)
				}
				return a, nil
			case "ctrl+shift+tab", "shift+tab", "[":
				if len(a.tabs) > 1 {
					a.active = (a.active - 1 + len(a.tabs)) % len(a.tabs)
				}
				return a, nil
			case "Q":
				if a.anyModified() {
					a.confirmQuitAll = true
					return a, nil
				}
				return a, tea.Quit
			}
		}
		updated, cmd := a.tabs[a.active].Update(msg)
		return a.afterTabUpdate(updated, cmd)

	default:
		updated, cmd := a.tabs[a.active].Update(msg)
		return a.afterTabUpdate(updated, cmd)
	}
}

// renderTabBar は画面最上部のタブ一覧を描画し、クリック判定表を更新する。
func (a App) renderTabBar() string {
	var b strings.Builder
	hits := make([]tabHit, 0, len(a.tabs))
	col := 0
	for i, t := range a.tabs {
		name := filepath.Base(t.filename)
		if t.filename == "" {
			name = "unsaved"
		}
		mark := ""
		if t.modified {
			mark = "*"
		}
		label := fmt.Sprintf(" %d:%s%s ", i+1, name, mark)
		style := tabInactiveStyle
		if i == a.active {
			style = tabActiveStyle
		}
		rendered := style.Render(label)
		w := lipgloss.Width(rendered)
		hits = append(hits, tabHit{start: col, end: col + w, idx: i})
		b.WriteString(rendered)
		col += w
	}
	if a.tabHits != nil {
		a.tabHits.hits = hits
	}

	bar := b.String()
	if col < a.width {
		bar += tabBarStyle.Render(strings.Repeat(" ", a.width-col))
	} else if col > a.width {
		bar = ansi.Truncate(bar, a.width, "")
	}
	return bar
}

// applyConfirmQuitAll は "Q" による全タブ終了確認モーダルを、合成済み画面
// (タブバー + アクティブタブの View) 全体に重ねて描画する。
func (a App) applyConfirmQuitAll(bg string) string {
	n := 0
	for _, t := range a.tabs {
		if t.modified {
			n++
		}
	}
	modalW := a.width
	if modalW < 24 {
		modalW = 24
	}
	halfW := a.width / 2
	if halfW < 28 {
		halfW = 28
	}
	if halfW > modalW {
		halfW = modalW
	}
	innerW := halfW - 4

	titleLine := inputLabelStyle.Render("Unsaved changes")
	bodyLine := inputTextStyle.Render(fmt.Sprintf("%d file(s) have unsaved changes. Discard and quit all?", n))
	hintLine := dimStyle.Render("y: discard & quit all   n/Esc: cancel")
	content := titleLine + "\n" + bodyLine + "\n" + hintLine

	imeCursorRow.Store(0)
	imeCursorCol.Store(0)
	return overlayCenter(bg, confirmModalBorderStyle.Width(innerW).Render(content), a.width, a.height)
}

func (a App) View() string {
	if len(a.tabs) == 0 {
		return ""
	}
	bar := a.renderTabBar()
	body := a.tabs[a.active].View()
	// Model.View() は自身の m.height (= タブバー分を引いた高さ) を
	// imeScreenHeight に記録するが、レンダラーの相対カーソル移動補正は
	// 実際の全画面行数 (タブバー含む a.height) を基準に行う必要があるため、
	// ここで実際の合計行数に補正する。ずれたままだとレンダラーの
	// CursorUp1 による再描画が 1 行ずれ、切り替え前のフレームの内容が
	// 一部の行に残ってしまう。
	imeScreenHeight.Store(int32(a.height))
	if imeCursorRow.Load() != 0 {
		imeCursorRow.Add(1)
	}
	full := bar + "\n" + body
	if a.confirmQuitAll {
		full = a.applyConfirmQuitAll(full)
	}
	return full
}

// ---- Main ----

func main() {
	// コマンドライン引数でファイルが指定された場合のみファイルと紐付けて起動する。
	// 指定が無いときは filename を空のまま起動し、保存時に Save As モーダルで
	// パスを確認してからファイルを作成する。
	filename := ""
	if len(os.Args) > 1 {
		filename = os.Args[1]
	}

	m := newModel(filename)

	// ~/.limnflow から起動時の設定を反映する。設定ファイルが無ければ既定値のまま。
	cfg := loadUserConfig()
	if cfg.startModeSet {
		m.viewMode = cfg.startMode
	}
	// テーマ (プリセット + 個別上書き) を適用。
	applyTheme(resolveTheme(cfg))

	// ファイル未指定時は起動スプラッシュを表示してから編集に入るか確認する。
	if filename == "" {
		m.splash = true
	}

	// Auto-load only when a filename was supplied and the file already exists.
	if filename != "" {
		if _, err := os.Stat(filename); err == nil {
			if err := m.load(); err != nil {
				fmt.Fprintf(os.Stderr, "warning: failed to load %s: %v\n", filename, err)
			} else {
				m.buildFlat()
			}
		}
	}

	app := newApp(m)

	p := tea.NewProgram(app, tea.WithAltScreen(), tea.WithMouseAllMotion(), tea.WithOutput(&imeCursorWriter{inner: os.Stdout}))
	if _, err := p.Run(); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		os.Exit(1)
	}
}
