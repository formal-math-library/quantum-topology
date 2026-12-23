import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketLevels
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes
import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Simple tangles and the levels of parenthesised diagrams

A simple tangle `Canon.SlicedTangle.Slice` has one crossing, minimum or maximum with vertical
strands on both sides. A level `Kontsevich.Level` of a parenthesised diagram has besides this a
bracketing of the points on its two cuts, and some levels only move brackets.

## Main result

* `Published3.Links.SliceLevel.slice_agreement`: a level that does not move brackets is a simple
  tangle with bracketings, and every simple tangle without colours and coupons arises in this way.
-/

open Canon.SlicedTangle
open Diagram (Elementary)
open Diagram.Sliced (orientedRow)
open Kontsevich (Level)

namespace Published3.Links.SliceLevel

/-- The elementary piece of a simple tangle. -/
def piece : Generator Unit (NoCoupon Unit) → Elementary
  | .crossing _ _ o => if o then .crossPos else .crossNeg
  | .cup _ => .min
  | .cap _ => .max
  | .coupon box => box.elim

/-- The picture of a simple tangle: its elementary pieces from left to right. -/
def row (s : Slice Unit (NoCoupon Unit)) : List Elementary :=
  List.replicate s.left.length .id ++ piece s.gen :: List.replicate s.right.length .id

/-- The directions of the strands at the points of a horizontal line, `true` for upwards. -/
def directions (u : List (Canon.TangleEnd Unit)) : List Bool := u.map Prod.snd

/-- The level `l` draws the simple tangle `s`: both have the same picture, and their strands have
the same directions on the line below and on the line above. -/
structure Draws (l : Level) (s : Slice Unit (NoCoupon Unit)) : Prop where
  /-- The pictures agree. -/
  row_eq : row s = l.shape.row
  /-- The directions on the line below agree. -/
  src_eq : directions s.src = Level.signList l.bottom
  /-- The directions on the line above agree. -/
  tgt_eq : directions s.tgt = Level.signList l.top

/-- The level only moves brackets. -/
def IsMove (l : Level) : Prop :=
  ∃ (r : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (A B C : FreeMagma Unit),
    l.shape = .move r t i A B C (hi := hi)

/-- Vertical strands on the left of a row are the same above and below. -/
theorem exists_left {r : List Elementary} : ∀ {i : ℕ} {t b : List Bool},
    orientedRow (List.replicate i .id ++ r) t b = true →
      ∃ L t' b', L.length = i ∧ t = L ++ t' ∧ b = L ++ b' ∧ orientedRow r t' b' = true
  | 0, t, b, h => ⟨[], t, b, rfl, rfl, rfl, h⟩
  | i + 1, [], b, h => by simp [List.replicate_succ, orientedRow] at h
  | i + 1, x :: t, [], h => by simp [List.replicate_succ, orientedRow] at h
  | i + 1, x :: t, y :: b, h => by
    rw [List.replicate_succ, List.cons_append, orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨L, t', b', rfl, rfl, rfl, h'⟩ := exists_left h
    exact ⟨x :: L, t', b', rfl, rfl, rfl, h'⟩

/-- A row of vertical strands is the same above and below. -/
theorem eq_of_vertical {n : ℕ} {t b : List Bool}
    (h : orientedRow (List.replicate n .id) t b = true) : t.length = n ∧ b = t := by
  rw [← List.append_nil (List.replicate n _)] at h
  obtain ⟨L, t', b', rfl, rfl, rfl, h'⟩ := exists_left h
  match t', b', h' with
  | [], [], _ => exact ⟨by simp, rfl⟩

/-- Vertical strands have directions that fit. -/
theorem orientedRow_vertical (L : List (Canon.TangleEnd Unit)) :
    orientedRow (List.replicate L.length .id) (directions L) (directions L) = true := by
  have h := Kontsevich.orientedRow_replicate (directions L)
  rwa [directions, List.length_map] at h

/-- The directions of a simple tangle fit its picture. -/
theorem orientedRow_row (s : Slice Unit (NoCoupon Unit)) :
    orientedRow (row s) (directions s.tgt) (directions s.src) = true := by
  obtain ⟨L, g, R⟩ := s
  have h := orientedRow_vertical R
  have hL := fun (r : List Elementary) (t b : List Bool) =>
    Kontsevich.orientedRow_replicate_append r t b (directions L)
  simp only [directions, List.length_map] at h hL
  rcases g with ⟨a, b, o⟩ | a | a | box
  · cases o <;> simp [row, piece, directions, Slice.tgt, Slice.src, Generator.src, Generator.tgt,
      hL, orientedRow, h]
  · simp [row, piece, directions, Slice.tgt, Slice.src, Generator.src, Generator.tgt,
      hL, orientedRow, h, Canon.TangleEnd.flip]
  · simp [row, piece, directions, Slice.tgt, Slice.src, Generator.src, Generator.tgt,
      hL, orientedRow, h, Canon.TangleEnd.flip]
  · exact box.elim

/-- A level with a given shape and given directions that fit. -/
theorem exists_level (l : Level.Shape) {t b : List Bool} (h : orientedRow l.row t b = true) :
    ∃ x : Level, x.shape = l ∧ Level.signList x.top = t ∧ Level.signList x.bottom = b := by
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  obtain ⟨ht, hb, -⟩ := Level.Shape.dirs_of_orientedRow h
  exact ⟨⟨l, f l.above t, f l.below b, (hf _ _ ht).1, (hf _ _ hb).1, by
    rw [(hf _ _ ht).2, (hf _ _ hb).2]; exact h⟩, rfl, (hf _ _ ht).2, (hf _ _ hb).2⟩

/-- Every simple tangle is the picture of a level. -/
theorem exists_shape (s : Slice Unit (NoCoupon Unit)) : ∃ l : Level.Shape, l.row = row s := by
  obtain ⟨L, g, R⟩ := s
  have hi : L.length < (Kontsevich.leftComb (L.length + R.length)).length := by simp
  rcases g with ⟨a, b, o⟩ | a | a | box
  · exact ⟨.crossing o _ L.length (hi := hi), by simp [Level.Shape.row, row, piece]⟩
  · exact ⟨.cup _ L.length (hi := hi), by simp [Level.Shape.row, row, piece]⟩
  · exact ⟨.cap _ L.length (hi := hi), by simp [Level.Shape.row, row, piece]⟩
  · exact box.elim

/-- The place of a piece in a row of vertical strands. -/
theorem replicate_inj {p q : Elementary} (hp : p ≠ .id) (hq : q ≠ .id) :
    ∀ {m n : ℕ} {r s : List Elementary},
      List.replicate m .id ++ p :: r = List.replicate n .id ++ q :: s → m = n ∧ p = q ∧ r = s
  | 0, 0, r, s, h => by simpa using h
  | 0, n + 1, r, s, h => by simp [List.replicate_succ, hp] at h
  | m + 1, 0, r, s, h => by simp [List.replicate_succ, Ne.symm hq] at h
  | m + 1, n + 1, r, s, h => by
    obtain ⟨h1, h2⟩ := replicate_inj hp hq (m := m) (n := n) (r := r) (s := s)
      (by simpa [List.replicate_succ] using h)
    exact ⟨congrArg _ h1, h2⟩

/-- The piece of a simple tangle is no vertical strand. -/
theorem piece_ne_id (g : Generator Unit (NoCoupon Unit)) : piece g ≠ .id := by
  rcases g with ⟨a, b, o⟩ | a | a | box
  · cases o <;> simp [piece]
  · simp [piece]
  · simp [piece]
  · exact box.elim

/-- Without colours, the ends on a line are determined by their directions. -/
theorem directions_injective : Function.Injective directions :=
  List.map_injective_iff.2 fun _ _ h => Prod.ext rfl h

/-- A simple tangle is determined by its picture and the directions on its two lines. -/
theorem eq_of_row_eq {s s' : Slice Unit (NoCoupon Unit)} (h : row s = row s')
    (hs : directions s.src = directions s'.src) (ht : directions s.tgt = directions s'.tgt) :
    s = s' := by
  obtain ⟨L, g, R⟩ := s
  obtain ⟨L', g', R'⟩ := s'
  obtain ⟨h1, h2, -⟩ := replicate_inj (piece_ne_id g) (piece_ne_id g') h
  obtain ⟨rfl, hs⟩ := List.append_inj (directions_injective hs) h1
  obtain ⟨-, ht⟩ := List.append_inj (directions_injective ht) h1
  rcases g with ⟨a, b, o⟩ | a | a | box
  · rcases g' with ⟨a', b', o'⟩ | a' | a' | box'
    · obtain rfl : o = o' := by cases o <;> cases o' <;> simp_all [piece]
      simp only [Generator.src, List.cons_append, List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      rfl
    · cases o <;> simp [piece] at h2
    · cases o <;> simp [piece] at h2
    · exact box'.elim
  · rcases g' with ⟨a', b', o'⟩ | a' | a' | box'
    · cases o' <;> simp [piece] at h2
    · simp only [Generator.tgt, List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, -, rfl⟩ := ht
      rfl
    · simp [piece] at h2
    · exact box'.elim
  · rcases g' with ⟨a', b', o'⟩ | a' | a' | box'
    · cases o' <;> simp [piece] at h2
    · simp [piece] at h2
    · simp only [Generator.src, List.cons_append, List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      rfl
    · exact box'.elim
  · exact box.elim

/-- A level draws a simple tangle or moves brackets. -/
theorem exists_draws (l : Level) : IsMove l ∨ ∃ s, Draws l s := by
  obtain ⟨sh, top, bottom, h1, h2, h⟩ := l
  cases sh with
  | @crossing pos t i hi =>
    right
    rw [Level.Shape.row, List.append_assoc] at h
    obtain ⟨L, t', b', hL, ht, hb, h'⟩ := exists_left h
    match t', b' with
    | [], _ => cases pos <;> simp [orientedRow] at h'
    | [_], _ => cases pos <;> simp [orientedRow] at h'
    | _, [] => cases pos <;> simp [orientedRow] at h'
    | _, [_] => cases pos <;> simp [orientedRow] at h'
    | x :: y :: R, z :: w :: R' =>
      have h3 : (x = w ∧ y = z) ∧
          orientedRow (List.replicate (t.length - 1 - i) .id) R R' = true := by
        cases pos <;> simpa [orientedRow] using h'
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h3
      obtain ⟨hR, rfl⟩ := eq_of_vertical h3
      refine ⟨⟨L.map (Prod.mk ()), .crossing ((), y) ((), x) pos, R'.map (Prod.mk ())⟩, ?_, ?_, ?_⟩
      · simp [row, piece, Level.Shape.row, hL, hR]
      · simp [Slice.src, Generator.src, directions, hb]
      · simp [Slice.tgt, Generator.tgt, directions, ht]
  | @cap t i hi =>
    right
    rw [Level.Shape.row, List.append_assoc] at h
    obtain ⟨L, t', b', hL, ht, hb, h'⟩ := exists_left h
    match b' with
    | [] => simp [orientedRow] at h'
    | [_] => simp [orientedRow] at h'
    | x :: y :: R' =>
      have h3 : x ≠ y ∧ orientedRow (List.replicate (t.length - 1 - i) .id) t' R' = true := by
        simpa [orientedRow] using h'
      obtain ⟨hR, rfl⟩ := eq_of_vertical h3.2
      obtain rfl : y = !x := by cases x <;> cases y <;> simp at h3 ⊢
      refine ⟨⟨L.map (Prod.mk ()), .cap ((), x), R'.map (Prod.mk ())⟩, ?_, ?_, ?_⟩
      · simp [row, piece, Level.Shape.row, hL, hR]
      · simp [Slice.src, Generator.src, directions, hb, Canon.TangleEnd.flip]
      · simp [Slice.tgt, Generator.tgt, directions, ht]
  | @cup t i hi =>
    right
    rw [Level.Shape.row, List.append_assoc] at h
    obtain ⟨L, t', b', hL, ht, hb, h'⟩ := exists_left h
    match t' with
    | [] => simp [orientedRow] at h'
    | [_] => simp [orientedRow] at h'
    | x :: y :: R =>
      have h3 : x ≠ y ∧ orientedRow (List.replicate (t.length - 1 - i) .id) R b' = true := by
        simpa [orientedRow] using h'
      obtain ⟨hR, rfl⟩ := eq_of_vertical h3.2
      obtain rfl : y = !x := by cases x <;> cases y <;> simp at h3 ⊢
      refine ⟨⟨L.map (Prod.mk ()), .cup ((), x), b'.map (Prod.mk ())⟩, ?_, ?_, ?_⟩
      · simp [row, piece, Level.Shape.row, hL, hR]
      · simp [Slice.src, Generator.src, directions, hb]
      · simp [Slice.tgt, Generator.tgt, directions, ht, Canon.TangleEnd.flip]
  | @move r t i A B C hi => exact Or.inl ⟨r, t, i, hi, A, B, C, rfl⟩

/-- **Simple tangles.** A level of a parenthesised diagram moves brackets or draws exactly one
simple tangle, and every simple tangle without colours and coupons is drawn by a level. -/
theorem slice_agreement :
    (∀ l : Level, IsMove l ∨ ∃! s, Draws l s) ∧
      ∀ s : Slice Unit (NoCoupon Unit), ∃ l, Draws l s := by
  constructor
  · intro l
    refine (exists_draws l).imp_right fun ⟨s, hs⟩ => ⟨s, hs, fun s' (hs' : Draws l s') => ?_⟩
    exact eq_of_row_eq (hs'.row_eq.trans hs.row_eq.symm) (hs'.src_eq.trans hs.src_eq.symm)
      (hs'.tgt_eq.trans hs.tgt_eq.symm)
  · intro s
    obtain ⟨sh, hsh⟩ := exists_shape s
    obtain ⟨l, hl, ht, hb⟩ := exists_level sh (hsh ▸ orientedRow_row s)
    exact ⟨l, ⟨hl ▸ hsh.symm, hb.symm, ht.symm⟩⟩

end Published3.Links.SliceLevel
