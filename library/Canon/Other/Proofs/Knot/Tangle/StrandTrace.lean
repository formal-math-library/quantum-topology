import Canon.Other.Proofs.Knot.Tangle.Sliced
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Tracing the strands of a sliced diagram

Reading a coupon-free sliced diagram from the bottom, the pieces of strand seen so far are
numbered: a minimum starts a new piece, a maximum joins two pieces or closes one up. At the top
of a diagram without end points the pieces are its components. A bottom tangle is a diagram all
of whose pieces are arcs that join neighbouring bottom points, from the right one to the left.
-/

namespace Canon

namespace SlicedTangle

universe u

variable {κ : Type u}

/-- The numbered pieces of strand below a line: how many there are, and which of them holds each
point of the line and each point of the bottom. -/
abbrev StrandTrace (s t : List (TangleEnd κ)) : Type :=
  Σ n : ℕ, (Fin t.length → Fin n) × (Fin s.length → Fin n)

namespace StrandTrace

variable {s t : List (TangleEnd κ)}

/-- The number of pieces. -/
abbrev numPieces (p : StrandTrace s t) : ℕ := p.1

/-- The piece at a point of the current line. -/
abbrev top (p : StrandTrace s t) : Fin t.length → Fin p.numPieces := p.2.1

/-- The piece at a point of the bottom line. -/
abbrev bottom (p : StrandTrace s t) : Fin s.length → Fin p.numPieces := p.2.2

/-- Below the bottom line each point is a piece of its own. -/
def initial (s : List (TangleEnd κ)) : StrandTrace s s := ⟨s.length, _root_.id, _root_.id⟩

/-- The position on the line of the `i`-th end in the middle part. -/
def middle (l m r : List (TangleEnd κ)) (i : Fin m.length) : Fin (l ++ (m ++ r)).length :=
  ⟨l.length + i, by have := i.2; simp only [List.length_append]; omega⟩

/-- The position of an end that lies beside the middle part, when that part is replaced. -/
def beside (l m m' r : List (TangleEnd κ)) (j : Fin (l ++ (m ++ r)).length)
    (h : j.1 < l.length ∨ l.length + m.length ≤ j.1) : Fin (l ++ (m' ++ r)).length :=
  ⟨if j.1 < l.length then j.1 else j.1 - m.length + m'.length, by
    have := j.2
    simp only [List.length_append] at this ⊢
    split <;> omega⟩

/-- A crossing: the two pieces change places. -/
def addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) : StrandTrace s (l ++ ([b, a] ++ r)) :=
  ⟨p.numPieces, fun j =>
    if j.1 = l.length then p.top (middle l [a, b] r ⟨1, by simp⟩)
    else if j.1 = l.length + 1 then p.top (middle l [a, b] r ⟨0, by simp⟩)
    else p.top ⟨j.1, by simpa using j.2⟩, p.bottom⟩

/-- A minimum: a new piece, with the last number. -/
def addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) : StrandTrace s (l ++ ([a, a.flip] ++ r)) :=
  ⟨p.numPieces + 1, fun j =>
    if h : j.1 < l.length ∨ l.length + 2 ≤ j.1 then
      (p.top (beside l [a, a.flip] [] r j h)).castSucc
    else Fin.last _, fun j => (p.bottom j).castSucc⟩

/-- A maximum: the piece `j` disappears into the piece `i`. -/
def absorb {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (x : Fin (n + 1)) : Fin n :=
  if hx : x = j then (finSuccEquiv' j i).get (by
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq h
    simp [← hy]) else (finSuccEquiv' j x).get (by
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hx
    simp [← hy])

/-- A maximum: it joins two pieces into one, or closes a piece up. -/
def addCap (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    StrandTrace s (l ++ ([a, a.flip] ++ r)) → StrandTrace s (l ++ ([] ++ r))
  | ⟨0, top, _⟩ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩ =>
    let x := top (middle l [a, a.flip] r ⟨0, by simp⟩)
    let y := top (middle l [a, a.flip] r ⟨1, by simp⟩)
    let kept j := top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega))
    if h : x = y then ⟨n + 1, kept, bottom⟩
    else ⟨n, fun j => absorb x y h (kept j), fun j => absorb x y h (bottom j)⟩

/-- One slice added on top. -/
def addSlice : ∀ x : Slice κ (NoCoupon κ), StrandTrace s x.src → StrandTrace s x.tgt
  | ⟨l, .crossing a b _, r⟩, p => p.addCrossing l r a b
  | ⟨l, .cup a, r⟩, p => p.addCup l r a
  | ⟨l, .cap a, r⟩, p => p.addCap l r a
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- A word of slices added on top. -/
def addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))), IsPath t w u →
    StrandTrace s t → StrandTrace s u
  | _, _, [], h, p => h ▸ p
  | _, _, x :: w, h, p => addWord w h.2 (addSlice x (h.1.symm ▸ p))

end StrandTrace

variable {s t : List (TangleEnd κ)}

/-- The numbered pieces of strand of a diagram. -/
def strandTrace (d : SlicedTangle κ (NoCoupon κ) s t) : StrandTrace s t :=
  (StrandTrace.initial s).addWord d.slices d.isPath

/-- The number of pieces at the top of a coupon-free sliced diagram: its arcs and circles. -/
def numComponents (d : SlicedTangle κ (NoCoupon κ) s t) : ℕ := d.strandTrace.numPieces

end SlicedTangle

open SlicedTangle in
/-- A diagram of an `n`-component bottom tangle: its `2n` end points lie on the bottom line, it
has no circle component, and its `i`-th component runs from the `2i`-th end point to the
`(2i - 1)`-st, counted from the left.

-/
structure BottomTangleDiagram (n : ℕ) where
  /-- The sliced diagram. -/
  diagram : SlicedTangle Unit (NoCoupon Unit)
    ((List.replicate n [((), false), ((), true)]).flatten) []
  bijective_component : Function.Bijective fun i : Fin n =>
    diagram.strandTrace.bottom ⟨2 * i.1 + 1, by
      have := i.2; simp; omega⟩
  component_pair : ∀ i : Fin n,
    diagram.strandTrace.bottom ⟨2 * i.1, by have := i.2; simp; omega⟩ =
      diagram.strandTrace.bottom ⟨2 * i.1 + 1, by have := i.2; simp; omega⟩

end Canon
