import Mathlib.Logic.Relation
import Mathlib.Tactic.TypeStar

/-!
# Sliced diagrams of framed oriented tangles

A tangle diagram in general position with respect to the height is cut by horizontal lines into
slices, each of which holds one event: a crossing, a minimum, a maximum or a coupon, with vertical
strands to its left and right. The diagram is then the word of its slices, read from the bottom
to the top. The framing is the one parallel to the plane of the diagram.

Strands may carry colours, and coupons may be taken from any family. Crossings, minima and maxima
come with every orientation of the strands.
-/

namespace Canon

universe u v

/-- An end of a tangle diagram on a horizontal line: its colour and its direction.

-/
abbrev TangleEnd (κ : Type u) : Type u := κ × Bool

/-- The same colour with the opposite direction. -/
def TangleEnd.flip {κ : Type u} (a : TangleEnd κ) : TangleEnd κ := (a.1, !a.2)

@[simp]
theorem TangleEnd.flip_flip {κ : Type u} (a : TangleEnd κ) :
    TangleEnd.flip (TangleEnd.flip a) = a := by
  simp [TangleEnd.flip]

namespace SlicedTangle

/-- The empty family of coupons, for tangle diagrams that have none.

-/
abbrev NoCoupon (κ : Type u) : List (TangleEnd κ) → List (TangleEnd κ) → Type := fun _ _ => Empty

variable (κ : Type u) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)

/-- An elementary tangle: a crossing, a minimum, a maximum, or a coupon from the given family.


-/
inductive Generator where
  /-- The strands `a` and `b` change places; the first is on top when the flag is `true`. -/
  | crossing (a b : TangleEnd κ) (o : Bool)
  /-- A minimum, whose left end is `a`. -/
  | cup (a : TangleEnd κ)
  /-- A maximum, whose left end is `a`. -/
  | cap (a : TangleEnd κ)
  /-- A coupon with the given ends on its bottom and on its top side. -/
  | coupon {s t : List (TangleEnd κ)} (box : Coupon s t)

variable {κ Coupon}

/-- The ends of an elementary tangle on its bottom line. -/
def Generator.src : Generator κ Coupon → List (TangleEnd κ)
  | .crossing a b _ => [a, b]
  | .cup _ => []
  | .cap a => [a, TangleEnd.flip a]
  | @Generator.coupon _ _ s _ _ => s

/-- The ends of an elementary tangle on its top line. -/
def Generator.tgt : Generator κ Coupon → List (TangleEnd κ)
  | .crossing a b _ => [b, a]
  | .cup a => [a, TangleEnd.flip a]
  | .cap _ => []
  | @Generator.coupon _ _ _ t _ => t

variable (κ Coupon) in
/-- A simple tangle: one elementary tangle with vertical strands on both sides of it.


-/
@[ext]
structure Slice where
  /-- The strands to the left. -/
  left : List (TangleEnd κ)
  /-- The elementary tangle. -/
  gen : Generator κ Coupon
  /-- The strands to the right. -/
  right : List (TangleEnd κ)

namespace Slice

variable (x : Slice κ Coupon)

/-- The ends of a slice on its bottom line. -/
def src : List (TangleEnd κ) := x.left ++ (x.gen.src ++ x.right)

/-- The ends of a slice on its top line. -/
def tgt : List (TangleEnd κ) := x.left ++ (x.gen.tgt ++ x.right)

/-- The slice with further vertical strands on both sides. -/
def whisker (l r : List (TangleEnd κ)) : Slice κ Coupon :=
  { x with left := l ++ x.left, right := x.right ++ r }

theorem src_whisker (l r : List (TangleEnd κ)) : (x.whisker l r).src = l ++ (x.src ++ r) := by
  simp [whisker, src]

theorem tgt_whisker (l r : List (TangleEnd κ)) : (x.whisker l r).tgt = l ++ (x.tgt ++ r) := by
  simp [whisker, tgt]

@[simp]
theorem whisker_nil : x.whisker [] [] = x := by
  simp [whisker]

theorem whisker_whisker (l r l' r' : List (TangleEnd κ)) :
    (x.whisker l r).whisker l' r' = x.whisker (l' ++ l) (r ++ r') := by
  simp [whisker]

end Slice

/-- The slices lead from the ends `s` to the ends `t`: each starts on the line where the one
before it stopped. -/
def IsPath : List (TangleEnd κ) → List (Slice κ Coupon) → List (TangleEnd κ) → Prop
  | s, [], t => s = t
  | s, x :: w, t => x.src = s ∧ IsPath x.tgt w t

theorem IsPath.append {s t u : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)}
    (h : IsPath s w t) (h' : IsPath t w' u) : IsPath s (w ++ w') u := by
  induction w generalizing s with
  | nil => exact h ▸ h'
  | cons x w ih => exact ⟨h.1, ih h.2⟩

theorem IsPath.whisker {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)} (h : IsPath s w t)
    (l r : List (TangleEnd κ)) :
    IsPath (l ++ (s ++ r)) (w.map (Slice.whisker · l r)) (l ++ (t ++ r)) := by
  induction w generalizing s with
  | nil => exact congrArg (fun u => l ++ (u ++ r)) h
  | cons x w ih =>
    exact ⟨by rw [x.src_whisker, h.1], by simpa [x.tgt_whisker] using ih h.2⟩

theorem isPath_append_iff {s u : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)} :
    IsPath s (w ++ w') u ↔ ∃ t, IsPath s w t ∧ IsPath t w' u := by
  induction w generalizing s with
  | nil => exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨t, ht, h⟩ => (show s = t from ht) ▸ h⟩
  | cons x w ih =>
    exact ⟨fun h => let ⟨t, ht, ht'⟩ := ih.1 h.2; ⟨t, ⟨h.1, ht⟩, ht'⟩,
      fun ⟨t, ht, ht'⟩ => ⟨ht.1, ih.2 ⟨t, ht.2, ht'⟩⟩⟩

theorem IsPath.tgt_unique {s t t' : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (h : IsPath s w t) (h' : IsPath s w t') : t = t' := by
  induction w generalizing s with
  | nil => exact h.symm.trans h'
  | cons x w ih => exact ih h.2 h'.2

end SlicedTangle

open SlicedTangle in
/-- A sliced diagram of a framed oriented tangle from the ends `s` on the bottom line to the ends
`t` on the top line: a composable word of slices, the lowest first.


-/
@[ext]
structure SlicedTangle (κ : Type u) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)
    (s t : List (TangleEnd κ)) where
  /-- The slices, from the bottom to the top. -/
  slices : List (Slice κ Coupon)
  isPath : IsPath s slices t

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u s' t' : List (TangleEnd κ)}

/-- The diagram of vertical strands. -/
def id (s : List (TangleEnd κ)) : SlicedTangle κ Coupon s s := ⟨[], rfl⟩

/-- The product of two diagrams: the second is put on top of the first.

-/
def comp (d : SlicedTangle κ Coupon s t) (e : SlicedTangle κ Coupon t u) :
    SlicedTangle κ Coupon s u :=
  ⟨d.slices ++ e.slices, d.isPath.append e.isPath⟩

/-- The same word between ends given by equal lists. -/
def copy (d : SlicedTangle κ Coupon s t) (hs : s = s') (ht : t = t') :
    SlicedTangle κ Coupon s' t' :=
  ⟨d.slices, hs ▸ ht ▸ d.isPath⟩

@[simp]
theorem slices_id : (id s : SlicedTangle κ Coupon s s).slices = [] := rfl

@[simp]
theorem slices_comp (d : SlicedTangle κ Coupon s t) (e : SlicedTangle κ Coupon t u) :
    (d.comp e).slices = d.slices ++ e.slices := rfl

@[simp]
theorem slices_copy (d : SlicedTangle κ Coupon s t) (hs : s = s') (ht : t = t') :
    (d.copy hs ht).slices = d.slices := rfl

/-- Vertical strands put to the left of a diagram. -/
def whiskerLeft (l : List (TangleEnd κ)) (d : SlicedTangle κ Coupon s t) :
    SlicedTangle κ Coupon (l ++ s) (l ++ t) :=
  ⟨d.slices.map (Slice.whisker · l []), by simpa using d.isPath.whisker l []⟩

/-- Vertical strands put to the right of a diagram. -/
def whiskerRight (d : SlicedTangle κ Coupon s t) (r : List (TangleEnd κ)) :
    SlicedTangle κ Coupon (s ++ r) (t ++ r) :=
  ⟨d.slices.map (Slice.whisker · [] r), by simpa using d.isPath.whisker [] r⟩

/-- The tensor product of two diagrams: they are placed side by side, the events of the left one
below those of the right one. -/
def tensor (d : SlicedTangle κ Coupon s t) (e : SlicedTangle κ Coupon s' t') :
    SlicedTangle κ Coupon (s ++ s') (t ++ t') :=
  (d.whiskerRight s').comp (e.whiskerLeft t)

@[simp]
theorem slices_whiskerLeft (l : List (TangleEnd κ)) (d : SlicedTangle κ Coupon s t) :
    (d.whiskerLeft l).slices = d.slices.map (Slice.whisker · l []) := rfl

@[simp]
theorem slices_whiskerRight (d : SlicedTangle κ Coupon s t) (r : List (TangleEnd κ)) :
    (d.whiskerRight r).slices = d.slices.map (Slice.whisker · [] r) := rfl

/-- The diagram that consists of one elementary tangle. -/
def ofGenerator (g : Generator κ Coupon) : SlicedTangle κ Coupon g.src g.tgt :=
  ⟨[{ left := [], gen := g, right := [] }], by simp [Slice.src], by simp [Slice.tgt, IsPath]⟩

end SlicedTangle

end Canon
