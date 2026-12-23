/-
Sliced diagrams of coloured tangles with coupons: the two forms are the same.
-/
import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Published3.Tangle.SlicedTangle
import Mathlib.Logic.Equiv.Basic

/-!
# Sliced diagrams of coloured tangles

The sliced diagrams `Canon.SlicedTangle` and `Published3.SlicedTangle` correspond to each other
slice by slice.  Coupons are given there by a family over their two rows of ends and here by names;
a maximum is named there by its left end and here by its right one.

## Main definitions

* `Published3.Links.elementaryEquiv`, `Published3.Links.simpleEquiv`: the elementary tangles and the
  simple tangles correspond.
* `Published3.Links.slicedTangleEquiv`: the diagrams correspond.
-/

open Diagram.Layered

namespace Published3.Links

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A coupon with its rows of ends below and above. -/
abbrev CouponName (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) : Type (max u v) :=
  Σ s t, Coupon s t

/-- The elementary tangles correspond. -/
def elementaryEquiv :
    Canon.SlicedTangle.Generator κ Coupon ≃ ElementaryTangle κ (CouponName Coupon) where
  toFun
    | .crossing a b o => .cross a b o
    | .cup a => .cup a
    | .cap a => .cap a.flip
    | .coupon box => .node ⟨_, _, box⟩
  invFun
    | .inl ⟨_, _, box⟩ => .coupon box
    | .inr (.inl a) => .cap a.flip
    | .inr (.inr (.inl a)) => .cup a
    | .inr (.inr (.inr (a, b, o))) => .crossing a b o
  left_inv g := by
    cases g <;> simp [Piece.cross, Piece.cup, Piece.cap, Piece.node, TangleEnd.flip,
      Canon.TangleEnd.flip]
  right_inv g := by
    obtain ⟨_, _, box⟩ | a | a | ⟨a, b, o⟩ := g <;>
      simp [Piece.cross, Piece.cup, Piece.cap, Piece.node, TangleEnd.flip, Canon.TangleEnd.flip]

/-- The simple tangles correspond. -/
def simpleEquiv : Canon.SlicedTangle.Slice κ Coupon ≃ SimpleTangle κ (CouponName Coupon) where
  toFun x := (x.left, elementaryEquiv x.gen, x.right)
  invFun l := ⟨l.1, elementaryEquiv.symm l.2.1, l.2.2⟩
  left_inv x := by simp
  right_inv l := by simp

/-- The ends below an elementary tangle. -/
theorem bottom_elementaryEquiv (g : Canon.SlicedTangle.Generator κ Coupon) :
    (elementaryEquiv g).bottom (fun k => k.1) = g.src := by
  cases g <;> simp [elementaryEquiv, ElementaryTangle.bottom, Piece.dom, Piece.cross, Piece.cup,
    Piece.cap, Piece.node, Canon.SlicedTangle.Generator.src, TangleEnd.flip, Canon.TangleEnd.flip]

/-- The ends above an elementary tangle. -/
theorem top_elementaryEquiv (g : Canon.SlicedTangle.Generator κ Coupon) :
    (elementaryEquiv g).top (fun k => k.2.1) = g.tgt := by
  cases g <;> simp [elementaryEquiv, ElementaryTangle.top, Piece.cod, Piece.cross, Piece.cup,
    Piece.cap, Piece.node, Canon.SlicedTangle.Generator.tgt, TangleEnd.flip, Canon.TangleEnd.flip]

/-- The ends below a simple tangle. -/
theorem bottom_simpleEquiv (x : Canon.SlicedTangle.Slice κ Coupon) :
    (simpleEquiv x).bottom (fun k => k.1) = x.src := by
  simp [SimpleTangle.bottom, simpleEquiv, bottom_elementaryEquiv, Canon.SlicedTangle.Slice.src]

/-- The ends above a simple tangle. -/
theorem top_simpleEquiv (x : Canon.SlicedTangle.Slice κ Coupon) :
    (simpleEquiv x).top (fun k => k.2.1) = x.tgt := by
  simp [SimpleTangle.top, simpleEquiv, top_elementaryEquiv, Canon.SlicedTangle.Slice.tgt]

/-- The words of simple tangles that lead from one row of ends to another correspond. -/
theorem isPath_map_simpleEquiv_iff {s t : List (TangleEnd κ)}
    {w : List (Canon.SlicedTangle.Slice κ Coupon)} :
    IsPath TangleEnd.flip (fun k : CouponName Coupon => k.1) (fun k => k.2.1) s
      (w.map simpleEquiv) t ↔ Canon.SlicedTangle.IsPath s w t := by
  induction w generalizing s with
  | nil => exact Iff.rfl
  | cons x w ih =>
    rw [List.map_cons, IsPath, Canon.SlicedTangle.IsPath, ← bottom_simpleEquiv, ← top_simpleEquiv,
      ← ih, eq_comm]
    rfl

/-- **The sliced diagrams correspond.** -/
def slicedTangleEquiv {s t : List (TangleEnd κ)} : Canon.SlicedTangle κ Coupon s t ≃
    SlicedTangle (fun k : CouponName Coupon => k.1) (fun k => k.2.1) s t where
  toFun T := ⟨T.slices.map simpleEquiv, isPath_map_simpleEquiv_iff.2 T.isPath⟩
  invFun T := ⟨T.1.map simpleEquiv.symm, isPath_map_simpleEquiv_iff.1 (by simpa using T.2)⟩
  left_inv T := by simp
  right_inv T := Subtype.ext (by simp)

end Published3.Links
