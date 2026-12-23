import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Sliced diagrams with new ends

A map of ends that commutes with turning round, with a compatible map of coupons, turns a sliced
diagram into one of the same shape with the new ends. New colours with a change of direction at
chosen colours give such a map.

## Main definitions

* `Canon.SlicedTangle.redirectEnd`: an end with a new colour, turned round at chosen colours.
* `Canon.SlicedTangle.Slice.mapEnds`
-/

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'}

/-- An end with a new colour, turned round when its colour is one of those to be reversed. -/
def redirectEnd (g : κ → κ') (s : κ → Bool) (a : TangleEnd κ) : TangleEnd κ' :=
  (g a.1, s a.1 ^^ a.2)

theorem redirectEnd_flip (g : κ → κ') (s : κ → Bool) (a : TangleEnd κ) :
    redirectEnd g s a.flip = (redirectEnd g s a).flip := by
  obtain ⟨c, b⟩ := a
  cases b <;> cases h : s c <;> simp [redirectEnd, TangleEnd.flip, h]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}
  (T : TangleEnd κ → TangleEnd κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → Coupon' (s.map T) (t.map T))

/-- An elementary tangle with new ends and coupons. -/
def Generator.mapEnds : Generator κ Coupon → Generator κ' Coupon'
  | .crossing a b o => .crossing (T a) (T b) o
  | .cup a => .cup (T a)
  | .cap a => .cap (T a)
  | .coupon box => .coupon (g box)

/-- A slice with new ends and coupons. -/
def Slice.mapEnds (x : Slice κ Coupon) : Slice κ' Coupon' :=
  ⟨x.left.map T, x.gen.mapEnds T g, x.right.map T⟩

variable (hT : ∀ a, T a.flip = (T a).flip)
include hT

theorem Slice.src_mapEnds (x : Slice κ Coupon) : (x.mapEnds T g).src = x.src.map T := by
  obtain ⟨l, c, r⟩ := x
  cases c <;> simp [Slice.mapEnds, Slice.src, Generator.mapEnds, Generator.src, hT]

theorem Slice.tgt_mapEnds (x : Slice κ Coupon) : (x.mapEnds T g).tgt = x.tgt.map T := by
  obtain ⟨l, c, r⟩ := x
  cases c <;> simp [Slice.mapEnds, Slice.tgt, Generator.mapEnds, Generator.tgt, hT]

theorem IsPath.mapEnds : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w t → IsPath (s.map T) (w.map (Slice.mapEnds T g)) (t.map T)
  | _, _, [], h => congrArg (List.map T) h
  | _, _, x :: _, h => ⟨by rw [Slice.src_mapEnds T g hT, h.1],
      by rw [Slice.tgt_mapEnds T g hT]; exact IsPath.mapEnds h.2⟩

/-- A closed diagram with new ends and coupons. -/
def mapEnds (d : SlicedTangle κ Coupon [] []) : SlicedTangle κ' Coupon' [] [] :=
  ⟨d.slices.map (Slice.mapEnds T g), d.isPath.mapEnds T g hT⟩

end Canon.SlicedTangle
