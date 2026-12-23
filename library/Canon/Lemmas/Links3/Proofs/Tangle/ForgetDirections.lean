/-
Forgetting the directions of elementary and simple tangles: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Lemmas.Links3.Proofs.Tangle.UnorientedRows
import Canon.Published3.Tangle.ForgetDirections

/-!
# Forgetting the directions of a tangle

The elementary and simple tangles with colours and directions correspond in the two forms
(`Published3.Links.elementaryEquiv`, `Published3.Links.simpleEquiv`), and so do those without
directions (`Published3.Links.UnorientedRows`).  Forgetting the directions respects this.

## Main results

* `Published3.Links.forgetDirections_elementaryEquiv`
* `Published3.Links.forgetDirections_simpleEquiv`
-/

namespace Published3.Links

universe u

variable {κ : Type u}

open Canon.SlicedTangle (NoCoupon)

local instance : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

/-- **Elementary tangles.**  The elementary tangle without directions under a directed one is the
official one. -/
theorem forgetDirections_elementaryEquiv (g : Canon.SlicedTangle.Generator κ (NoCoupon κ)) :
    (elementaryEquiv g).forgetDirections = UnorientedRows.generatorEquiv g.forgetDirections := by
  cases g with
  | crossing a b o => cases o <;> rfl
  | cup a => rfl
  | cap a => rfl
  | coupon box => exact box.elim

/-- **Simple tangles.**  The simple tangle without directions under a directed one is the official
one. -/
theorem forgetDirections_simpleEquiv (x : Canon.SlicedTangle.Slice κ (NoCoupon κ)) :
    (simpleEquiv x).forgetDirections = UnorientedRows.row x.forgetDirections := by
  show Diagram.Sliced.pad x.left.length x.right.length [(elementaryEquiv x.gen).forgetDirections] =
    _
  rw [forgetDirections_elementaryEquiv, Diagram.Sliced.pad, List.append_assoc]
  rfl

end Published3.Links
