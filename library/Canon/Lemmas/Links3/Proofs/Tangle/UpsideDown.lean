/-
Sliced diagrams upside down: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDown
import Canon.Published3.Tangle.UpsideDown

/-!
# Sliced diagrams upside down

The correspondence `Published3.Links.slicedTangleEquiv` between the sliced diagrams
`Canon.SlicedTangle` and `Published3.SlicedTangle` respects the reflection in a horizontal line that
reverses every strand.  The operation on the former is defined for diagrams without coupons.
-/

open Diagram.Layered

namespace Published3.Links.SlicedOperations

universe u

variable {κ : Type u}

/-- The elementary tangles upside down correspond. -/
theorem elementaryEquiv_upsideDown
    (g : Canon.SlicedTangle.Generator κ (Canon.SlicedTangle.NoCoupon κ)) :
    elementaryEquiv g.upsideDown = (elementaryEquiv g).upsideDown := by
  cases g with
  | crossing a b o => rfl
  | cup a => rfl
  | cap a => exact congrArg Piece.cup (Prod.ext rfl (Bool.not_not a.2).symm)
  | coupon box => exact box.elim

/-- **The diagrams upside down correspond**: they are the same sequence of simple tangles. -/
theorem coe_slicedTangleEquiv_upsideDown {s t : List (TangleEnd κ)}
    (d : Canon.SlicedTangle κ (Canon.SlicedTangle.NoCoupon κ) s t) :
    (slicedTangleEquiv d.upsideDown).1 = (slicedTangleEquiv d).upsideDown.1 := by
  show (d.slices.reverse.map Canon.SlicedTangle.Slice.upsideDown).map simpleEquiv =
    ((d.slices.map simpleEquiv).map SimpleTangle.upsideDown).reverse
  rw [List.map_map, List.map_map, List.map_reverse]
  refine congrArg List.reverse (List.map_congr_left fun x _ => ?_)
  exact congrArg (fun g => (x.left, g, x.right)) (elementaryEquiv_upsideDown x.gen)

end Published3.Links.SlicedOperations
