import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Lemmas.Links3.Proofs.Tangle.RibbonGraphCat
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Published3.Tangle.RibbonGraphDuality

/-!
# The duality of the category of coloured ribbon graphs

The proofs pair a row of ends with its dual, on either side, by nested minima and maxima. The
comparison with the official category of coloured ribbon graphs takes these two pairings to the
official ones.

## Main results

* `Published3.Links.RibbonGraphCat.mapExactPairing_pairing`: the dual of a row on the right.
* `Published3.Links.RibbonGraphCat.mapExactPairing_swappedPairing`: the dual of a row on the left.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace Published3.Links.RibbonGraphCat

open Canon (mapExactPairing)
open Canon.SlicedTangle (DiagramCategory swappedPairing)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The dual of a row on the right, paired with it by nested minima and maxima. -/
theorem mapExactPairing_pairing (X : DiagramCategory κ Coupon) :
    @mapExactPairing _ _ _ _ _ _ comparison _ X (DiagramCategory.dualObj X)
      (DiagramCategory.pairing X) = Published3.RibbonGraphCat.exactPairing (comparison.obj X) := by
  rw [mapExactPairing]
  congr 1
  · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact RibbonGraphCat.homMk_eq_of_word (map_simpleEquiv_cupsWord _)
  · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    refine RibbonGraphCat.homMk_eq_of_word ((map_simpleEquiv_capsWord _).trans ?_)
    exact congrArg SlicedTangle.capsWord (dualEnds_dualEnds X.ends)

/-- The dual of a row on the left, paired with it by nested minima and maxima. -/
theorem mapExactPairing_swappedPairing (X : DiagramCategory κ Coupon) :
    @mapExactPairing _ _ _ _ _ _ comparison _ (DiagramCategory.dualObj X) X (swappedPairing X) =
      Published3.RibbonGraphCat.exactPairingDual (comparison.obj X) := by
  rw [mapExactPairing]
  congr 1
  · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact RibbonGraphCat.homMk_eq_of_word (map_simpleEquiv_cupsWord _)
  · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact RibbonGraphCat.homMk_eq_of_word (map_simpleEquiv_capsWord _)

end Published3.Links.RibbonGraphCat
