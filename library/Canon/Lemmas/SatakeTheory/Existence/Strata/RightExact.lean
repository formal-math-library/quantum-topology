import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Right exact maps on homotopy categories

A right exact map of stable infinity-categories is triangulated on homotopy categories.

## Main results

* `SatakeTheory.StableHomotopy.exists_isTriangulated_of_isRightExact`
-/

universe u

open CategoryTheory SSet InfinityCat

namespace SatakeTheory.StableHomotopy

variable {C D : SSet.{u}} (hC : IsStableCategory C) (hD : IsStableCategory D)

/-- **A right exact map is triangulated** on homotopy categories. -/
theorem exists_isTriangulated_of_isRightExact {F : C ⟶ D} (hF : SSet.IsRightExact F) :
    ∃ _ : (map hC hD F).CommShift ℤ, (map hC hD F).IsTriangulated := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := hasZeroObject_hoFunctor hD.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  have := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  exact exists_isTriangulated_of_preservesPushouts
    (fun h x hh => (isRightExact_iff_isColimitCocone F).1 hF _ h x hh)
    (fun x hx => isZeroVertex_app_of_isRightExact hC hD hF hx)
    (suspensionShiftIso hC) (suspensionShiftIso hD) hC.exists_zero
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
    (fun _ => Iff.rfl) fun _ => Iff.rfl

end SatakeTheory.StableHomotopy
