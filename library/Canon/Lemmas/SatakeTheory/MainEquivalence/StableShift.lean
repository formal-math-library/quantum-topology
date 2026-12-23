import Canon.Lemmas.CategoryTheory.CommShiftOfOne
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Functors that preserve small colimits commute with shifts

The suspension squares of stable infinity-categories determine how a functor that preserves small
colimits commutes with the shifts of their homotopy categories.

## Main definitions

* `SatakeTheory.StableHomotopy.commShift`
-/

universe w u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}

/-- The compatibility of a functor that preserves small colimits with the shifts, by suspension
squares. -/
@[instance_reducible]
def commShift [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F) :
    (map hC hD F).CommShift ℤ :=
  have := hC.quasicategory
  have := hD.quasicategory
  letI := suspensionHasShift hC
  letI := suspensionHasShift hD
  Functor.CommShift.ofOne (exists_shiftOneIso (F := F)
    ((preservesSmallColimits_iff F).1 hF _ fun _ => inferInstance)
    (fun _ hx => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero hx)
    (suspensionShiftIso hC) (suspensionShiftIso hD) hC.exists_zero
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)).choose

end SatakeTheory.StableHomotopy

end
