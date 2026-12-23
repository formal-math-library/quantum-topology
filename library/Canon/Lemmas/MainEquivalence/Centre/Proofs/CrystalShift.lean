import Canon.Lemmas.MainEquivalence.Centre.Proofs.CentreShift
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# The centre of a prestack acts on shifts of crystals

## Main results

* `SatakeTheory.MainEquivalence.crystalAction_app_shift`
-/

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- **The action of the centre of a prestack on its crystals commutes with the shifts.** -/
theorem crystalAction_app_shift {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    (γ : X.baseCenter) (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (n : ℤ) :
    (crystalAction X γ).app (F⟦n⟧) = ((crystalAction X γ).app F)⟦n⟧' :=
  (InfinityCat.MonoidAction.shift_map_toCatCenter _ X.lift_basePoint_centreAction
    (isStableCategory_qcoh X.deRham) γ n F).symm

end SatakeTheory.MainEquivalence
