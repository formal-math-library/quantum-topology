/-
The dagger of an exact pairing.
-/
import Canon.Lemmas.TensorCat.Unitary

/-!
# The dagger of an exact pairing
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Matrix

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

section Unitary

variable [IsUnitaryFusion C]

/-- The dagger of an exact pairing of `X` with `Y`: the exact pairing of `Y` with `X` whose
coevaluation is the dagger of the evaluation and whose evaluation is the dagger of the
coevaluation. -/
@[reducible] def daggerExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing Y X where
  coevaluation' := dagger (ε_ X Y)
  evaluation' := dagger (η_ X Y)
  coevaluation_evaluation' := by
    have h := congrArg dagger (ExactPairing.evaluation_coevaluation X Y)
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor, IsUnitaryFusion.dagger_rightUnitor_inv,
      Category.assoc] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg dagger (ExactPairing.coevaluation_evaluation X Y)
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
      IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_leftUnitor_inv,
      Category.assoc] at h
    exact h

end Unitary

end TensorCat
