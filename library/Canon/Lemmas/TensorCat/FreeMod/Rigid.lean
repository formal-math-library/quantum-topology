import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Duals and direct sums of free modules

Let `A` be a commutative algebra of a braided monoidal category `C`.  The free module functor
`C ⥤ TensorCat.FreeMod A` is monoidal with identity structure morphisms, so it carries an
exact pairing of `C` to an exact pairing of free modules: the free module on `V` has the free
module on a dual of `V` as a dual.  When `C` is preadditive with finite direct sums, so is the
category of free modules: the free module on a direct sum is the direct sum of the free
modules.

## Main definitions

* `TensorCat.FreeMod.exactPairing`: the exact pairing of free modules given by one of `C`.
* `TensorCat.FreeMod.rightRigidCategory`, `TensorCat.FreeMod.leftRigidCategory`: the category
  of free modules has the duals that `C` has.
* `TensorCat.FreeMod.hasFiniteBiproducts`: the category of free modules has finite direct
  sums when `C` has.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace FreeMod

variable {A : C} [MonObj A] [IsCommMonObj A]

/-- The exact pairing of the free modules on `V` and `V'` given by an exact pairing of `V` and
`V'`: the coevaluation and the evaluation are those of `C`. -/
@[instance_reducible]
def exactPairing (A : C) [MonObj A] [IsCommMonObj A] (V V' : C) [ExactPairing V V'] :
    ExactPairing (of V : FreeMod A) (of V') where
  coevaluation' := inc (η_ V V')
  evaluation' := inc (ε_ V V')
  coevaluation_evaluation' := by
    rw [whiskerLeft_inc, inc_whiskerRight, associator_eq, rightUnitor_eq, leftUnitor_eq]
    simp only [incIso_inv, incIso_hom, ← inc_comp]
    exact congrArg _ (ExactPairing.coevaluation_evaluation V V')
  evaluation_coevaluation' := by
    rw [whiskerLeft_inc, inc_whiskerRight, associator_eq, rightUnitor_eq, leftUnitor_eq]
    simp only [incIso_inv, incIso_hom, ← inc_comp]
    exact congrArg _ (ExactPairing.evaluation_coevaluation V V')

/-- The category of free modules has right duals when `C` has: the right dual of the free
module on `V` is the free module on the right dual of `V`. -/
instance rightRigidCategory [RightRigidCategory C] : RightRigidCategory (FreeMod A) where
  rightDual V :=
    { rightDual := of (V.objᘁ)
      exact := exactPairing A V.obj (V.objᘁ) }

/-- The category of free modules has left duals when `C` has: the left dual of the free module
on `V` is the free module on the left dual of `V`. -/
instance leftRigidCategory [LeftRigidCategory C] : LeftRigidCategory (FreeMod A) where
  leftDual V :=
    { leftDual := of (ᘁV.obj)
      exact := exactPairing A (ᘁV.obj) V.obj }

section Biproducts

variable [Preadditive C] [MonoidalPreadditive C]

/-- The category of free modules has finite direct sums when `C` has: the free module on a
direct sum is the direct sum of the free modules. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (FreeMod A) :=
  ⟨fun _ =>
    { has_biproduct := fun F =>
        HasBiproduct.mk
          { bicone := (free A).mapBicone (biproduct.bicone fun j => (F j).obj)
            isBilimit := isBilimitOfPreserves (free A) (biproduct.isBilimit _) } }⟩

end Biproducts

end FreeMod

end TensorCat
