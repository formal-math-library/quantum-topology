import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings in the category with reversed tensor product
-/

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Canon

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- An exact pairing gives one in the category with reversed tensor product. -/
@[implicit_reducible]
def mopExactPairing (X Y : D) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := MonoidalOpposite.hom_ext (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := MonoidalOpposite.hom_ext (ExactPairing.coevaluation_evaluation X Y)

/-- Reversing the tensor product exchanges left and right duals. -/
@[implicit_reducible]
def mopRigidCategory [RigidCategory D] : RigidCategory Dᴹᵒᵖ where
  rightDual X := { rightDual := mop (ᘁ(unmop X)), exact := mopExactPairing (ᘁ(unmop X)) (unmop X) }
  leftDual X := { leftDual := mop (unmop X)ᘁ, exact := mopExactPairing (unmop X) (unmop X)ᘁ }

end Canon
