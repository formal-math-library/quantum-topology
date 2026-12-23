import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exactness of tensor products

Tensoring with an object is exact when the category is semisimple, as short exact sequences
split, and when the category is rigid, as tensoring then has adjoints on both sides.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C]

section Semisimple

variable [IsSemisimpleCategory C]

/-- An additive functor out of a semisimple abelian category is exact. -/
theorem preservesFiniteLimits_and_colimits_of_semisimple {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] : PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  refine ((Functor.exact_tfae F).out 0 3).mp fun S hS => ?_
  have := injective_of_isSemisimpleCategory S.X₁
  exact (hS.splittingOfInjective.map F).shortExact

variable [MonoidalCategory C] [MonoidalPreadditive C] (X : C)

instance : PreservesFiniteLimits (tensorLeft X) :=
  (preservesFiniteLimits_and_colimits_of_semisimple _).1

instance : PreservesFiniteColimits (tensorLeft X) :=
  (preservesFiniteLimits_and_colimits_of_semisimple _).2

instance : PreservesFiniteLimits (tensorRight X) :=
  (preservesFiniteLimits_and_colimits_of_semisimple _).1

instance : PreservesFiniteColimits (tensorRight X) :=
  (preservesFiniteLimits_and_colimits_of_semisimple _).2

end Semisimple

section Rigid

variable [MonoidalCategory C] [RigidCategory C] (X : C)

omit [Abelian C]

instance preservesFiniteLimits_tensorLeft_of_rigid : PreservesFiniteLimits (tensorLeft X) :=
  have := (tensorLeftAdjunction X (Xᘁ)).rightAdjoint_preservesLimits
  inferInstance

instance preservesFiniteColimits_tensorLeft_of_rigid : PreservesFiniteColimits (tensorLeft X) :=
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  inferInstance

instance preservesFiniteLimits_tensorRight_of_rigid : PreservesFiniteLimits (tensorRight X) :=
  have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  inferInstance

instance preservesFiniteColimits_tensorRight_of_rigid :
    PreservesFiniteColimits (tensorRight X) :=
  have := (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  inferInstance

end Rigid

end Canon
