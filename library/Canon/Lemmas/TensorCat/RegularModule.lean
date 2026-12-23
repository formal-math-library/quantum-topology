/-
The regular module category is exact.
-/
import Canon.Lemmas.TensorCat.ModuleCategory

/-!
# The regular module category is exact

## Main results

* `TensorCat.isExactModuleCategory_self`: the regular module category of a multitensor
  category is an exact module category, since a rigid monoidal category acting on itself is
  exact in the first variable and sends projective objects to projective objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category tensoring on the right with an object preserves finite
colimits: it is a left adjoint. -/
theorem preservesFiniteColimits_tensorRight (X : C) :
    PreservesFiniteColimits (tensorRight X) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

/-- In a rigid monoidal category tensoring on the right with an object preserves finite
limits: it is a right adjoint. -/
theorem preservesFiniteLimits_tensorRight (X : C) :
    PreservesFiniteLimits (tensorRight X) := by
  have : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  exact PreservesFiniteLimits.mk fun J _ _ => inferInstance

/-- In a rigid monoidal category the tensor product of a projective object with any object is
projective: tensoring on the right is left adjoint to a functor that preserves
epimorphisms. -/
theorem projective_tensorObj_of_projective (P m : C) (hP : Projective P) :
    Projective (P ⊗ m) := by
  have : (tensorRight (mᘁ)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction (mᘁ) ((mᘁ)ᘁ))
  exact (tensorRightAdjunction m (mᘁ)).map_projective P hP

end Rigid

section RegularExact

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The regular module category of a multitensor category, the category acting on itself by
the tensor product, is an exact module category: the tensor product is exact in each variable,
and the product of a projective object with any object is projective, by rigidity. -/
theorem isExactModuleCategory_self [IsMultitensor k C] : IsExactModuleCategory k C C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsLocallyFinite := inferInstance
      toActionLinear := actionLinear_self k C
      preservesFiniteLimits_actionRight := fun m => preservesFiniteLimits_tensorRight m
      preservesFiniteColimits_actionRight := fun m => preservesFiniteColimits_tensorRight m
      projective_actionObj := fun P m hP => projective_tensorObj_of_projective P m hP }

end RegularExact

end TensorCat
