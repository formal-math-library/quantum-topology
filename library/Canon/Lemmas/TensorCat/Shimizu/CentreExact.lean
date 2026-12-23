/-
The Drinfeld centre of an abelian rigid category is abelian with exact forgetful functor.
-/
import Canon.CategoryTheory.Monoidal.Center.Abelian
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The centre of an abelian rigid category

For an abelian rigid monoidal category with additive tensor product the Drinfeld centre, with
the addition of morphisms of the category, is abelian, and the forgetful functor preserves
finite limits and finite colimits: kernels and cokernels are those of the category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TensorCat

namespace DrinfeldCenter

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The centre of an abelian rigid category, with the addition of the category, is abelian, and
the forgetful functor is exact. -/
theorem exists_abelian_and_exact_forget :
    (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = instPreadditive) ∧
      PreservesFiniteLimits (forget C) ∧ PreservesFiniteColimits (forget C) := by
  have hl : ∀ U : C, PreservesFiniteLimits (tensorLeft U) :=
    fun U => MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid U
  have hr : ∀ U : C, PreservesFiniteLimits (tensorRight U) :=
    fun U => MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid U
  have hl' : ∀ U : C, PreservesFiniteColimits (tensorLeft U) :=
    fun U => MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid U
  have hr' : ∀ U : C, PreservesFiniteColimits (tensorRight U) :=
    fun U => MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid U
  let abZ : Abelian (Center C) := CategoryTheory.Center.abelian
  have hp : abZ.toPreadditive = (instPreadditive : Preadditive (DrinfeldCenter C)) := by
    apply Preadditive.ext
    funext X Y
    apply AddCommGroup.ext
    rfl
  refine ⟨⟨abZ, hp⟩, ?_⟩
  let : Abelian (DrinfeldCenter C) := abZ
  have : (forget C).Additive := ⟨fun {X Y} {f g} => rfl⟩
  have hker : ∀ {X Y : DrinfeldCenter C} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (forget C) := fun {X Y} f =>
    preservesLimit_of_preserves_limit_cone (CategoryTheory.Center.kernelIsLimit f)
      ((KernelFork.isLimitMapConeEquiv _ (forget C)).symm (kernelIsKernel _))
  have hcok : ∀ {X Y : DrinfeldCenter C} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (forget C) := fun {X Y} f =>
    preservesColimit_of_preserves_colimit_cocone (CategoryTheory.Center.cokernelIsColimit f)
      ((CokernelCofork.isColimitMapCoconeEquiv _ (forget C)).symm (cokernelIsCokernel _))
  have hbb : @HasBinaryBiproducts (DrinfeldCenter C) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ instPreadditive) := by
    rw [← hp]
    exact @Abelian.hasBinaryBiproducts (Center C) _ abZ
  exact ⟨Functor.preservesFiniteLimits_of_preservesKernels (forget C),
    Functor.preservesFiniteColimits_of_preservesCokernels (forget C)⟩

end DrinfeldCenter

end TensorCat
