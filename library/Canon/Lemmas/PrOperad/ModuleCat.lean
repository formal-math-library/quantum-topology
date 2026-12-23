/-
The category of modules over a ring is locally presentable.
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Module categories are locally presentable

For a ring `A`, not necessarily commutative, the category of `A`-modules is locally finitely
presentable: the module `A` is a strong generator, and morphisms out of it are the elements of
the target, so that it is finitely presentable.

* `PrTensor.isLocallyFinitelyPresentable_moduleCat`, `PrTensor.isLocallyPresentable_moduleCat`.

For a commutative ring `k`, the tensor product of `k`-modules is additive, `k`-linear and
cocontinuous in each variable
(`PrTensor.additive_linear_preservesColimits_curriedTensor_obj`,
`PrTensor.additive_linear_preservesColimits_curriedTensor_flip_obj`).  For an algebra `A`
over a field `k`, the functor that views an `A`-module as a vector space over `k` is additive,
`k`-linear and cocontinuous
(`PrTensor.additive_linear_preservesColimits_restrictScalars_algebraMap`).
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace PrTensor

variable (A : Type u) [Ring A]

/-- Morphisms from the module `A` to a module `M` are the elements of `M`: the functor of
morphisms out of `A` is isomorphic to the forgetful functor, by evaluation at `1`. -/
noncomputable def coyonedaModuleCatSelfIso :
    coyoneda.obj (op (ModuleCat.of A A)) ≅ forget (ModuleCat.{u} A) :=
  NatIso.ofComponents
    (fun M => Equiv.toIso
      { toFun := fun f => f.hom (1 : A)
        invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton A M x)
        left_inv := fun f => by
          apply ModuleCat.hom_ext
          ext
          simp
        right_inv := fun x => by simp })
    (fun f => by
      ext g
      rfl)

/-- The module `A` is a finitely presentable object of the category of `A`-modules. -/
theorem isFinitelyPresentable_moduleCat_self :
    IsFinitelyPresentable.{u} (ModuleCat.of A A) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaModuleCatSelfIso A).symm⟩

/-- The category of modules over a ring is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_moduleCat :
    IsLocallyFinitelyPresentable.{u} (ModuleCat.{u} A) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨.singleton (ModuleCat.of A A), inferInstance, ?_, ?_⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
    · ext x
      have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton A X x))
      simpa using congrArg (fun φ => φ.hom (1 : A)) this
    · rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton A Y y))
      exact ⟨f.hom (1 : A), by simpa using congrArg (fun φ => φ.hom (1 : A)) hf⟩
  · simp only [ObjectProperty.singleton_le_iff]
    exact isFinitelyPresentable_moduleCat_self A

/-- The category of modules over a ring is locally presentable. -/
theorem isLocallyPresentable_moduleCat : IsLocallyPresentable.{u} (ModuleCat.{u} A) :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable_moduleCat A⟩

/-- Over a commutative ring, the tensor product with a module on the left is additive, linear
and cocontinuous. -/
theorem additive_linear_preservesColimits_curriedTensor_obj (k : Type u) [CommRing k]
    (a : ModuleCat.{u} k) :
    ((curriedTensor (ModuleCat.{u} k)).obj a).Additive ∧
      ((curriedTensor (ModuleCat.{u} k)).obj a).Linear k ∧
        PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} k)).obj a) :=
  ⟨(inferInstance : (tensorLeft a).Additive), (inferInstance : (tensorLeft a).Linear k),
    (ihom.adjunction a).leftAdjoint_preservesColimits⟩

/-- Over a commutative ring, the tensor product with a module on the right is additive, linear
and cocontinuous. -/
theorem additive_linear_preservesColimits_curriedTensor_flip_obj (k : Type u) [CommRing k]
    (b : ModuleCat.{u} k) :
    ((curriedTensor (ModuleCat.{u} k)).flip.obj b).Additive ∧
      ((curriedTensor (ModuleCat.{u} k)).flip.obj b).Linear k ∧
        PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} k)).flip.obj b) := by
  have := (ihom.adjunction b).leftAdjoint_preservesColimits
  exact ⟨(inferInstance : (tensorRight b).Additive), (inferInstance : (tensorRight b).Linear k),
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight b)⟩

/-- For an algebra `A` over a field `k`, the functor that views an `A`-module as a vector
space over `k` is additive, `k`-linear and cocontinuous: it has a right adjoint. -/
theorem additive_linear_preservesColimits_restrictScalars_algebraMap (k : Type u) [Field k]
    (A : Type u) [Ring A] [Algebra k A] :
    (ModuleCat.restrictScalars.{u} (algebraMap k A)).Additive ∧
      (ModuleCat.restrictScalars.{u} (algebraMap k A)).Linear k ∧
        PreservesColimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} (algebraMap k A)) :=
  ⟨inferInstance, ⟨fun g r => by
      apply ModuleCat.hom_ext
      ext x
      rfl⟩,
    (ModuleCat.restrictCoextendScalarsAdj.{u} (algebraMap k A)).leftAdjoint_preservesColimits⟩

end PrTensor
