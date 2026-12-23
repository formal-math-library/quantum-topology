/-
The Kreĭn spaces with trivial symmetry: Hilbert spaces as a unitary fusion category.
-/
import Canon.Lemmas.FurtherNotions.AdjointSqrt
import Canon.Lemmas.TensorCat.KreinSpace
import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Kreĭn spaces with trivial symmetry

The finite-dimensional Kreĭn spaces whose symmetry is the identity are the Hilbert spaces.  They
are closed under tensor products, and on them the adjoint for the forms is positive, so they form
a unitary fusion category; it acts on all Kreĭn spaces by the tensor product.

## Main definitions

* `TensorCat.KreinSpace.indefiniteDagger`: the adjoint for the indefinite forms as a dagger.
* `TensorCat.KreinSpace.definite`: the class of the spaces with the identity as symmetry.
* `TensorCat.KreinSpace.definiteDagger`: the dagger of these spaces.

## Main results

* `TensorCat.KreinSpace.isUnitaryFusion_definite`: they form a unitary fusion category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace KreinSpace

/-- The adjoint for the indefinite forms as a dagger on Kreĭn spaces. -/
@[instance_reducible]
def indefiniteDagger : DaggerCategory KreinSpace where
  dagger := kreinAdjoint
  dagger_comp := kreinAdjoint_comp
  dagger_dagger := kreinAdjoint_kreinAdjoint

/-- The Kreĭn spaces with the identity as symmetry. -/
def definite : ObjectProperty KreinSpace :=
  fun X => X.symmetry = LinearMap.id

instance : definite.IsMonoidal where
  prop_unit := rfl
  prop_tensor X Y hX hY := by
    change TensorProduct.map X.symmetry Y.symmetry = LinearMap.id
    rw [show X.symmetry = LinearMap.id from hX, show Y.symmetry = LinearMap.id from hY,
      TensorProduct.map_id]

instance : (definite.ι ⋙ forget).EssSurj where
  mem_essImage V := by
    let e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗ[ℂ] V :=
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).trans
        (Module.finBasis ℂ V).equivFun.symm
    exact ⟨⟨⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V)), LinearMap.id, LinearMap.id_comp _,
      LinearMap.adjoint_id⟩, rfl⟩, ⟨e.toFGModuleCatIso⟩⟩

instance : (definite.ι ⋙ forget).IsEquivalence where

/-- Hilbert spaces form a fusion category, being equivalent to the finite-dimensional vector
spaces. -/
instance : IsFusion ℂ definite.FullSubcategory :=
  (show IsTensorEquivalent ℂ definite.FullSubcategory (FGModuleCat.{0} ℂ) from
    ⟨definite.ι ⋙ forget, inferInstance,
      IsTensorFunctor.of_isEquivalence (definite.ι ⋙ forget), inferInstance⟩).isFusion_iff.2
    fgModuleCat_isFusion

/-- The dagger of the spaces with trivial symmetry: there it is the adjoint of linear maps. -/
@[instance_reducible]
def definiteDagger : DaggerCategory definite.FullSubcategory where
  dagger {X Y} :=
    { toFun := fun f => ObjectProperty.homMk (kreinAdjoint f.hom)
      map_add' := fun f g => by
        ext1
        exact map_add (kreinAdjoint (X := X.obj) (Y := Y.obj)) f.hom g.hom
      map_smul' := fun a f => by
        ext1
        exact map_smulₛₗ (kreinAdjoint (X := X.obj) (Y := Y.obj)) a f.hom }
  dagger_comp f g := ObjectProperty.hom_ext _ (kreinAdjoint_comp f.hom g.hom)
  dagger_dagger f := ObjectProperty.hom_ext _ (kreinAdjoint_kreinAdjoint f.hom)

attribute [local instance] definiteDagger

/-- On spaces with trivial symmetry the adjoint is positive: Hilbert spaces form a unitary
fusion category. -/
theorem isUnitaryFusion_definite : IsUnitaryFusion definite.FullSubcategory where
  eq_zero_of_dagger_comp_self {X Y} f hf := by
    have key : ∀ g : X.obj →ₗ[ℂ] Y.obj, g ∘ₗ LinearMap.adjoint g = 0 → g = 0 := by
      intro g hg
      have h0 : LinearMap.adjoint g = 0 := by
        refine LinearMap.ext fun y => ?_
        change LinearMap.adjoint g y = 0
        rw [← inner_self_eq_zero (𝕜 := ℂ), LinearMap.adjoint_inner_left, show g (LinearMap.adjoint g y) = 0 from
          LinearMap.congr_fun hg y, inner_zero_right]
      simpa using congrArg LinearMap.adjoint h0
    have h1 : kreinAdjoint f.hom ≫ f.hom = 0 := congrArg InducedCategory.Hom.hom hf
    rw [kreinAdjoint_apply, show X.obj.symmetry = LinearMap.id from X.property,
      show Y.obj.symmetry = LinearMap.id from Y.property] at h1
    exact ObjectProperty.hom_ext _ (key f.hom h1)
  exists_comp_dagger_eq {X Y} f := by
    obtain ⟨g, hg, hgg⟩ := FurtherNotions.exists_adjoint_eq_self_and_adjoint_comp_self_eq
      (f.hom : X.obj →ₗ[ℂ] Y.obj)
    refine ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ ?_⟩
    change f.hom ≫ kreinAdjoint f.hom = (g : X.obj ⟶ X.obj) ≫ kreinAdjoint (g : X.obj ⟶ X.obj)
    rw [kreinAdjoint_apply, kreinAdjoint_apply, show X.obj.symmetry = LinearMap.id from X.property,
      show Y.obj.symmetry = LinearMap.id from Y.property]
    exact hgg.trans (congrArg (· ∘ₗ g) hg.symm)
  dagger_tensorHom f g := ObjectProperty.hom_ext _ (kreinAdjoint_tensorHom f.hom g.hom)
  dagger_associator X Y Z :=
    ObjectProperty.hom_ext _ (kreinAdjoint_associator_hom X.obj Y.obj Z.obj)
  dagger_leftUnitor X := ObjectProperty.hom_ext _ (kreinAdjoint_leftUnitor_hom X.obj)
  dagger_rightUnitor X := ObjectProperty.hom_ext _ (kreinAdjoint_rightUnitor_hom X.obj)

end KreinSpace

end TensorCat
