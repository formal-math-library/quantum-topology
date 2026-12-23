/-
The dimension of a fusion category through duals of isomorphisms and through a twist.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.Lemmas.SharedLemmasB.FusionDimensions
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SquaredNormLoop
import Canon.TensorCat.FusionGlobalDim

/-!
# Three more forms of the dimension of a fusion category

The global dimension of a fusion category adds up the squared norms of its simple objects. Here it
is compared with three other sums:

* `TensorCat.fusionGlobalDim`, whose squared norms are products of two quantum traces, of an
  isomorphism with the double dual and of its inverse dual;
* `TensorCat.premodularDim`, the squares of the dimensions for an automorphism `θ` of the identity
  functor that is a ribbon structure;
* `CategoryTheory.RibbonCategory.globalDim`, the same squares over the complex numbers for the twist
  of the class `CategoryTheory.RibbonCategory`.

## Main results

* `SharedLemmasB.RibbonFusionDimensions.fusionGlobalDim_eq_globalDim`: over any field.
* `SharedLemmasB.RibbonFusionDimensions.categoryDim_eq_fusionGlobalDim`: for spherical fusion
  categories over an algebraically closed field.
* `SharedLemmasB.RibbonFusionDimensions.premodularDim_eq_categoricalDim`: for a ribbon structure.
* `SharedLemmasB.RibbonFusionDimensions.globalDim_ribbonCategory`: over the complex numbers.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB.RibbonFusionDimensions

section Field

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- **Two readings of the squared norm**: the sum of the products of two quantum traces is the
global dimension, over any field. -/
theorem fusionGlobalDim_eq_globalDim : fusionGlobalDim k C = globalDim k C := by
  rw [globalDim_eq_finsum]
  exact finsum_congr fun c => dite_range_eq_singleton_congr fun a =>
    (squaredNormOf_eq_loop_mul_loop k a).symm

/-- **Spherical fusion categories**: over an algebraically closed field, the dimension that a
spherical fusion category has as a semisimple spherical category is the sum of the products of two
quantum traces. -/
theorem categoryDim_eq_fusionGlobalDim [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    [PivotalCategoryB C] [IsSpherical C] :
    haveI := IsAdditiveSpherical.of_isFusion k (C := C)
    IsAdditiveSpherical.categoryDim k C = fusionGlobalDim k C := by
  rw [fusionGlobalDim_eq_globalDim, FusionDimensions.categoryDim_eq_categoricalDim,
    FusionDimensions.categoricalDim_eq_globalDim]

/-- **Ribbon fusion categories**: for an algebraically closed field, the squared dimensions of a
ribbon structure add up to the categorical dimension, which does not use the structure. -/
theorem premodularDim_eq_categoricalDim [IsAlgClosed k] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) : premodularDim k θ = categoricalDim k C := by
  rw [FusionDimensions.categoricalDim_eq_globalDim, h.globalDim_eq_premodularDim k]

end Field

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The dimension of an object for the class of ribbon categories is its dimension for the twist,
read as an automorphism of the identity functor. -/
theorem qdim_eq_ribbonScalarDim (X : C) :
    RibbonCategory.qdim ℂ X = ribbonScalarDim ℂ
      (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality) X := by
  have h := Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ C)
    (RibbonCategory.dim X))
  rw [algebraMap_end_apply] at h
  have hd : RibbonCategory.dim X = ribbonDim
      (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality) X := by
    simp [RibbonCategory.dim, RibbonCategory.canonicalPivotal, ribbonDim, ribbonTrace,
      quantumTraceB, drinfeldMorphism]
  rw [ribbonScalarDim, ← hd, ← h]
  exact (endScalar_smul_id ℂ (id_nonzero _) _).symm

variable (C) in
/-- **The class of ribbon categories**: over the complex numbers, the dimension of a fusion category
with the structure of a ribbon category is its global dimension. -/
theorem globalDim_ribbonCategory [IsFusion ℂ C] : RibbonCategory.globalDim C = globalDim ℂ C := by
  have hr : IsRibbon (C := C)
      (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality) :=
    ⟨BalancedCategory.twist_tensor, fun X => (RibbonCategory.twist_rightDual X).symm⟩
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  rw [hr.globalDim_eq_premodularDim ℂ, premodularDim, if_pos ⟨inferInstance, hr⟩, premodularDimAux,
    RibbonCategory.globalDim, ← finsum_comp_equiv e]
  refine finsum_congr fun i => ?_
  obtain ⟨a⟩ := he i
  rw [qdim_eq_ribbonScalarDim, ribbonScalarDim_eq_of_iso ℂ _ a]

end Complex

end SharedLemmasB.RibbonFusionDimensions
