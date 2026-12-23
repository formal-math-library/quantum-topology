/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
/-
The boundary of a simplex around the origin, projected radially, is a fundamental cycle of the
sphere.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic

/-!
# Boundaries of singular chains, and the stereographic chart

* `AlgebraicTopology.singularChainBoundary_single_eq_sum_single`: the boundary of a multiple of a
  singular simplex, with the signs inside the coefficients.
* `AlgebraicTopology.singularChainBoundary_singularChainBoundary`: the boundary of a boundary of
  singular chains vanishes.
* `Manifold.exists_linearMap_extChartAt_sphere`: the stereographic chart of Mathlib at a point of
  the sphere, in linear terms.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of a multiple of a singular simplex, with the signs inside the coefficients. -/
theorem singularChainBoundary_single_eq_sum_single (m : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) (a : ℤ) :
    singularChainBoundary X (m + 1) (Finsupp.single σ a) =
      ∑ i : Fin (m + 2), Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
        ((-1) ^ (i : ℕ) * a) := by
  rw [singularChainBoundary_single_succ]
  simp only [Finsupp.smul_single, smul_eq_mul]

/-- The boundary of a boundary of singular chains vanishes. -/
theorem singularChainBoundary_singularChainBoundary (m : ℕ) (c : singularChain X (m + 2)) :
    singularChainBoundary X (m + 1) (singularChainBoundary X (m + 2) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single σ a =>
    rw [singularChainBoundary_single_eq_sum_single, map_sum]
    simp only [singularChainBoundary_single_eq_sum_single]
    rw [← Finset.sum_product']
    let P := Fin (m + 3) × Fin (m + 2)
    let S : Finset P := Finset.univ.filter fun ij : P => (ij.1 : ℕ) ≤ (ij.2 : ℕ)
    rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
      ← Finset.sum_neg_distrib]
    let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
      (ij.2.succ, Fin.castLT ij.1
        (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.2)))
    apply Finset.sum_bij φ
    · intro ij hij
      simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
        Fin.val_castLT] at hij ⊢
      exact (Nat.lt_succ_of_le hij).not_ge
    · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · have := congr_arg Prod.snd h
        simp only [φ] at this
        exact Fin.ext (by simpa using congr_arg Fin.val this)
      · have := congr_arg Prod.fst h
        simpa [φ] using this
    · rintro ⟨i', j'⟩ hij'
      simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
      refine ⟨(Fin.castSucc j', i'.pred ?_), ?_, ?_⟩
      · rintro rfl
        simp at hij'
      · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
        exact Nat.le_sub_one_of_lt hij'
      · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
    · rintro ⟨i, j⟩ hij
      have hij' : (i : ℕ) ≤ j := by simpa [S] using hij
      simp only [φ]
      rw [← Finsupp.single_neg]
      have hδ : (TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
          (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.castLT i (lt_of_le_of_lt hij' (Fin.is_lt j)))
            ((TopCat.toSSet.obj (TopCat.of X)).δ j.succ σ) := by
        have h := CategoryTheory.SimplicialObject.δ_comp_δ (X := TopCat.toSSet.obj (TopCat.of X))
          (i := Fin.castLT i (lt_of_le_of_lt hij' (Fin.is_lt j))) (j := j) (by
            rw [Fin.le_def]; simpa using hij')
        have h2 := ConcreteCategory.congr_hom h σ
        simp only [ConcreteCategory.comp_apply, Fin.castSucc_castLT] at h2
        exact h2.symm
      rw [hδ]
      congr 1
      simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
      ring

end AlgebraicTopology

open scoped Manifold RealInnerProductSpace
open Module AlgebraicTopology

namespace Manifold

set_option backward.isDefEq.respectTransparency false in
/-- **The stereographic chart of Mathlib at a point of the sphere, in linear terms.**
Mathlib's preferred chart of `Sⁿ` at `x` is the stereographic projection from `-x` followed by a
linear isometry of `x^⊥` with `ℝⁿ`.  So there are linear maps `A : ℝⁿ⁺¹ → ℝⁿ` (orthogonal
projection to `x^⊥`, then the isometry) and `B : ℝⁿ → ℝⁿ⁺¹` (its inverse, into `x^⊥`) such that
the chart is `y ↦ (2 / (1 + ⟪x, y⟫)) • A y` away from `-x`, with all of `ℝⁿ` as target, and the
differential at `x` of the inclusion of the sphere is `B`. -/
theorem exists_linearMap_extChartAt_sphere (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, B (A y) = y - ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ •
        (x : EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (∀ w, A (B w) = w) ∧
      (extChartAt (𝓡 n) x).source = {-x}ᶜ ∧
      (extChartAt (𝓡 n) x).target = Set.univ ∧
      (∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, y ≠ -x →
        extChartAt (𝓡 n) x y =
          (2 / (1 + ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
            (y : EuclideanSpace ℝ (Fin (n + 1)))⟫)) • A y) ∧
      ∀ w : TangentSpace (𝓡 n) x,
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x w = B w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) with hv
  have hvx : v = -(x : EuclideanSpace ℝ (Fin (n + 1))) := rfl
  have hvn : ‖v‖ = 1 := norm_eq_of_mem_sphere (-x)
  set U : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-x))).repr with hU
  refine ⟨U.toLinearEquiv.toLinearMap ∘ₗ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto).toLinearMap,
    (ℝ ∙ v)ᗮ.subtype ∘ₗ U.symm.toLinearEquiv.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, LinearIsometryEquiv.symm_apply_apply, Submodule.subtype_apply]
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hvn, hvx, inner_neg_left, neg_smul, smul_neg,
      neg_neg]
  · intro w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      LinearIsometryEquiv.apply_symm_apply]
  · rw [extChartAt_source]
    exact stereographic'_source (-x)
  · rw [extChartAt_target]
    simp only [mfld_simps]
    exact stereographic'_target (-x)
  · intro y hy
    have h1 : extChartAt (𝓡 n) x y = U (stereographic hvn y) := rfl
    have h2 : (1 : ℝ) - ⟪v, (y : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
        1 + ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (y : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
      rw [hvx, inner_neg_left, sub_neg_eq_add]
    rw [h1, stereographic_apply, map_smul, h2]
    rfl
  · intro w
    rw [((contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero).mvfderiv]
    simp only [fderivWithin_univ, mfld_simps]
    have h0 : chartAt (EuclideanSpace ℝ (Fin n)) x x = 0 := by
      have h1 : chartAt (EuclideanSpace ℝ (Fin n)) x x = U (stereographic hvn x) := rfl
      rw [h1, stereographic_neg_apply x, map_zero]
    have hfun : (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) =
        (stereoInvFunAux v ∘ (Subtype.val : (ℝ ∙ v)ᗮ → EuclideanSpace ℝ (Fin (n + 1)))) ∘
          U.symm := by
      funext z
      rfl
    have hd : HasFDerivAt
        ((stereoInvFunAux v ∘ (Subtype.val : (ℝ ∙ v)ᗮ → EuclideanSpace ℝ (Fin (n + 1)))) ∘
          U.symm)
        ((ℝ ∙ v)ᗮ.subtypeL.comp
          (U.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] (ℝ ∙ v)ᗮ)) 0 := by
      have h1 : HasFDerivAt
          (stereoInvFunAux v ∘ (Subtype.val : (ℝ ∙ v)ᗮ → EuclideanSpace ℝ (Fin (n + 1))))
          (ℝ ∙ v)ᗮ.subtypeL (U.symm 0) := by
        rw [map_zero]
        exact hasFDerivAt_stereoInvFunAux_comp_coe v
      exact h1.comp 0 U.symm.toContinuousLinearEquiv.hasFDerivAt
    rw [h0, hfun, hd.fderiv]
    rfl

end Manifold
