/-
A shell in the round three-sphere.
-/
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Published5.CloseMetrics
import Canon.Lemmas.Published5.RadialMetric
import Canon.Lemmas.Published5.RoundFlow
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Published5.RicciSurgery.ShrinkingCylinder

/-!
# Shells in the round three-sphere

By the stereographic projection the points near an equator of the round three-sphere form a shell,
whose metric is a multiple of that of the round cylinder by a function.

* `Published5.inner_fderiv_stereographic`: the inverse of the stereographic projection is conformal.
* `Published5.exists_chartMetric_roundSphere`: the coordinates near an equator.
* `Published5.exists_isNeck_roundSphere`: the points near it form a neck of low precision.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module Riemannian Riemannian.Coord Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

/-- The inverse of the stereographic projection is conformal. -/
theorem inner_fderiv_stereographic {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗᵢ[ℝ] F) {v : F} (hv : ‖v‖ = 1)
    (hL : ∀ y, ⟪L y, v⟫ = 0) (y u w : E) :
    ⟪fderiv ℝ (fun z : E => v + (2 / (1 + ‖z‖ ^ 2)) • (L z - v)) y u,
      fderiv ℝ (fun z : E => v + (2 / (1 + ‖z‖ ^ 2)) • (L z - v)) y w⟫ =
        4 / (1 + ‖y‖ ^ 2) ^ 2 * ⟪u, w⟫ := by
  have hq : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun z : E => 2 / (1 + ‖z‖ ^ 2))
      ((-(4 / (1 + ‖y‖ ^ 2) ^ 2)) • innerSL ℝ y) y := by
    have h := (((hasDerivAt_inv hq.ne').const_mul 2).comp_hasFDerivAt y
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1))
    refine h.congr_fderiv ?_
    ext z
    simp only [smul_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun z : E => v + (2 / (1 + ‖z‖ ^ 2)) • (L z - v))
      ((2 / (1 + ‖y‖ ^ 2)) • L.toContinuousLinearMap +
        ((-(4 / (1 + ‖y‖ ^ 2) ^ 2)) • innerSL ℝ y).smulRight (L y - v)) y :=
    (h1.smul (L.toContinuousLinearMap.hasFDerivAt.sub_const v)).const_add v
  have hv' : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hL' (z) : ⟪v, L z⟫ = 0 := (real_inner_comm _ _).trans (hL z)
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, L.inner_map_map, hL, hL', hv',
    smul_eq_mul, real_inner_self_eq_norm_sq, real_inner_comm y]
  field_simp
  ring

/-- Near an equator the round three-sphere has coordinates with values in a shell, in which its
metric is a multiple of that of the round cylinder. -/
theorem exists_chartMetric_roundSphere (ℓ : ℝ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1),
      e.target = ball 0 ℓ \ closedBall 0 ℓ⁻¹ ∧ ∀ y ∈ e.target, y ≠ 0 →
        chartMetric (sphereRoundMetric 3).inner e y =
          (2 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 2) • cylinder y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2⁻¹ : ℝ) (by norm_num))
  let f := (stereographic' 3 v).trans R.toHomeomorph.toOpenPartialHomeomorph
  have hv : stereographic' 3 v ∈
      atlas (EuclideanSpace ℝ (Fin 3)) (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⟨v, rfl⟩
  have hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    Manifold.trans_continuousLinearEquiv_mem_maximalAtlas (IsManifold.subset_maximalAtlas hv) R
  have hft : f.target = univ := by simp [f]
  let U : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 ℓ \ closedBall 0 ℓ⁻¹
  have hU : IsOpen (f.source ∩ f ⁻¹' U) :=
    f.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_closedBall)
  refine ⟨f.restr (f.source ∩ f ⁻¹' U), restr_mem_maximalAtlas _ hf hU, ?_, fun y _ hy => ?_⟩
  · show f.target ∩ f.symm ⁻¹' interior (f.source ∩ f ⁻¹' U) = U
    ext y
    have hy : y ∈ f.target := hft ▸ mem_univ y
    simp only [hU.interior_eq, mem_inter_iff, mem_preimage, hy, f.map_target hy, f.right_inv hy,
      true_and]
  let L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin (3 + 1))))ᗮ.subtypeₗᵢ.comp
      (OrthonormalBasis.fromOrthogonalSpanSingleton 3
        (ne_zero_of_mem_unit_sphere v)).repr.symm.toLinearIsometry
  have hs (z) : ((f.symm z : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
      EuclideanSpace ℝ (Fin (3 + 1))) = v + (2 / (1 + ‖z‖ ^ 2)) • (L z - v) := by
    have h1 : ((f.symm z : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
        EuclideanSpace ℝ (Fin (3 + 1))) = (‖L (R.symm z)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • L (R.symm z) +
          (‖L (R.symm z)‖ ^ 2 + 4)⁻¹ • (‖L (R.symm z)‖ ^ 2 - 4) • v.val :=
      stereographic'_symm_apply v (R.symm z)
    have h2 : R.symm z = (2 : ℝ) • z := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      show z = (2⁻¹ : ℝ) • (2 : ℝ) • z
      rw [inv_smul_smul₀ two_ne_zero]
    rw [h1, h2, L.norm_map, norm_smul, map_smul]
    have h3 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    norm_num
    match_scalars <;> field_simp <;> ring
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) f.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hf).contMDiffAt
      (f.open_target.mem_nhds (hft ▸ mem_univ y))).mdifferentiableAt (by simp)
  have h := mfderiv_comp y ((contMDiff_coe_sphere (n := 3) (m := ∞) _).mdifferentiableAt (by simp))
    hd
  rw [mfderiv_eq_fderiv, show Subtype.val ∘ f.symm = _ from funext hs] at h
  ext u w
  have h4 := inner_fderiv_stereographic L (norm_eq_of_mem_sphere v)
    (fun z => Submodule.mem_orthogonal_singleton_iff_inner_left.1 (Submodule.coe_mem _)) y u w
  rw [h] at h4
  refine (sphereRoundMetric_inner 3 (f.symm y) _ _).trans (h4.trans ?_)
  have h5 : 0 < ‖y‖ := norm_pos_iff.2 hy
  show _ = 2 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 2 * (2 / ‖y‖ ^ 2 * ⟪u, w⟫)
  field_simp
  ring

/-- The points near an equator of a round three-sphere form a `7 / 2`-neck. -/
theorem exists_isNeck_roundSphere :
    ∃ (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
      (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
        (EuclideanSpace ℝ (Fin 3))), IsNeck (7 / 2) (scaleMetric (sphereRoundMetric 3) 6) x e ∧
      chartMetric (sphereRoundMetric 3).inner e (e x) = (1 / 2 : ℝ) • cylinder (e x) := by
  obtain ⟨e, he, het, h⟩ := exists_chartMetric_roundSphere (neckRadius (7 / 2))
  have h1 : 1 < neckRadius (7 / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have h0 {y} (hy : y ∈ e.target) : y ≠ 0 := by
    rintro rfl
    rw [het] at hy
    exact hy.2 (mem_closedBall_self (by positivity))
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hv' : v ∈ e.target := by
    rw [het, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hv, not_le]
    exact ⟨h1, inv_lt_one_of_one_lt₀ h1⟩
  have hR : scalarCurvature (scaleMetric (sphereRoundMetric 3) 6) (e.symm v) = 1 := by
    rw [scalarCurvature_roundSphere _ (by norm_num), div_self (by norm_num)]
  refine ⟨e.symm v, e, ⟨he, het, e.map_target hv', by rw [e.right_inv hv', hv],
    one_pos.trans_eq hR.symm, by norm_num, 12, by norm_num, fun y hy => ?_⟩, ?_⟩
  · have hq := pow_pos (norm_pos_iff.2 (h0 hy)) 2
    have h2 : ∀ a : Fin 2 → Fin 3, gram (fun y =>
        scalarCurvature (scaleMetric (sphereRoundMetric 3) 6) (e.symm v) •
          chartMetric (scaleMetric (sphereRoundMetric 3) 6).inner e y) y (a 0) (a 1) -
            gram cylinder y (a 0) (a 1) =
            (12 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 2 - 1) * gram cylinder y (a 0) (a 1) := fun a => by
      rw [gram, hR, chartMetric_scaleMetric (by norm_num), h y hy (h0 hy)]
      simp only [gram, Matrix.of_apply, smul_apply, smul_eq_mul]
      ring
    have hm : IsMetricOn cylinder ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      isMetricOn_radialMetric isOpen_compl_singleton
        (fun y hy => contDiffAt_const.div contDiffAt_id (pow_ne_zero 2 (norm_ne_zero_iff.2 hy)))
        fun y hy => div_pos two_pos (pow_pos (norm_pos_iff.2 hy) 2)
    rw [Nat.floor_eq_zero.2 (by norm_num), zero_add, Finset.sum_range_one]
    refine ((compSq_congr h2).trans (compSq_covIter_smul_gram hm _ (h0 hy) 0)).trans_le ?_
    have h3 : 0 ≤ 12 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 2 := by positivity
    have h4 : 12 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - ‖y‖ ^ 2)]
    rw [if_pos rfl]
    push_cast
    nlinarith
  · rw [e.right_inv hv', h v hv' (h0 hv'), hv]
    norm_num

end Published5
