/-
Scale charts about the centres of necks and in the caps of surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.ScaleChart
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature

/-!
# Where scale charts come from

* `Riemannian.Surgery.exists_isScaleChart_of_isNeck`: the middle sphere of a neck.
* `Riemannian.Surgery.exists_isScaleChart_of_isSurgeryCap`: a ball of a surgery cap.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Metric

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- **Scale charts at the centres of necks**, with the constant `64`. -/
theorem exists_isScaleChart_of_isNeck :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε Q : ℝ} {φ : Space 3 → M}, IsNeck g ε Q φ → ε ≤ ε₀ → ∀ y : Space 3, ‖y‖ = 1 →
        ∃ ψ, IsScaleChart g 64 (φ y) ψ := by
  obtain ⟨ε₀, hε₀, hscal⟩ := exists_scal_near_neck (η := 1 / 2) (by norm_num)
  refine ⟨min ε₀ (1 / 4), lt_min hε₀ (by norm_num), fun {M} _ _ _ g {ε Q φ} hφ hε y hy => ?_⟩
  have hε4 : ε ≤ 1 / 4 := hε.trans (min_le_right _ _)
  have hL : (4 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ four_pos hφ.quality_pos, inv_eq_one_div]
    exact hε4
  have hnorm : ∀ w ∈ Metric.ball y (1 / 4), 3 / 4 < ‖w‖ ∧ ‖w‖ < 5 / 4 := fun w hw => by
    have h := (abs_norm_sub_norm_le w y).trans_lt (mem_ball_iff_norm.1 hw)
    rw [abs_lt, hy] at h
    constructor <;> linarith [h.1, h.2]
  have hsub : Metric.ball y (1 / 4) ⊆ shell 3 ε⁻¹ := fun w hw => by
    obtain ⟨h1, h2⟩ := hnorm w hw
    refine ⟨lt_of_le_of_lt ?_ h1, h2.trans_le (by linarith [Real.add_one_le_exp ε⁻¹])⟩
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [Real.add_one_le_exp ε⁻¹])
  refine ⟨_, isScaleChart_comp_affine (a := y) (d := 1 / 4) (m := 1) (k := 4) (c := 1 / 2)
    (C := 3 / 2) (by norm_num) hφ.scale_pos one_pos (by norm_num) (hφ.contMDiffOn.mono hsub)
    (hφ.injOn.mono hsub) (fun w hw u => ?_) (fun w hw u => ?_) (fun w hw => ?_) (by norm_num)
    (by norm_num) (by norm_num)⟩
  all_goals obtain ⟨h1, h2⟩ := hnorm w hw
  · have h := (abs_le.1 (hφ.abs_sub_cylinder_le (hsub hw) u u)).1
    rw [real_inner_self_eq_norm_sq, mul_assoc, ← pow_two] at h
    have h3 : 1 ≤ 2 / ‖w‖ ^ 2 - ε / ‖w‖ ^ 2 := by
      rw [← sub_div, le_div_iff₀ (pow_pos (by linarith) 2)]
      linarith [pow_le_pow_left₀ (norm_nonneg w) h2.le 2]
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u‖)]
  · have h := (abs_le.1 (hφ.abs_sub_cylinder_le (hsub hw) u u)).2
    rw [real_inner_self_eq_norm_sq, mul_assoc, ← pow_two] at h
    have h3 : 2 / ‖w‖ ^ 2 + ε / ‖w‖ ^ 2 ≤ 4 := by
      rw [← add_div, div_le_iff₀ (pow_pos (by linarith) 2)]
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h1.le 2]
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u‖)]
  · have h := abs_le.1 (hscal g hφ (hε.trans (min_le_left _ _)) w (hsub hw))
    constructor <;> linarith [h.1, h.2]

/-- **Scale charts in surgery caps.** For each radius `r` there is a constant for the points of
the ball of radius `r` of the caps of small quality. -/
theorem exists_isScaleChart_of_isSurgeryCap (r : ℝ) :
    ∃ δ₀ > 0, ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        ∀ z ∈ closedBall (0 : Space 3) r, ∃ χ, IsScaleChart g Λ (ψ z) χ := by
  set ρ := |r| + 1
  obtain ⟨δ₁, hδ₁, c, hc, C, hscal⟩ := exists_scal_surgeryCap ρ
  obtain ⟨m, hm, hcap⟩ := exists_mul_norm_sq_le_capCoord ρ
  obtain ⟨k, hk⟩ := (isCompact_closedBall (0 : Space 3) ρ).exists_bound_of_continuousOn
    ((StandardCap.isMetricOn_capCoord (E := Space 3)).contDiffOn.continuousOn.mono
      (subset_univ _))
  set Λ := max (max 1 (c * (m / 2))⁻¹) (max (C * (k + m / 2)) (C / c)) with hΛ
  refine ⟨min δ₁ (min (m / 2) ρ⁻¹), by positivity, Λ, (le_max_left _ _).trans (le_max_left _ _),
    fun {M} _ _ _ g {δ Q ψ} hψ hδ hle hQ z hz => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hlem, hleρ⟩ := hle
  have hρe : ρ ≤ Real.exp δ⁻¹ := by
    linarith [Real.add_one_le_exp δ⁻¹, (le_inv_comm₀ (by positivity : 0 < ρ) hδ).2 hleρ]
  have hsub : Metric.ball z 1 ⊆ Metric.ball (0 : Space 3) ρ :=
    Metric.ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [mem_closedBall_zero_iff.1 hz, le_abs_self r])
  have hclose : ∀ w ∈ Metric.ball (0 : Space 3) ρ, ∀ u,
      |Q * pullback g ψ w u u - StandardCap.capCoord w u u| ≤ δ * ‖u‖ ^ 2 := fun w hw u => by
    have h0 := hψ.close 0 (by simpa using inv_nonneg.2 hδ.le) w
      (Metric.ball_subset_ball hρe hw)
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 : ‖Q • pullback g ψ w - StandardCap.capCoord w‖ ≤ δ :=
      (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_pow₀ (by linarith [norm_nonneg w]))).trans h0
    have h2 := (Q • pullback g ψ w - StandardCap.capCoord w).le_opNorm₂ u u
    simp only [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs] at h2
    refine h2.trans ?_
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine ⟨_, isScaleChart_comp_affine (a := z) (d := 1) (Λ := Λ) (m := m / 2) (k := k + m / 2)
    one_pos hQ (half_pos hm) hc
    (hψ.contMDiffOn.mono (hsub.trans (Metric.ball_subset_ball hρe)))
    (hψ.injOn.mono (hsub.trans (Metric.ball_subset_ball hρe))) (fun w hw u => ?_)
    (fun w hw u => ?_)
    (fun w hw => hscal g hψ hδ hle1 hQ w (Metric.ball_subset_closedBall (hsub hw))) ?_ ?_ ?_⟩
  · have h := (abs_le.1 (hclose w (hsub hw) u)).1
    linarith [hcap w (Metric.ball_subset_closedBall (hsub hw)) u,
      mul_le_mul_of_nonneg_right hlem (sq_nonneg ‖u‖)]
  · have h := (abs_le.1 (hclose w (hsub hw) u)).2
    have h2 := (le_abs_self _).trans ((StandardCap.capCoord w).le_opNorm₂ u u)
    rw [mul_assoc, ← pow_two] at h2
    linarith [mul_le_mul_of_nonneg_right (hk w (Metric.ball_subset_closedBall (hsub hw)))
      (sq_nonneg ‖u‖), mul_le_mul_of_nonneg_right hlem (sq_nonneg ‖u‖)]
  · rw [one_pow, mul_one, ← inv_le_iff_one_le_mul₀ (by positivity)]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [one_pow, mul_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [← div_le_iff₀ hc]
    exact (le_max_right _ _).trans (le_max_right _ _)

end Riemannian.Surgery
