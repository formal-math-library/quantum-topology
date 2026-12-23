/-
Solutions near a flat ray, from a fixed scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.LongCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.LongPhase
import Canon.Lemmas.SeibergWitten.FlatRay.MassAlongRay
import Canon.Lemmas.SeibergWitten.FlatRay.NearRaySolution

/-!
# Solutions near a flat ray, from a fixed scale

If a solution is nearly as long as the field off the half of a flat ray, then its zeros are near the
ray, and its curvature and its energy are bounded. We write this for coordinates of half the scale.

## Main result

* `SeibergWitten.FlatRay.exists_isNearRay_zoom`
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Pointwise

noncomputable section

namespace SeibergWitten.FlatRay

/-- The coordinates of half the scale. -/
private theorem norm_half (p : ℂ × ℂ) : ‖(((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).1‖ = ‖p.1‖ / 2 ∧
    ‖(((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).2‖ = ‖p.2‖ / 2 := by
  simp
  constructor <;> ring

/-- **From a fixed scale**: solutions that are nearly as long as the field off the ray. -/
theorem exists_isNearRay_zoom (D L k₁ : ℝ) (hL : 3 ≤ L) (hk₁ : 0 < k₁) : ∃ D' : ℝ, ∀ η : ℝ, 0 < η →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
      K ≤ κ → IsFlatProfile (1 / 100) L k →
      (∀ t, 1 / 4 ≤ t → t < L → k₁ ≤ k t ∧ k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
        IsNearRay D' η (2 * (L - 2)) (κ / 8) (zoomProfile 0 (1 / 2) k) (zoomForm 0 (1 / 2) A)
          (zoomSection 0 (1 / 2) α) (zoomSection 0 (1 / 2) β) := by
  obtain ⟨D₁, H₁⟩ := exists_integral_curvature_le_of_isLongOffRay D L one_pos
  obtain ⟨D₂, ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_integral_le_of_isLongOffRay D L k₁ hL hk₁
  obtain ⟨ε₃, K₃, hε₃, hK₃, H₃⟩ := exists_phase_of_isLongOffRay hk₁ (r := 1 / 4) (by norm_num)
    le_rfl
  refine ⟨max (32 * D₁) (16 * D₂), fun η hη => ?_⟩
  obtain ⟨ε₄, K₄, hε₄, hK₄, H₄⟩ := exists_norm_sub_le_of_isLongOffRay (η := min (η / 2) 1)
    (δ := η / 32) (by positivity) (by positivity)
  refine ⟨min ε₂ (min ε₃ ε₄), 1 + K₂ + K₃ + K₄, by positivity, by positivity,
    fun {κ k α β A} hκ hk hk' h => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hz {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) (2 * (L - 2)) ×ˢ ball (0 : ℂ) 2) :
      ((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p ∈ ball (0 : ℂ) (L - 2) ×ˢ ball (0 : ℂ) 1 := by
    rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, (norm_half p).1, (norm_half p).2]
    constructor
    · linarith [mem_ball_zero_iff.1 hp.1]
    · linarith [mem_ball_zero_iff.1 hp.2]
  have hU : ball (0 : ℂ) (L - 2) ×ˢ ball (0 : ℂ) 1 ⊆ ball 0 L ×ˢ ball 0 2 :=
    prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball one_le_two)
  have hsol := (isSolutionOn_zoom h.isSolutionOn hl 0).mono fun p hp => hU (hz hp)
  rw [show (1 / 2 : ℝ) ^ 3 * κ = κ / 8 by ring] at hsol
  refine ⟨hsol, fun b hb hb' Q hQ hQb => ?_, fun Q hQ hQL => ?_, fun p hp hp' => ?_, ?_⟩
  · have hb0 := mem_ball_zero_iff.1 (hb (mem_ball_self one_pos))
    have h1 : (1 / 2 : ℝ) • Q ⊆ ball ((1 / 2 : ℝ) • b) (1 / 2) ×ˢ ball 0 1 := by
      refine (smul_set_mono hQb).trans_eq ?_
      rw [smul_set_prod, _root_.smul_ball hl.ne', _root_.smul_ball hl.ne', smul_zero,
        Real.norm_of_nonneg hl.le]
      norm_num
    have hb1 : ‖(1 / 2 : ℝ) • b‖ = ‖b‖ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      ring
    have hb2 : |((1 / 2 : ℝ) • b).im| = |b.im| / 2 := by
      rw [smul_im, smul_eq_mul, abs_mul, abs_of_pos hl]
      ring
    have h2 := H₂ (b := (1 / 2 : ℝ) • b) (by linarith) hk hk' (h.mono (min_le_left _ _))
      (by linarith) (by linarith)
    have h3 := setIntegral_comp_smul (fun p => κ / 2 * (rayLength k p * |rayLength k p -
      (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)) Q hl
    have h4 {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f (ball 0 L ×ˢ ball 0 2)) :
        IntegrableOn f (ball ((1 / 2 : ℝ) • b) (1 / 2) ×ˢ ball 0 1) := by
      refine ((hf.mono (prod_mono (closedBall_subset_ball' ?_)
        (closedBall_subset_ball one_lt_two))).integrableOn_compact ((isCompact_closedBall
          ((1 / 2 : ℝ) • b) (1 / 2)).prod (isCompact_closedBall 0 1))).mono_set
            (prod_mono ball_subset_closedBall ball_subset_closedBall)
      rw [dist_zero_right]
      linarith
    have h5 := h.isSolutionOn.contDiffOn_first.continuousOn
    have h6 := h.isSolutionOn.contDiffOn_second.continuousOn
    have h7 := (continuous_rayLength hk.contDiff).continuousOn (s := ball 0 L ×ˢ ball 0 2)
    have h8 : ∫ p in (1 / 2 : ℝ) • Q, κ / 2 * (rayLength k p * |rayLength k p -
        (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ D₂ := by
      refine le_trans ?_ ((setIntegral_mono_set (h4 (by fun_prop)) (.of_forall fun p =>
        mul_nonneg hκ0.le (abs_nonneg _)) h1.eventuallyLE).trans h2)
      refine setIntegral_mono_on ((h4 (by fun_prop)).mono_set h1) ((h4 (by fun_prop)).mono_set h1)
        (hQ.smul (1 / 2 : ℝ)).measurableSet fun p hp => ?_
      have h8 := hk.rayLength_le (p := p) (by
        have h9 := norm_le_norm_add_norm_sub' p.1 ((1 / 2 : ℝ) • b)
        have h10 := mem_ball_iff_norm.1 (h1 hp).1
        linarith)
      have h9 : 0 ≤ κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| := by positivity
      nlinarith [mem_ball_zero_iff.1 (h1 hp).2]
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ ((1 / 2) ^ 4)⁻¹ by positivity)
    rw [← h3] at h9
    refine (le_of_eq ?_).trans (h9.trans ?_)
    · refine integral_congr_ae (.of_forall fun p => ?_)
      have h10 : rayLength (zoomProfile 0 (1 / 2) k) p = _ := rayLength_zoomProfile (k := k) 0 p hl
      beta_reduce
      rw [h10, norm_zoomSection_sq 0 p hl, norm_zoomSection_sq 0 p hl, Prod.mk_zero_zero, zero_add,
        ← mul_add, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hl)]
      ring
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      norm_num
  · have h1 := H₁ (by linarith) hk h ((1 / 2 : ℝ) • Q) (hQ.smul (1 / 2 : ℝ)) (by
      rintro _ ⟨p, hp, rfl⟩
      have h1 := hz (hQL hp)
      rw [Prod.mk_zero_zero, zero_add] at h1
      exact prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num)) h1)
    have h2 := setIntegral_comp_smul (fun p => ∑ i, ∑ j, |MovingField.curvature A i j p|) Q hl
    have h3 (i j : Fin 4) (p : ℂ × ℂ) : MovingField.curvature (zoomForm 0 (1 / 2) A) i j p =
        (1 / 2) ^ 2 * MovingField.curvature A i j ((1 / 2 : ℝ) • p) := by
      refine (connectionCurvature_comp_scale ((0 : ℂ), (0 : ℂ)) p _ _).trans ?_
      rw [Prod.mk_zero_zero, zero_add]
      rfl
    simp only [h3, abs_mul, ← Finset.mul_sum, integral_const_mul]
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_right (le_max_left (32 * D₁) (16 * D₂)) hκ0.le
    norm_num
    linarith
  · have h1 := mem_ball_zero_iff.1 (hz hp).1
    have h2 := mem_ball_zero_iff.1 (hz hp).2
    obtain ⟨h3, h4⟩ := H₄ (p := (0, 0) + (1 / 2 : ℝ) • p) (by linarith) hk
      (h.mono ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith [min_le_right (η / 2) 1]) (by linarith [min_le_right (η / 2) 1])
      ((min_le_left _ _).trans (by rw [(norm_half p).2]; linarith))
    have h5 : rayFst (zoomProfile 0 (1 / 2) k) p = _ := rayFst_zoomProfile (k := k) 0 p
    have h6 : raySnd (zoomProfile 0 (1 / 2) k) p = _ := raySnd_zoomProfile (k := k) 0 p hl.ne'
    rw [h5, h6, norm_zoomSection_sq 0 p hl, norm_zoomSection_sq 0 p hl, conj_zoomSection_mul 0 p hl,
      ← mul_sub, ← mul_sub, ← smul_sub, norm_smul, abs_mul]
    norm_num at h3 h4 ⊢
    constructor <;> linarith
  · obtain ⟨ξ, hξ, h1⟩ := H₃ (by linarith) (by linarith) hk (fun t ht ht' => (hk' t ht ht').2)
      (h.mono ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) (2 * (L - 2)) ×ˢ ball (0 : ℂ) 2) :
        ((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p ∈
          ball (0 : ℂ) (L - 1 / 4) ×ˢ ball (0 : ℂ) (2 - 1 / 4) :=
      prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num)) (hz hp)
    have h3 {p : ℂ × ℂ} (hp : 1 < ‖p.2‖) :
        1 / 2 < ‖(((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).2‖ := by
      rw [(norm_half p).2]
      linarith
    refine ⟨fun p => ξ ((0, 0) + (1 / 2 : ℝ) • p), hξ.comp (contDiff_const.add
      (contDiff_const_smul _)).contDiffOn fun p hp => ⟨h2 hp.1, h3 hp.2⟩, fun p hp hp1 => ?_⟩
    have h4 := h1 _ (h2 hp) (h3 hp1)
    have h5 : (((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).2 = (1 / 2 : ℝ) * p.2 := by simp
    rw [(norm_half p).2, h5] at h4
    rw [zoomSection, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast at h4 ⊢
    linear_combination 2 * (√(1 / 2) : ℂ)⁻¹ * h4

end SeibergWitten.FlatRay
