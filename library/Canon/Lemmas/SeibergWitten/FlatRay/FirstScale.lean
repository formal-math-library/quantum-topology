/-
Solutions of the Seiberg-Witten equations whose zeros tend to a flat ray, at a quarter of the scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FirstScaleCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.FirstScaleEnergy
import Canon.Lemmas.SeibergWitten.FlatRay.NearRaySolution

/-!
# The first scale near a flat ray

For a fixed field and large perturbations the zeros of a solution tend to the ray. At a quarter of
the scale it is a solution near a ray, with one bound of the energy for all fields.

## Main result

* `SeibergWitten.FlatRay.exists_isRaySolution_of_isNearRay`
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- **The first scale**: solutions whose zeros tend to a ray, at a quarter of the scale. -/
theorem exists_isRaySolution_of_isNearRay : ∃ D₀ δ : ℝ, 0 < D₀ ∧ 0 < δ ∧ ∀ L D k₁ : ℝ, 12 ≤ L →
    0 < k₁ → ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K ≤ κ → IsFlatProfile δ L k →
      (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        IsRaySolution D₀ L (κ / 64) (zoomProfile 0 (1 / 4) k) (zoomForm 0 (1 / 4) A)
          (zoomSection 0 (1 / 4) α) (zoomSection 0 (1 / 4) β) := by
  obtain ⟨D₀, δ, hD₀, hδ, h1⟩ := exists_integral_le_of_isNearRay
  refine ⟨D₀, min δ (1 / 100), hD₀, by positivity, fun L D k₁ hL hk₁ => ?_⟩
  obtain ⟨η₁, K₁, hη₁, hK₁, h1⟩ := h1 D k₁ hk₁
  obtain ⟨η₂, K₂, hη₂, hK₂, h2⟩ := exists_sum_sq_le_of_isNearRay D
  refine ⟨min (1 / 4) (min η₁ η₂), max K₁ K₂, by positivity, by positivity,
    fun {κ k α β A} hκ hk hk1 h => ?_⟩
  have hκ0 : 0 < κ := hK₁.trans_le ((le_max_left _ _).trans hκ)
  have hk' : IsFlatProfile (1 / 100) L k := ⟨hk.contDiff, fun t ht n hn =>
    (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_right _ _)⟩
  have ha : zoomForm 0 1 A = A := funext fun p => by simp [zoomForm, Prod.mk_zero_zero]
  have hs (f : ℂ × ℂ → ℂ) : zoomSection 0 1 f = f :=
    funext fun p => by simp [zoomSection, Prod.mk_zero_zero]
  have h0 : IsNearRay D (min (1 / 4) (min η₁ η₂)) L κ k A α β := by
    simpa only [ofReal_zero, ha, hs] using h 0
  have h3 := h0.isRaySolution_zoom (D' := D₀) (L' := L) (l := 1 / 4) hk' le_rfl (by norm_num)
    (min_le_left _ _) (by linarith) (fun p hp => h2 ((le_max_right _ _).trans hκ) hk'
      (h0.mono ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith [mem_ball_zero_iff.1 hp.1]) (by linarith [mem_ball_zero_iff.1 hp.2]))
    fun b hb Q _ hQb => ?_
  · rwa [show (1 / 4 : ℝ) ^ 3 * κ = κ / 64 by ring] at h3
  have hb0 : ‖b‖ < 1 / 4 * L := mem_ball_zero_iff.1 (hb (mem_ball_self (by norm_num)))
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hQb
  refine (setIntegral_mono_set ?_ (.of_forall fun p => ?_) hQb.eventuallyLE).trans
    ((h1 ((le_max_left _ _).trans hκ) ⟨hk.contDiff, fun t ht n hn =>
      (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_left _ _)⟩ hk1 (fun s =>
        (h s).mono ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith [abs_im_le_norm b] : |b.im| ≤ L - 8)).trans_eq (by ring))
  · have h6 : closedBall b (1 / 4) ×ˢ closedBall (0 : ℂ) (1 / 2) ⊆
        ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 := prod_mono
      (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
      (closedBall_subset_ball (by norm_num))
    have h7 : Continuous (rayLength k) := (((contDiff_rayFst hk.contDiff).continuous.pow 2).add
      (continuous_const.mul ((contDiff_raySnd hk.contDiff).continuous.norm.pow 2))).sqrt
    have h8 := h0.isSolutionOn.contDiffOn_first.continuousOn.mono h6
    have h9 := h0.isSolutionOn.contDiffOn_second.continuousOn.mono h6
    exact (ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)) (continuousOn_const.mul (h7.continuousOn.mul
        (h7.continuousOn.sub ((h8.norm.pow 2).add (h9.norm.pow 2))).abs))).mono_set
          (prod_mono ball_subset_closedBall ball_subset_closedBall)
  · exact mul_nonneg hκ0.le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

end SeibergWitten.FlatRay
