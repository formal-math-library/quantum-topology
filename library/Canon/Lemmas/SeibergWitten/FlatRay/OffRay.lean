/-
Solutions whose zeros tend to a flat ray, off the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FirstCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.NearRay
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.MovingField.AwayFromZeros
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureNearZeros

/-!
# Solutions whose zeros tend to a ray, off the ray

Where a solution is near the field it has no zeros, so that its curvature is bounded there by a
number that does not depend on the size of the perturbation.

## Main results

* `SeibergWitten.FlatRay.IsNearRay.le_norm_firstPart_sq`: the part of a solution along the vacuum.
* `SeibergWitten.FlatRay.exists_curvature_le_of_isNearRay`: **bounds off the ray**.
-/

open Complex MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ η : ℝ} {k : ℝ → ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- **The part along the vacuum** of a solution whose zeros are near the ray. -/
theorem IsNearRay.le_norm_firstPart_sq (hk : IsFlatProfile (1 / 100) L k)
    (h : IsNearRay D η L κ k A α β) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (h0 : p.2 ≠ 0)
    (hη : η ≤ ‖p.2‖) (hc : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p)
    (hw : conj (s p) * t p = raySnd k p) : 3 / 4 ≤ ‖firstPart s t α β p‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := h.norm_sub_le p hp hη
  have h3 := (hk.norm_raySnd_bounds (mem_ball_zero_iff.1 hp.1)).1
  have h4 : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have h5 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 = rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2 := by
    rw [← hc, ← hw, norm_mul, norm_conj]
    ring
  have h6 : ‖conj (s p) * α p + conj (t p) * β p‖ ^ 2 = ‖s p * β p - t p * α p‖ ^ 2 +
      rayFst k p * (‖α p‖ ^ 2 - ‖β p‖ ^ 2) + 4 * (conj (raySnd k p) * (conj (α p) * β p)).re := by
    rw [← hc, ← hw]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      conj_re, conj_im, map_mul]
    ring
  have h7 : ‖raySnd k p‖ ^ 2 - ‖raySnd k p‖ * (‖p.2‖ / 16) ≤
      (conj (raySnd k p) * (conj (α p) * β p)).re := by
    have h9 : (conj (raySnd k p) * (conj (α p) * β p)).re = ‖raySnd k p‖ ^ 2 +
        (conj (raySnd k p) * (conj (α p) * β p - raySnd k p)).re := by
      rw [mul_sub, sub_re, conj_mul', ← ofReal_pow, ofReal_re]
      ring
    have h10 := (abs_le.1 (abs_re_le_norm (conj (raySnd k p) *
      (conj (α p) * β p - raySnd k p)))).1
    rw [norm_mul, norm_conj] at h10
    have h11 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (raySnd k p))
    linarith
  have h8 : rayFst k p ^ 2 - |rayFst k p| * (‖p.2‖ / 16) ≤
      rayFst k p * (‖α p‖ ^ 2 - ‖β p‖ ^ 2) := by
    have h9 := (abs_le.1 (abs_mul (rayFst k p) (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p)).le).1
    have h10 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (rayFst k p))
    linarith
  have h9 : 0 < (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 := by nlinarith
  rw [firstPart, norm_div, norm_real, div_pow, Real.norm_eq_abs, sq_abs, le_div_iff₀ h9, h5, h6]
  have h10 : |rayFst k p| * ‖p.2‖ ≤ rayFst k p ^ 2 + ‖p.2‖ ^ 2 / 4 := by
    rw [← sq_abs (rayFst k p)]
    linarith [sq_nonneg (|rayFst k p| - ‖p.2‖ / 2)]
  have h11 : ‖raySnd k p‖ * ‖p.2‖ ≤ 200 / 99 * ‖raySnd k p‖ ^ 2 := by
    nlinarith [norm_nonneg (raySnd k p)]
  have h12 : ‖p.2‖ ^ 2 ≤ (200 / 99) ^ 2 * ‖raySnd k p‖ ^ 2 := by
    nlinarith [norm_nonneg (raySnd k p)]
  linarith [sq_nonneg ‖s p * β p - t p * α p‖, sq_nonneg (rayFst k p), sq_nonneg ‖raySnd k p‖]

/-- **Bounds off the ray**. -/
theorem exists_curvature_le_of_isNearRay (D : ℝ) {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ →
      IsFlatProfile (1 / 100) L k → IsNearRay D η L κ k A α β → ‖p.1‖ ≤ L - 1 →
        3 / 2 * η ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 →
          κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ K ∧
            ∀ i j, |MovingField.curvature A i j p| ≤ K := by
  obtain ⟨D₁, H₁⟩ := exists_isVacuumOn_ray hη
  obtain ⟨D₂, H₂⟩ := exists_sum_sq_le_of_integral_le D
  set D₃ := max D₁ |D₂|
  have hr : 0 < min (η / 4) (1 / 8) := by positivity
  obtain ⟨K, hK, H₃⟩ := exists_le_of_half_le D₃ hr
  refine ⟨max K 1, by positivity, fun {L κ k α β A p} hκ hk h hp1 hp2 hp3 => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨s, t, hst, hf⟩ := H₁ hk
  set U : Set (ℂ × ℂ) := {p ∈ ball 0 (L - 1 / 4) ×ˢ ball 0 (7 / 4) | η < ‖p.2‖} with hU
  have hUo : IsOpen U :=
    (isOpen_ball.prod isOpen_ball).inter (isOpen_lt continuous_const continuous_snd.norm)
  have hUL : ball (0 : ℂ) (L - 1 / 4) ×ˢ ball (0 : ℂ) (7 / 4) ⊆ ball 0 L ×ˢ ball 0 2 :=
    Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num))
  have hf' (q : ℂ × ℂ) (hq : q ∈ U) := hf q (hUL hq.1) hq.2
  have hD : |D₂| ≤ D₃ := le_max_right _ _
  have hpU : closedBall p (min (η / 4) (1 / 8)) ⊆ U := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, le_min_iff] at hx
    have h1 := norm_fst_le (x - p)
    have h2 := norm_snd_le (x - p)
    have h3 := norm_le_norm_add_norm_sub' x.1 p.1
    have h4 := norm_le_norm_add_norm_sub' x.2 p.2
    have h5 := norm_le_norm_add_norm_sub x.2 p.2
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩
  have h1 := H₃ κ ((le_max_left _ _).trans hκ) (p := p) (U := U)
    ((hst.subset hUo fun q hq => ⟨hUL hq.1, hq.2⟩).mono (le_max_left _ _))
    ((h.isSolutionOn.subset fun q hq => hUL hq.1).congr (fun q hq => (hf' q hq).1)
      fun q hq => (hf' q hq).2) (fun q hq => ?_) hpU fun q hq => ?_
  · obtain ⟨h1, -, -, h2⟩ := h1
    rw [defect, norm_sq_add_norm_sq_eq_rayLength (hf' p (hpU (mem_closedBall_self hr.le))).1
      (hf' p (hpU (mem_closedBall_self hr.le))).2] at h1
    exact ⟨h1.trans (le_max_left _ _), fun i j => (h2 i j).trans (le_max_left _ _)⟩
  · refine (H₂ hκ1 hk h.isSolutionOn h.integral_curvature_le (mem_ball_zero_iff.1 hq.1.1).le
      (mem_ball_zero_iff.1 hq.1.2).le).trans ?_
    rw [← sq_abs (D₂ * κ), abs_mul, abs_of_pos (by linarith : 0 < κ)]
    gcongr
  · have h3 := hpU hq
    have h4 := h.le_norm_firstPart_sq hk (hUL h3.1) (norm_pos_iff.1 (hη.trans h3.2)) h3.2.le
      (hf' q h3).1 (hf' q h3).2
    linarith

end SeibergWitten.FlatRay
