/-
Rays round which the zeros do not wind.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisForm

/-!
# Rays without zeros

The zeros of a solution of the Seiberg-Witten equations along a ray do not wind round it.  Then
there are none near the ray.

## Main result

* `SeibergWitten.FlatRay.exists_le_norm_rayPart_sq`
-/

open Metric SeibergWitten.VortexPosition

namespace SeibergWitten.FlatRay

/-- **No zeros** near a ray round which they do not wind. -/
theorem exists_le_norm_rayPart_sq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (D : ℝ) : ∃ η K : ℝ,
    0 < η ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, K ≤ κ →
      IsFlatProfile δ 2 k → (∀ t, |t| < 2 → δ / 4 ≤ k t) → IsAxisSolution 0 D 2 κ k A α β →
      (∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η) →
        ∀ z ∈ ball (0 : ℂ) 2, 3 / 4 ≤ ‖rayPart k α β (0, z)‖ ^ 2 := by
  set l := δ / 400 with hl
  have hl0 : 0 < l := by positivity
  obtain ⟨K, hK, h⟩ := exists_isVortexSection_zoom hδ1 hl0 (by rw [hl]; linarith) D
  obtain ⟨C, hC, hno⟩ := exists_le_norm_sq K
  refine ⟨l * min (1 / 2) C⁻¹, K + C / l ^ 3, by positivity,
    fun {κ k A α β} hκ hk hkδ hs hη z hz => ?_⟩
  have hCl : 0 < C / l ^ 3 := by positivity
  have h1 : C ≤ 2 * (l ^ 3 * κ) := by
    have h2 : C ≤ l ^ 3 * κ := by
      rw [← div_le_iff₀' (by positivity)]
      linarith
    linarith
  obtain ⟨hJ, hw, -, -, hwK, hint⟩ := h (by linarith) hk hkδ hs
  have h2 : l * min (1 / 2) C⁻¹ ≤ l / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hl0.le).trans_eq (mul_one_div _ _)
  refine not_lt.1 fun hlt => ?_
  have h3 : ‖z‖ ≤ l / 2 := (hη (0, z) ⟨mem_ball_self two_pos, hz⟩ hlt).trans h2
  have h4 := hno h1 (δ := min (1 / 2) C⁻¹) (by positivity) (by
    rw [← le_div_iff₀' hC, one_div C]
    exact min_le_right _ _) hJ hw hwK (fun p hp hpw => ?_) ((hint fun p hp hpw => (hη p
      ⟨ball_subset_ball one_le_two hp.1, hp.2⟩ hpw).trans h2).trans Nat.cast_zero) (l⁻¹ • z) ?_
  · rw [Prod.smul_mk, smul_zero, smul_inv_smul₀ hl0.ne'] at h4
    exact h4.not_gt hlt
  · have hl1 : l ≤ 1 := by linarith
    have h5 := hη (l • p) ⟨?_, ?_⟩ hpw
    · rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl0.le] at h5
      exact le_of_mul_le_mul_left h5 hl0
    all_goals
      rw [mem_ball_zero_iff] at hp ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl0.le]
    · nlinarith [norm_fst_le p, norm_nonneg p.1]
    · nlinarith [norm_snd_le p, norm_nonneg p.2]
  · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_lt_iff₀ hl0]
    linarith

end SeibergWitten.FlatRay
