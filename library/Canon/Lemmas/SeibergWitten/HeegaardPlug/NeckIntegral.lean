/-
The integral of the height of the strips behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of the height

The height of the strips behind the pages decreases exponentially until the neck, where it is
constant. So its integral from a time to the end of the neck is at most a multiple of the height at
this time, and of the size of the handle.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_integral_neckHeight_le`
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The stretch is bounded below. -/
private theorem exists_le_stretch (H : Handle w d) : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ H.stretch t := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := d) (b := d + 1)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) H.contDiff_stretch.continuous.continuousOn
  refine ⟨min 1 (H.stretch x), lt_min one_pos (H.stretch_pos x), fun t => ?_⟩
  rcases le_total t d with h | h
  · exact (min_le_left _ _).trans (H.stretch_eq_one t h).ge
  refine (min_le_right _ _).trans ?_
  rcases le_total t (d + 1) with h1 | h1
  · exact hx ⟨h, h1⟩
  · rw [H.stretch_eq_exp h1]
    exact (hx ⟨by linarith, le_rfl⟩).trans (le_mul_of_one_le_right (H.stretch_pos _).le
      (Real.one_le_exp (by linarith)))

/-- The integral of the square of the stretch. -/
private theorem exists_integral_stretch_le (H : Handle w d) (hd : 0 < d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ r, 0 ≤ r → ∫ t in (0 : ℝ)..r, H.stretch t ^ 2 ≤ K * H.stretch r ^ 2 := by
  obtain ⟨m, hm, h1⟩ := exists_le_stretch H
  obtain ⟨M, hM⟩ := H.exists_stretch_le (d + 1)
  have hc : Continuous fun t => H.stretch t ^ 2 := H.contDiff_stretch.continuous.pow 2
  have h2 (r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d + 1) :
      ∫ t in (0 : ℝ)..r, H.stretch t ^ 2 ≤ (d + 1) * M ^ 2 := by
    refine (intervalIntegral.integral_mono_on hr (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) fun t ht =>
        pow_le_pow_left₀ (H.stretch_pos t).le (hM t (ht.2.trans hrd)) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right hrd (sq_nonneg M)
  have h3 (r : ℝ) : (d + 1) * M ^ 2 ≤ (d + 1) * M ^ 2 / m ^ 2 * H.stretch r ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (h1 r) 2) (by positivity)
  refine ⟨(d + 1) * M ^ 2 / m ^ 2 + 1, by positivity, fun r hr => ?_⟩
  rw [add_mul, one_mul]
  rcases le_total r (d + 1) with h | h
  · exact ((h2 r hr h).trans (h3 r)).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (d + 1))
    (hc.intervalIntegrable (d + 1) r)]
  refine add_le_add ((h2 _ (by linarith) le_rfl).trans (h3 r)) ?_
  have h4 (t : ℝ) (ht : t ∈ uIcc (d + 1) r) :
      HasDerivAt (fun t => H.stretch t ^ 2 / 2) (H.stretch t ^ 2) t := by
    rw [uIcc_of_le h] at ht
    have h5 := (((H.contDiff_stretch.differentiable (by simp) t).hasDerivAt).pow 2).div_const 2
    refine h5.congr_deriv ?_
    rw [H.deriv_stretch t ht.1]
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4 (hc.intervalIntegrable _ _)]
  linarith [sq_nonneg (H.stretch r), sq_nonneg (H.stretch (d + 1))]

/-- **The integral of the height** to the end of the neck. -/
theorem Handle.exists_integral_neckHeight_le (H : Handle w d) (hd : 0 < d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ μ D t : ℝ, 0 < μ → t ≤ D →
      ∫ u in t..D, neckHeight H.stretch μ D u ≤ K * μ * neckHeight H.stretch μ D t := by
  obtain ⟨K, hK, h1⟩ := exists_integral_stretch_le H hd
  refine ⟨K, hK, fun μ D t hμ ht => ?_⟩
  have h2 : ∫ u in t..D, H.stretch ((D - u) / μ) ^ 2 =
      μ * ∫ r in (0 : ℝ)..(D - t) / μ, H.stretch r ^ 2 := by
    have h3 := intervalIntegral.integral_comp_sub_div (a := t) (b := D)
      (fun r => H.stretch r ^ 2) hμ.ne' (D / μ)
    rw [sub_self, ← sub_div, smul_eq_mul] at h3
    simpa only [sub_div] using h3
  simp only [neckHeight]
  rw [intervalIntegral.integral_const_mul, h2]
  have h3 := h1 ((D - t) / μ) (div_nonneg (by linarith) hμ.le)
  calc μ ^ 2 * (μ * ∫ r in (0 : ℝ)..(D - t) / μ, H.stretch r ^ 2)
      ≤ μ ^ 2 * (μ * (K * H.stretch ((D - t) / μ) ^ 2)) := by gcongr
    _ = K * μ * (μ ^ 2 * H.stretch ((D - t) / μ) ^ 2) := by ring

end SeibergWitten.HeegaardPlug
