import Canon.Lemmas.VolumeConjecture.FigureEightStructure
import Canon.Lemmas.VolumeConjecture.LogDivNat
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the largest partial product to Habiro's sum

For `|a - 1| ≤ 1/10` Habiro's sum `S_N` for the figure-eight knot at `q = exp (2πi a / N)` lies
between `|P_N| - 2` and `N max (1, |P_N|)` in absolute value, where `P_N` is its largest partial
product.  Hence, as soon as `(πa / N) log |P_N|` has a positive limit, the sum is eventually
non-zero and `(πa / N) log |S_N|` has the same limit.

## Main results

* `VolumeConjecture.figureEightSum_growth`: the statement above.
-/

open Real Filter Topology

namespace VolumeConjecture

/-- If `(πa / N) log |P_N|` has a positive limit `L`, where `P_N` is the largest partial product
of Habiro's sum `S_N` for the figure-eight knot at `q = exp (2πi a / N)`, `|a - 1| ≤ 1/10`, then
`S_N ≠ 0` for all large `N` and `(πa / N) log |S_N|` tends to `L` as well. -/
theorem figureEightSum_growth {a L : ℝ} (ha : |a - 1| ≤ 1 / 10) (hL : 0 < L)
    (hP : Tendsto (fun N : ℕ => π * a / N * log |figureEightProd a N (figureEightIndex a N)|)
      atTop (𝓝 L)) :
    (∀ᶠ N : ℕ in atTop, figureEightSum a N ≠ 0) ∧
      Tendsto (fun N : ℕ => π * a / N * log |figureEightSum a N|) atTop (𝓝 L) := by
  have ha0 : 0 < a := by
    have := (abs_le.1 ha).1
    linarith
  have hpa : 0 < π * a := mul_pos pi_pos ha0
  -- the logarithm of the largest partial product tends to infinity
  have hlogP : Tendsto (fun N : ℕ => log |figureEightProd a N (figureEightIndex a N)|)
      atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) / (π * a)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hpa
    refine (h1.atTop_mul_pos hL hP).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
  have hbig : ∀ᶠ N : ℕ in atTop, 4 ≤ |figureEightProd a N (figureEightIndex a N)| := by
    filter_upwards [hlogP.eventually_ge_atTop (log 4)] with N hN
    by_contra hlt
    rw [not_le] at hlt
    have h4 : 0 < log 4 := log_pos (by norm_num)
    rcases (abs_nonneg (figureEightProd a N (figureEightIndex a N))).eq_or_lt with h0 | h0
    · rw [← h0, log_zero] at hN
      linarith
    · have := log_lt_log h0 hlt
      linarith
  -- the two-sided comparison of the sum with the largest partial product
  have hcmp : ∀ᶠ N : ℕ in atTop, figureEightSum a N ≠ 0 ∧
      π * a / N * log |figureEightProd a N (figureEightIndex a N)| - π * a / N * log 2 ≤
        π * a / N * log |figureEightSum a N| ∧
      π * a / N * log |figureEightSum a N| ≤
        π * a / N * log |figureEightProd a N (figureEightIndex a N)| +
          π * a * (log (N : ℝ) / N) := by
    filter_upwards [eventually_ge_atTop 27, hbig] with N hN hP4
    obtain ⟨hlo, hhi⟩ := figureEightSum_bounds ha hN
    set P := figureEightProd a N (figureEightIndex a N) with hPdef
    set S := figureEightSum a N with hSdef
    have hNpos : (0 : ℝ) < N := by
      have : (27 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hPpos : 0 < |P| := by linarith
    have hS1 : |P| / 2 ≤ |S| := by linarith
    have hS2 : |S| ≤ N * |P| := by
      rwa [max_eq_right (by linarith : (1 : ℝ) ≤ |P|)] at hhi
    have hSpos : 0 < |S| := by linarith
    have hη : 0 < π * a / N := div_pos hpa hNpos
    have hl1 : log |P| - log 2 ≤ log |S| := by
      rw [← log_div hPpos.ne' two_ne_zero]
      exact log_le_log (by positivity) hS1
    have hl2 : log |S| ≤ log N + log |P| := by
      rw [← log_mul hNpos.ne' hPpos.ne']
      exact log_le_log hSpos hS2
    refine ⟨abs_pos.1 hSpos, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hl1 hη.le
      linarith
    · have := mul_le_mul_of_nonneg_left hl2 hη.le
      have e : π * a / N * (log N + log |P|) =
          π * a / N * log |P| + π * a * (log (N : ℝ) / N) := by ring
      linarith
  refine ⟨hcmp.mono fun N h => h.1, ?_⟩
  have hη0 : Tendsto (fun N : ℕ => π * a / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (π * a)
  have hlo : Tendsto (fun N : ℕ =>
      π * a / N * log |figureEightProd a N (figureEightIndex a N)| - π * a / N * log 2)
      atTop (𝓝 L) := by
    simpa using hP.sub (hη0.mul_const (log 2))
  have hhi : Tendsto (fun N : ℕ =>
      π * a / N * log |figureEightProd a N (figureEightIndex a N)| +
        π * a * (log (N : ℝ) / N)) atTop (𝓝 L) := by
    simpa using hP.add (tendsto_log_natCast_div_natCast.const_mul (π * a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hcmp.mono fun N h => h.2.1)
    (hcmp.mono fun N h => h.2.2)

end VolumeConjecture
