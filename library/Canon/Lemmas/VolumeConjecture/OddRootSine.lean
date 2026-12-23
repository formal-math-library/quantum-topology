import Canon.Lemmas.VolumeConjecture.LogDivNat
import Canon.Lemmas.VolumeConjecture.OddRootFactorial

/-!
# Sines at roots of unity of odd order

* `VolumeConjecture.sin_natCast_mul_two_pi_div_ne_zero`: the sine of `2πj/r` is not zero.
* `VolumeConjecture.tendsto_log_two_mul_add_one_div`: `log (2m + 1) / (2m + 1)` tends to `0`.
-/

open Real Filter Topology

namespace VolumeConjecture

/-- For odd `r` and `0 < j < r` the sine of `2πj/r` is not zero. -/
theorem sin_natCast_mul_two_pi_div_ne_zero {r j : ℕ} (hr : Odd r) (hj : 0 < j) (hjr : j < r) :
    sin ((j : ℝ) * (2 * π / r)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h2 : ((n * r : ℤ) : ℝ) = ((2 * j : ℕ) : ℤ) := by
    push_cast
    field_simp at hn
    linarith
  have h3 : n * (r : ℤ) = 2 * (j : ℤ) := by exact_mod_cast h2
  obtain ⟨m, rfl⟩ := hr
  have hn1 : n = 1 := by
    have a : 0 < n := by
      rcases lt_or_ge 0 n with hn0 | hn0
      · exact hn0
      · push_cast at h3; nlinarith
    have b : n < 2 := by push_cast at h3; nlinarith
    omega
  subst hn1
  push_cast at h3
  omega

/-- `log (2m + 1) / (2m + 1)` tends to `0`. -/
theorem tendsto_log_two_mul_add_one_div :
    Tendsto (fun m : ℕ => log ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_log_natCast_div_natCast.comp
    (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)

end VolumeConjecture
