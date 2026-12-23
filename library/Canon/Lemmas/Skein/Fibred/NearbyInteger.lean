import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The integer nearest to a difference of parameters

* `Skein.Fibred.round_sub_eq_neg`: a parameter within less than `1/2` of `s₀ - k` has `-k` as the
  integer nearest to its difference with `s₀`.
-/

open Set Function

noncomputable section

namespace Skein.Fibred

/-- A parameter within less than `1/2` of `s₀ - k` has `-k` as the integer nearest to its
difference with `s₀`. -/
theorem round_sub_eq_neg {s s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2) {k : ℤ} (hk : |s + k - s₀| < ρ) :
    round (s - s₀) = -k := by
  have h0 : round (s + k - s₀) = 0 := by
    rw [round_eq_zero_iff]
    have := abs_lt.1 hk
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h1 : s - s₀ = s + k - s₀ - k := by ring
  rw [h1, round_sub_intCast, h0, zero_sub]

end Skein.Fibred
