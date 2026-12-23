import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.PowerSeries.LogOfCoeff

/-!
# The logarithm of a rational power series, taken in a graded completion

The ring `ℚ⟦X⟧` of rational power series is the graded completion of `ℚ` along the family of
the powers of the unit ideal: every piece is all of `ℚ`, so every power series belongs to it.
In this completion `GradedCompletion.log` is the usual logarithm of a power series with
constant coefficient `1`, the one that Mathlib calls `PowerSeries.logOf`.
-/

namespace GradedCompletion

open PowerSeries

/-- Every rational power series lies in the graded completion of `ℚ` along the powers of the
unit ideal. -/
theorem mem_top_pow (f : PowerSeries ℚ) :
    f ∈ GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i := by
  intro d
  have h : (⊤ : Submodule ℚ ℚ) ^ d = ⊤ := by
    rw [← Ideal.one_eq_top, one_pow]
  show coeff d f ∈ (⊤ : Submodule ℚ ℚ) ^ d
  rw [h]
  exact Submodule.mem_top

/-- In the ring of rational power series, seen as the graded completion of `ℚ` along the powers
of the unit ideal, the logarithm of a series with constant coefficient `1` is Mathlib's
logarithm of that power series. -/
theorem coe_log_eq_logOf (g : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i)
    (hg : constantCoeff (g : PowerSeries ℚ) = 1) :
    ((log g : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) : PowerSeries ℚ) =
      logOf (g : PowerSeries ℚ) := by
  ext m
  rw [coeff_logOf_eq_sum hg]
  simp [GradedCompletion.log, coeff_mk]

end GradedCompletion
