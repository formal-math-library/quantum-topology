import Canon.Lemmas.PowerSeries.LogOf

/-!
# The coefficients of the logarithm of a rational power series

`PowerSeries.coeff_logOf` writes the coefficients of Mathlib's logarithm `PowerSeries.logOf f`
of a power series `f` with constant term `1` as finite sums over the powers `(f - 1) ^ k` with
`1 ≤ k ≤ m`. This file restates it for rational series with the sum over `j < m`, where
`k = j + 1`: the form in which `PowerSeries.formalLog` is defined.
-/

namespace PowerSeries

/-- The coefficients of the logarithm of a rational power series `f` with constant term `1`:
the coefficient of `X ^ m` is the sum over `j < m` of `(-1) ^ j / (j + 1)` times the
coefficient of `X ^ m` in `(f - 1) ^ (j + 1)`. -/
theorem coeff_logOf_eq_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) (m : ℕ) :
    coeff m (logOf f) =
      ∑ j ∈ Finset.range m, ((-1) ^ j / (j + 1) : ℚ) * coeff m ((f - 1) ^ (j + 1)) := by
  rw [coeff_logOf hf, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j, Algebra.algebraMap_self, RingHom.id_apply, pow_succ, pow_succ]
  push_cast
  ring

end PowerSeries
