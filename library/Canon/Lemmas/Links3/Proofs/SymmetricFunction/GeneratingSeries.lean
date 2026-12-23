/-
The series of complete functions and of power sums as specialisations of the official series.
-/
import Canon.Lemmas.SymmetricFunction.Exponential
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Published3.SymmetricFunction.GeneratingSeries

/-!
# The generating series at given values of the power sums

The official series `H(t)` and `P(t)` have symmetric functions as coefficients.  In the proofs there
are also the series of the values of these functions, for a sequence `p` of values of the power
sums in an algebra over the rational numbers.

## Main results

In the namespace `Published3.Links.GeneratingSeries`:

* `completeSeries_eq_map` and `powerSumSeries_eq_map`: the series of the values arise from the
  official ones by the specialisation `p_k ↦ p k`.
* `completeSeries_powerSum` and `powerSumSeries_powerSum`: at the power sums themselves they are the
  official ones.
-/

noncomputable section

open PowerSeries SymmetricFunction

namespace Published3.Links.GeneratingSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The specialisation `p_k ↦ p k` takes `h_k` to the value that Newton's recursion gives. -/
theorem specializePowerSum_complete (p : ℕ → K) (k : ℕ) :
    specializePowerSum p (complete ℚ (k : ℤ)) = completeOfPowerSum p k := by
  cases k with
  | zero => simp [complete, completeOfPowerSum]
  | succ k => rw [complete_succ, specializePowerSum, MvPolynomial.aeval_X]

/-- **The series of the complete functions.**  For values `p` of the power sums it is the official
series `H(t)`, specialised by `p_k ↦ p k`. -/
theorem completeSeries_eq_map (p : ℕ → K) :
    completeSeries p =
      PowerSeries.map (specializePowerSum p).toRingHom (completeSymmetricSeries ℚ) := by
  ext k
  rw [coeff_map, completeSeries, completeSymmetricSeries, coeff_mk, coeff_mk]
  exact (specializePowerSum_complete p k).symm

/-- **The series of the power sums.**  For values `p` of the power sums it is the official series
`P(t)`, specialised by `p_k ↦ p k`. -/
theorem powerSumSeries_eq_map (p : ℕ → K) :
    powerSumSeries p =
      PowerSeries.map (specializePowerSum p).toRingHom (powerSumSymmetricSeries ℚ) := by
  ext k
  rw [coeff_map, powerSumSeries, powerSumSymmetricSeries, coeff_mk, coeff_mk]
  exact (specializePowerSum_apply_powerSum p k).symm

/-- With the power sums as their own values the first series is the official `H(t)`. -/
theorem completeSeries_powerSum : completeSeries (powerSum ℚ) = completeSymmetricSeries ℚ := by
  ext1 k
  rw [completeSeries, completeSymmetricSeries, coeff_mk, coeff_mk, completeOfPowerSum_powerSum]

/-- With the power sums as their own values the second series is the official `P(t)`. -/
theorem powerSumSeries_powerSum : powerSumSeries (powerSum ℚ) = powerSumSymmetricSeries ℚ :=
  rfl

end Published3.Links.GeneratingSeries
