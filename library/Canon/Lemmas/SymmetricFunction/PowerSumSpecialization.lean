/-
The specialisation by power sums takes the given values.
-/
import Canon.SymmetricFunction.PowerSumSpecialization

/-!
# Values of the specialisation by power sums

## Main results

* `SymmetricFunction.specializePowerSum_apply_powerSum`: `p_k` goes to the given value.
-/

namespace SymmetricFunction

open MvPolynomial Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The specialisation by power sums sends `p_(k+1)` to the given value. -/
theorem specializePowerSum_apply_powerSum (p : ℕ → K) (k : ℕ) :
    specializePowerSum p (powerSum ℚ (k + 1)) = p (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hc : ∀ j : ℕ, specializePowerSum p (complete ℚ (j : ℤ)) = completeOfPowerSum p j := by
      intro j
      cases j with
      | zero => simp [complete, completeOfPowerSum]
      | succ j =>
        rw [complete, if_neg (by omega), if_neg (by omega), specializePowerSum, aeval_X]
        congr 1
    have hsum : ∀ i : Fin k,
        specializePowerSum p (powerSum ℚ ((i : ℕ) + 1) * complete ℚ ((k : ℤ) - (i : ℕ))) =
          p ((i : ℕ) + 1) * completeOfPowerSum p (k - i) := fun i => by
      rw [map_mul, ih i i.2, show (k : ℤ) - (i : ℕ) = ((k - i : ℕ) : ℤ) by omega, hc]
    rw [powerSum, map_sub, map_sum, Finset.sum_congr rfl fun i _ => hsum i, map_mul, map_natCast,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hc, completeOfPowerSum,
      Fin.sum_univ_castSucc, ← map_natCast (algebraMap ℚ K), ← Algebra.smul_def, smul_smul]
    have h1 : ((k + 1 : ℕ) : ℚ) * ((k : ℚ) + 1)⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    rw [h1, one_smul]
    simp [completeOfPowerSum]

end SymmetricFunction
