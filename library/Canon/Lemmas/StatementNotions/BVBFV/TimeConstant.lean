/-
The value at one of the solution of a linear equation in the time.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ValueProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Times

/-!
# Constants of a linear equation in the time

The solution `E` of `dE/dt = -c(t) E` that starts at one is known by `c`, if the series `c(t)` have
no constant terms, and so is its value at time one with the vertex variable at one.

## Main definitions

* `StatementNotions.BVBFV.IsTimeConstant`: the value of the solution.

## Main results

* `StatementNotions.BVBFV.IsTimeConstant.eq`: **there is one value only.**
-/

open scoped Polynomial
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace StatementNotions.BVBFV

/-- The series `w` is the value at time one, with the vertex variable at one, of the solution of
`dE/dt = -c(t) E` that starts at one. -/
def IsTimeConstant (c : ℝ → StateRing) (w : LaurentSeries ℂ) : Prop :=
  ∃ k E : PowerSeries (LaurentPolynomial ℂ)[X],
    (∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k = c t) ∧
    timeDeriv E = -k * E ∧ evalTime 0 E = 1 ∧ Union.SumsTo (evalTime 1 E) w

variable {k : PowerSeries (LaurentPolynomial ℂ)[X]}

/-- A family without constant terms has none. -/
theorem constantCoeff_eq_zero_of_evalTime
    (hk : ∀ r : ℕ, PowerSeries.constantCoeff (evalTime (r : LaurentPolynomial ℂ) k) = 0) :
    PowerSeries.constantCoeff k = 0 := by
  have h0 : PowerSeries.C (PowerSeries.constantCoeff k) = 0 :=
    eq_of_evalTime_eq fun r => PowerSeries.ext fun j => by
      rw [map_zero, map_zero, coeff_evalTime, PowerSeries.coeff_C]
      split
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_evalTime,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hk]
      · exact Polynomial.eval_zero
  simpa using congrArg PowerSeries.constantCoeff h0

/-- **A linear equation without constant term has one solution** with a given start. -/
theorem eq_of_timeDeriv_eq (hk : PowerSeries.constantCoeff k = 0)
    {E E' : PowerSeries (LaurentPolynomial ℂ)[X]} (hE : timeDeriv E = -k * E)
    (hE' : timeDeriv E' = -k * E') (h₀ : evalTime 0 E = evalTime 0 E') : E = E' := by
  have : CharZero (LaurentPolynomial ℂ) :=
    charZero_of_injective_ringHom (algebraMap ℂ _).injective
  have : IsAddTorsionFree (LaurentPolynomial ℂ) := IsAddTorsionFree.of_isDomain_charZero
  refine PowerSeries.ext fun K => ?_
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    have hd : Polynomial.derivative (PowerSeries.coeff K E - PowerSeries.coeff K E') = 0 := by
      rw [map_sub, ← coeff_timeDeriv, ← coeff_timeDeriv, hE, hE', PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, hk, neg_zero, zero_mul,
          zero_mul, sub_zero]
      · rw [ih p.2 (by omega), sub_self]
    have h := congrArg (PowerSeries.coeff K) h₀
    rw [coeff_evalTime, coeff_evalTime] at h
    refine sub_eq_zero.1 ?_
    rw [Polynomial.eq_C_of_derivative_eq_zero hd, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_sub, h, sub_self, map_zero]

variable {c : ℝ → StateRing} {w w' : LaurentSeries ℂ}

/-- **There is one value only.** -/
theorem IsTimeConstant.eq (hc : ∀ t, PowerSeries.constantCoeff (c t) = 0) (h : IsTimeConstant c w)
    (h' : IsTimeConstant c w') : w = w' := by
  obtain ⟨k, E, hk, hE, hE₀, hw⟩ := h
  obtain ⟨k', E', hk', hE', hE₀', hw'⟩ := h'
  have hr : ∀ r : ℕ, (r : LaurentPolynomial ℂ) = algebraMap ℝ (LaurentPolynomial ℂ) r :=
    fun r => (map_natCast _ r).symm
  obtain rfl : k = k' := eq_of_evalTime_eq fun r => by rw [hr, hk, hk']
  obtain rfl : E = E' := eq_of_timeDeriv_eq
    (constantCoeff_eq_zero_of_evalTime fun r => by rw [hr, hk, hc]) hE hE' (hE₀.trans hE₀'.symm)
  ext e
  rw [(hw e).2, (hw' e).2]

end StatementNotions.BVBFV

end
