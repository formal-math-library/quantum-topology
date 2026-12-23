/-
Integrals over the moduli space of elliptic curves.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus

/-!
# Integrals over the moduli space of elliptic curves

The classes `ψ` and `λ_1` on `M̄_(1,1)` both have the integral `1 / 24`.

## Main results

* `StatementNotions.GromovWitten.hodgeIntegral_one_singleton`: the integrals with the class
  `w - λ_1`.
* `StatementNotions.GromovWitten.hodgeIntegral_one_prod_dualHodgePolynomial`: those with three such
  classes.
-/

noncomputable section

open Finset GromovWitten MvPolynomial

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The integrals of `(w - λ_1) ψ ^ k λ_1 ^ l` over `M̄_(1,1)`. -/
theorem hodgeIntegral_one_singleton (w : K) (k l : ℕ) :
    hodgeIntegral 1 {k} (dualHodgePolynomial 1 w * X 1 ^ l) =
      if k + l = 0 then -1 / 24 else if k + l = 1 then w / 24 else 0 := by
  have hχ : hodgeCharNumber 1 {0} {0} = 1 / 24 := by decide +kernel
  have h1 : ∀ k l : ℕ, hodgeIntegral 1 {k} (X 1 ^ l : MvPolynomial ℕ K) =
      if k + l = 1 then 1 / 24 else 0 := fun k l => by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 ∨ k = 0 ∧ l = 1 := by omega
      · rw [pow_zero, hodgeIntegral_one, psiIntegral_eq_psiNumber, psiNumber_one_one]
        simp
      · have h2 : MvPolynomial.map (algebraMap ℚ K) (chernClassPolynomial 1) = X 0 * 1 := by
          simp [chernClassPolynomial]
        rw [pow_one, hodgeIntegral_X_eq_hodgeNumber, hodgeNumber_eq_evalMonomials, eval₂_X, h2,
          evalMonomials_X_mul, evalMonomials_one]
        simpa using congrArg (algebraMap ℚ K) hχ
    · exact hodgeIntegral_eq_zero 1 {k} ((isWeightedHomogeneous_X K (id : ℕ → ℕ) 1).pow l)
        (by simpa using fun h' => h (by omega))
  rw [dualHodgePolynomial, sum_range_succ, sum_range_one, add_mul, hodgeIntegral_add, mul_assoc,
    mul_assoc, hodgeIntegral_C_mul, hodgeIntegral_C_mul, hodgeIntegral_X_zero_mul, ← pow_succ', h1,
    h1]
  split_ifs <;> first | omega | ring_nf

/-- The integrals of `(x - λ_1) (y - λ_1) (w - λ_1) ψ ^ k` over `M̄_(1,1)`. -/
theorem hodgeIntegral_one_prod_dualHodgePolynomial (w : Fin 3 → K) (k : ℕ) :
    hodgeIntegral 1 {k} (∏ i, dualHodgePolynomial 1 (w i)) =
      if k = 0 then -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) / 24
      else if k = 1 then w 0 * w 1 * w 2 / 24 else 0 := by
  have h : ∏ i, dualHodgePolynomial 1 (w i) =
      C (w 1 * w 2) * (X 0 * (X 0 * (dualHodgePolynomial 1 (w 0) * X 1 ^ 0))) +
        (C (-(w 1 + w 2)) * (X 0 * (dualHodgePolynomial 1 (w 0) * X 1 ^ 1)) +
          dualHodgePolynomial 1 (w 0) * X 1 ^ 2) := by
    simp only [Fin.prod_univ_three, dualHodgePolynomial, sum_range_succ, range_zero, sum_empty,
      zero_add, map_mul, map_neg, map_add, map_one, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self]
    ring
  rw [h, hodgeIntegral_add, hodgeIntegral_add, hodgeIntegral_C_mul, hodgeIntegral_C_mul]
  rw [hodgeIntegral_X_zero_mul, hodgeIntegral_X_zero_mul, hodgeIntegral_X_zero_mul,
    hodgeIntegral_one_singleton, hodgeIntegral_one_singleton, hodgeIntegral_one_singleton]
  rcases k with - | - | k
  · norm_num
    ring
  · norm_num
    ring
  · simp

end StatementNotions.GromovWitten
