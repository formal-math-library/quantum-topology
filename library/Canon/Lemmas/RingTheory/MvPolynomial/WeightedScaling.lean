import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted homogeneous polynomials and scalings

Over an infinite field a polynomial is weighted homogeneous if scalings of the variables by the
weights multiply its values by a power.

## Main results

* `MvPolynomial.isWeightedHomogeneous_of_eval`
-/

namespace MvPolynomial

variable {k σ : Type*} [Field k] (w : σ → ℕ)

/-- The coefficients of a polynomial with scaled variables. -/
theorem coeff_aeval_C_mul_X (c : k) (p : MvPolynomial σ k) (d : σ →₀ ℕ) :
    coeff d (aeval (fun v => C (c ^ w v) * X v : σ → MvPolynomial σ k) p) =
      c ^ Finsupp.weight w d * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    have h : e.prod (fun v n => (C (c ^ w v) * X v : MvPolynomial σ k) ^ n) =
        monomial e (c ^ Finsupp.weight w e) := by
      rw [monomial_eq, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, map_prod,
        Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => by
        rw [mul_pow, ← C_pow, ← pow_mul, smul_eq_mul, mul_comm (w v)]
    rw [aeval_monomial, h, algebraMap_eq, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with hd
    · rw [hd, mul_comm]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

variable {w}

/-- **Scalings detect weighted homogeneous polynomials.** -/
theorem isWeightedHomogeneous_of_eval [Infinite k] {p : MvPolynomial σ k} {m : ℕ}
    (h : ∀ c : k, c ≠ 0 → ∀ a : σ → k, eval (fun v => c ^ w v * a v) p = c ^ m * eval a p) :
    IsWeightedHomogeneous w p m := by
  intro d hd
  have key (c : k) (hc : c ≠ 0) : c ^ Finsupp.weight w d = c ^ m := by
    have h' : aeval (fun v => C (c ^ w v) * X v : σ → MvPolynomial σ k) p = C (c ^ m) * p :=
      funext fun a => by
        rw [map_mul, eval_C, ← h c hc a, aeval_def, algebraMap_eq, eval_eval₂,
          show (eval a).comp C = RingHom.id k from RingHom.ext fun r => eval_C r, eval₂_id]
        simp
    have := congrArg (coeff d) h'
    rw [coeff_aeval_C_mul_X, coeff_C_mul] at this
    exact mul_right_cancel₀ hd this
  have e : (Polynomial.X ^ (Finsupp.weight w d + 1) : Polynomial k) = Polynomial.X ^ (m + 1) :=
    Polynomial.funext fun c => by
      obtain rfl | hc := eq_or_ne c 0
      · simp
      · simp [pow_succ, key c hc]
  simpa using congrArg Polynomial.natDegree e

end MvPolynomial
