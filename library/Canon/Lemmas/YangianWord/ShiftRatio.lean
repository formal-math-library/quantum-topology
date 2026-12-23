/-
Uniqueness of a monic polynomial with a given ratio `P (u + d) / P u`.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Ratios of a polynomial and its translate

In characteristic zero a monic polynomial `P` is determined by the ratio `P (u + d) / P u` for
`d ≠ 0`: two such polynomials are proportional on a translate of the natural numbers.

## Main declarations

* `YangianWord.monic_eq_of_comp_mul_eq`: the polynomial statement.
* `YangianWord.monic_eq_of_series`: the same for the expansion at infinity.
-/

noncomputable section

open Polynomial

namespace YangianWord

variable {K : Type*} [Field K] [CharZero K] {d : K} {P Q : K[X]}

/-- Two monic polynomials with the same ratio to their translates are equal. -/
theorem monic_eq_of_comp_mul_eq (hd : d ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : P.comp (X + C d) * Q = Q.comp (X + C d) * P) : P = Q := by
  obtain ⟨x, hx⟩ : ∃ x, ∀ n : ℕ, Q.eval (x + n * d) ≠ 0 := by
    have hinj : Function.Injective fun n : ℕ => (n : K) * d := fun m n hmn => by
      simpa [hd] using hmn
    obtain ⟨M, hM⟩ := (Set.Finite.preimage hinj.injOn
      (finite_setOfPred_isRoot hQ.ne_zero)).bddAbove
    refine ⟨(M + 1 : ℕ) * d, fun n hn => ?_⟩
    have := hM (show M + 1 + n ∈ _ ⁻¹' {y | Q.IsRoot y} from
      show Q.eval ((M + 1 + n : ℕ) * d) = 0 by
        rw [← hn]; congr 1; push_cast; ring)
    omega
  have hn : ∀ n : ℕ, P.eval (x + n * d) * Q.eval x = Q.eval (x + n * d) * P.eval x := by
    intro n
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have h' := congrArg (eval (x + n * d)) h
      simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C] at h'
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact mul_right_cancel₀ (hx n)
        (by linear_combination Q.eval x * h' + Q.eval (x + n * d + d) * ih)
  have hx0 : Q.eval x ≠ 0 := by simpa using hx 0
  have heq : C (Q.eval x) * P = C (P.eval x) * Q := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun n : ℕ => x + n * d) fun m n hmn => ?_))
    · rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, eval_mul, eval_C]
      linear_combination hn n
    · simpa [hd] using hmn
  have hc := congrArg leadingCoeff heq
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C, hP.leadingCoeff,
    hQ.leadingCoeff, mul_one, mul_one] at hc
  rw [← hc] at heq
  exact mul_left_cancel₀ (C_ne_zero.2 hx0) heq

/-- Two monic polynomials whose ratios to their translates have the same expansion are equal. -/
theorem monic_eq_of_series (hd : d ≠ 0) (hP : P.Monic) (hQ : Q.Monic) {S : PowerSeries K}
    (h : S * (P.reverse : PowerSeries K) = ((P.comp (X + C d)).reverse : PowerSeries K))
    (h' : S * (Q.reverse : PowerSeries K) = ((Q.comp (X + C d)).reverse : PowerSeries K)) :
    P = Q := by
  refine monic_eq_of_comp_mul_eq hd hP hQ ?_
  have hr : (P.comp (X + C d)).reverse * Q.reverse = (Q.comp (X + C d)).reverse * P.reverse := by
    apply Polynomial.coe_inj.1
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h']
    ring
  rw [← reverse_mul_of_domain, ← reverse_mul_of_domain] at hr
  have hdeg : ∀ R : K[X], R.Monic → (R.comp (X + C d)).natDegree = R.natDegree := fun R _ => by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hn : (P.comp (X + C d) * Q).natDegree = (Q.comp (X + C d) * P).natDegree := by
    rw [(hP.comp_X_add_C d).natDegree_mul hQ, (hQ.comp_X_add_C d).natDegree_mul hP, hdeg P hP,
      hdeg Q hQ, add_comm]
  unfold reverse at hr
  rw [hn] at hr
  have h2 := congrArg (reflect (Q.comp (X + C d) * P).natDegree) hr
  rwa [reflect_reflect, reflect_reflect] at h2

end YangianWord
