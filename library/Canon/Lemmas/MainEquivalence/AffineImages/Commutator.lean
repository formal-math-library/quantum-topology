import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel

/-!
# Polynomials in an element with commutator one

Let `D → B` be a map of rings and `s`, `u` elements of `B` with `u * s = s * u + 1`, where `u`
commutes with `D`.  The commutator with `u` is the derivative of polynomials in `s`, so `s` is
transcendental over `D` in characteristic zero.

## Main results

* `Polynomial.mul_eval₂_of_commutator`: the commutator is the derivative.
* `Polynomial.eval₂_injective_of_commutator`: evaluation at `s` is injective.
-/

namespace Polynomial

variable {D B : Type*} [Ring D] [Ring B] (f : D →+* B) {s u : B}

/-- The commutator with `u` is the derivative of polynomials in `s`. -/
theorem mul_eval₂_of_commutator (hu : ∀ d, Commute u (f d)) (hs : u * s = s * u + 1) (p : D[X]) :
    u * eval₂ f s p = eval₂ f s p * u + eval₂ f s (derivative p) := by
  have h (n : ℕ) : u * s ^ n = s ^ n * u + n * s ^ (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : s * (n * s ^ (n - 1)) = n * s ^ n := by
        rcases n with _ | n
        · simp
        · rw [← mul_assoc, ← (Nat.cast_commute (n + 1) s).eq, mul_assoc, ← pow_succ']
          rfl
      rw [pow_succ', ← mul_assoc, hs, add_mul, mul_assoc, ih, mul_add, hn, one_mul, mul_assoc,
        Nat.cast_succ, add_mul, one_mul, add_assoc]
      rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, mul_add, hp, hq, add_mul, derivative_add, eval₂_add]
    abel
  | monomial n d =>
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial, ← mul_assoc, (hu d).eq, mul_assoc, h,
      mul_add, map_mul, map_natCast, mul_assoc, mul_assoc]

/-- **Evaluation at an element with commutator one is injective** in characteristic zero. -/
theorem eval₂_injective_of_commutator [IsAddTorsionFree D] (hf : Function.Injective f)
    (hu : ∀ d, Commute u (f d)) (hs : u * s = s * u + 1) : Function.Injective (eval₂ f s) := by
  have key (n : ℕ) (p : D[X]) (hn : p.natDegree ≤ n) (hp : eval₂ f s p = 0) : p = 0 := by
    induction n generalizing p with
    | zero =>
      rw [eq_C_of_natDegree_le_zero hn, eval₂_C] at hp
      rw [eq_C_of_natDegree_le_zero hn, (map_eq_zero_iff f hf).1 hp, C_0]
    | succ n ih =>
      have h : derivative p = 0 := by
        refine ih _ ((natDegree_derivative_le p).trans (Nat.sub_le_of_le_add hn)) ?_
        have h := mul_eval₂_of_commutator f hu hs p
        rwa [hp, mul_zero, zero_mul, zero_add, eq_comm] at h
      exact ih p ((derivative_eq_zero.1 h).le.trans n.zero_le) hp
  intro p q hpq
  refine sub_eq_zero.1 (key _ (p - q) le_rfl ?_)
  rw [eval₂_sub, hpq, sub_self]

end Polynomial
