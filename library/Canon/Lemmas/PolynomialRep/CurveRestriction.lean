/-
Restriction of polynomial functions to rational curves.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Restriction of polynomial functions to curves

* `MvPolynomial.exists_eval_polynomial_curve`: on a polynomial curve a polynomial function is
  polynomial in the parameter.
* `MvPolynomial.exists_pow_mul_eval_eq`: on a curve whose coordinates are of the form polynomial
  over parameter, it is polynomial up to a power of the parameter.
-/

namespace MvPolynomial

variable {k σ : Type*} [CommRing k]

/-- On a polynomial curve a polynomial function is polynomial in the parameter. -/
theorem exists_eval_polynomial_curve (g : k → σ → k)
    (h : ∀ a, ∃ L : Polynomial k, ∀ c, g c a = L.eval c) (P : MvPolynomial σ k) :
    ∃ Q : Polynomial k, ∀ c, eval (g c) P = Q.eval c := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun c => by simp⟩
  | add P P' hP hP' =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨Q', hQ'⟩ := hP'
    exact ⟨Q + Q', fun c => by rw [map_add, hQ, hQ', Polynomial.eval_add]⟩
  | mul_X P a hP =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨L, hL⟩ := h a
    exact ⟨Q * L, fun c => by rw [map_mul, eval_X, hQ, hL, Polynomial.eval_mul]⟩

/-- On a curve over the units whose coordinates become polynomial after multiplication with the
parameter, a polynomial function is polynomial up to a power of the parameter. -/
theorem exists_pow_mul_eval_eq (g : kˣ → σ → k)
    (h : ∀ a, ∃ L : Polynomial k, ∀ z : kˣ, (z : k) * g z a = L.eval (z : k))
    (P : MvPolynomial σ k) :
    ∃ (K : ℕ) (Q : Polynomial k), ∀ z : kˣ, (z : k) ^ K * eval (g z) P = Q.eval (z : k) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, fun z => by simp⟩
  | add P P' hP hP' =>
    obtain ⟨K, Q, hQ⟩ := hP
    obtain ⟨K', Q', hQ'⟩ := hP'
    refine ⟨K + K', Polynomial.X ^ K' * Q + Polynomial.X ^ K * Q', fun z => ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, ← hQ z, ← hQ' z]
    ring
  | mul_X P a hP =>
    obtain ⟨K, Q, hQ⟩ := hP
    obtain ⟨L, hL⟩ := h a
    refine ⟨K + 1, Q * L, fun z => ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← hQ z, ← hL z, pow_succ]
    ring

end MvPolynomial
