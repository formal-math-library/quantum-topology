/-
Rows of two Koszul factorizations of rank one with the same potential.
-/
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# Rows with the same potential

Write `{a, b}` for the Koszul factorization of rank one of the potential `a b`.  If `b₁` and `b₂`
have no common factor, two pairs of rows `(a₁, a₂; b₁, b₂)` and `(a₁', a₂'; b₁, b₂)` with the
same potential differ by one row operation `(a₁, a₂) ↦ (a₁ - c b₂, a₂ + c b₁)`, for a
homogeneous polynomial `c` (`exists_eq_sub_mul_and_eq_add_mul_of_isRelPrime`).
-/

namespace MatrixFactorization

variable {ι : Type} {a₁ b₁ a₂ b₂ a₁' a₂' : MvPolynomial ι ℚ} {k₁ k₂ : ℤ}

/-- Two pairs of rows with the same second entries `b₁`, `b₂`, without common factor, and the
same potential differ by one row operation: `a₁' = a₁ - c b₂` and
`a₂' = a₂ + c b₁` for a polynomial `c`, homogeneous of degree `k₁ + k₂ - 2 (n + 1)`. -/
theorem exists_eq_sub_mul_and_eq_add_mul_of_isRelPrime (n : ℕ) (ha₁ : HasDegree a₁ k₁)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (ha₁' : HasDegree a₁' k₁) (ha₂' : HasDegree a₂' k₂)
    (hrel : IsRelPrime b₁ b₂) (hw : a₁ * b₁ + a₂ * b₂ = a₁' * b₁ + a₂' * b₂) :
    ∃ c, HasDegree c (k₁ + k₂ - 2 * (n + 1)) ∧ a₁' = a₁ - c * b₂ ∧ a₂' = a₂ + c * b₁ := by
  have key : (a₁ - a₁') * b₁ = (a₂' - a₂) * b₂ := by linear_combination hw
  by_cases hb : b₂ = 0
  · subst hb
    have hu : IsUnit b₁ := isRelPrime_zero_right.1 hrel
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have h0 : a₁ - a₁' = 0 := by
      have h1 : (a₁ - a₁') * b₁ * u = 0 := by rw [key, mul_zero, zero_mul]
      rwa [mul_assoc, hu', mul_one] at h1
    have e : (a₂' - a₂) * u * b₁ = a₂' - a₂ := by rw [mul_assoc, mul_comm u, hu', mul_one]
    refine ⟨(a₂' - a₂) * u, ?_, ?_, ?_⟩
    · exact (HasDegree.of_mul_eq hb₁ hu.ne_zero (ha₂'.sub ha₂) e).congr (by ring)
    · rw [mul_zero, sub_zero]
      exact (sub_eq_zero.1 h0).symm
    · rw [e]
      ring
  · have hdvd : b₂ ∣ a₁ - a₁' :=
      hrel.symm.dvd_of_dvd_mul_right ⟨a₂' - a₂, by rw [key, mul_comm]⟩
    obtain ⟨c, hc⟩ := hdvd
    have e : c * b₂ = a₁ - a₁' := by rw [hc, mul_comm]
    have h2 : c * b₁ = a₂' - a₂ := by
      apply mul_left_cancel₀ hb
      rw [← mul_assoc, ← hc, key, mul_comm]
    refine ⟨c, ?_, ?_, ?_⟩
    · exact (HasDegree.of_mul_eq hb₂ hb (ha₁.sub ha₁') e).congr (by ring)
    · rw [e]
      ring
    · rw [h2]
      ring

end MatrixFactorization
