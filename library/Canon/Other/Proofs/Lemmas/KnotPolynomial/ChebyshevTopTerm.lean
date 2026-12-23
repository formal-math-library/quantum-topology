import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentTopTerm
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Extreme terms of Chebyshev combinations

The polynomials `S n` of `Polynomial.Chebyshev` are monic of degree `n`, so a combination with
their coefficients keeps the extreme term of its top summand when that summand dominates.
-/

open LaurentPolynomial Finset

namespace Canon

open Polynomial in
theorem chebyshevS_monic_and_natDegree (R : Type*) [CommRing R] [Nontrivial R] : ∀ n : ℕ,
    (Chebyshev.S R n).Monic ∧ (Chebyshev.S R n).natDegree = n
  | 0 => by simp
  | 1 => by simp [monic_X]
  | n + 2 => by
    obtain ⟨hm, hd⟩ := chebyshevS_monic_and_natDegree R (n + 1)
    obtain ⟨hm', hd'⟩ := chebyshevS_monic_and_natDegree R n
    push_cast at hm hd
    have hX : ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).Monic := monic_X.mul hm
    have hdX : ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd]; omega
    have hlt : (Chebyshev.S R (n : ℤ)).degree <
        ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).degree := by
      rw [degree_eq_natDegree hX.ne_zero, degree_eq_natDegree hm'.ne_zero, hdX, hd']
      exact_mod_cast (by omega : n < n + 2)
    push_cast
    rw [Chebyshev.S_add_two]
    exact ⟨hX.sub_of_left hlt,
      by rw [← hdX]; exact natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)⟩

/-- A Chebyshev combination keeps the extreme term of its top summand. -/
theorem hasTopTerm_chebyshev_sum {B : ℕ → ℤ[T;T⁻¹]} {d : ℕ → ℤ} {a : ℕ → ℤ} (n : ℕ)
    (hB : ∀ j ≤ n, HasTopTerm (B j) (d j) (a j)) (hd : ∀ j < n, d j < d n) :
    HasTopTerm ((Polynomial.Chebyshev.S ℤ n).sum fun j c => LaurentPolynomial.C c * B j)
      (d n) (a n) := by
  obtain ⟨hm, hdeg⟩ := chebyshevS_monic_and_natDegree ℤ n
  rw [Polynomial.sum_over_range' _ (by simp) (n + 1) (by omega)]
  have h : ∀ j ∈ Finset.range (n + 1), HasTopTerm
      (LaurentPolynomial.C ((Polynomial.Chebyshev.S ℤ n).coeff j) * B j) (d n)
      (if j = n then a n else 0) := fun j hj => by
    have hC := (hasTopTerm_C_mul_T ((Polynomial.Chebyshev.S ℤ n).coeff j) 0).mul
      (hB j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    simp only [T_zero, mul_one, zero_add] at hC
    split_ifs with hjn
    · subst hjn
      have : (Polynomial.Chebyshev.S ℤ j).coeff j = 1 := by
        have h1 := hm.coeff_natDegree
        rwa [hdeg] at h1
      simpa [this] using hC
    · exact hC.of_lt (hd j (by have := Finset.mem_range.1 hj; omega))
  simpa using hasTopTerm_sum _ h

end Canon
