import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The rescaled Chebyshev polynomials of the first kind are monic
-/

noncomputable section

open Polynomial

namespace Canon

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The rescaled Chebyshev polynomial of the first kind of positive index is monic of that
degree. -/
theorem monic_natDegree_chebyshevC : ∀ {n : ℕ}, 0 < n →
    (Chebyshev.C R n).Monic ∧ (Chebyshev.C R n).natDegree = n
  | 1, _ => by simp [monic_X]
  | 2, _ => by
    rw [Nat.cast_ofNat, Chebyshev.C_two, ← map_ofNat (Polynomial.C : R →+* R[X]) 2]
    exact ⟨monic_X_pow_sub_C _ two_ne_zero, natDegree_X_pow_sub_C⟩
  | n + 3, _ => by
    obtain ⟨hm, hd⟩ := monic_natDegree_chebyshevC (n := n + 2) (by omega)
    obtain ⟨hm', hd'⟩ := monic_natDegree_chebyshevC (n := n + 1) (by omega)
    have h : Chebyshev.C R ((n + 3 : ℕ) : ℤ) =
        X * Chebyshev.C R ((n + 2 : ℕ) : ℤ) - Chebyshev.C R ((n + 1 : ℕ) : ℤ) := by
      rw [show ((n + 3 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring]
    have hlt : (Chebyshev.C R ((n + 1 : ℕ) : ℤ)).degree <
        (X * Chebyshev.C R ((n + 2 : ℕ) : ℤ)).degree := by
      rw [degree_eq_natDegree hm'.ne_zero, degree_eq_natDegree (monic_X.mul hm).ne_zero, hd',
        monic_X.natDegree_mul hm, natDegree_X, hd]
      exact_mod_cast (by omega : n + 1 < 1 + (n + 2))
    rw [h]
    refine ⟨(monic_X.mul hm).sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd, hd']; omega), monic_X.natDegree_mul hm,
      natDegree_X, hd]
    omega

end Canon
