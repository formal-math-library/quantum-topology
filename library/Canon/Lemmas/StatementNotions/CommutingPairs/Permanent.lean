import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat

/-!
# A positive permanent

The permanent of the matrix of inner products of rational vectors that are not zero is positive.

## Main results

* `StatementNotions.CommutingPairs.permanent_pos`
-/

open Equiv Finset MvPolynomial

namespace StatementNotions.CommutingPairs

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The permanent of the products of vectors, in terms of all coordinates. -/
theorem sum_sq_eq_factorial_mul_permanent (v : Fin n → ι → ℚ) :
    ∑ g : Fin n → ι, (∑ σ : Perm (Fin n), ∏ i, v (σ i) (g i)) ^ 2 =
      n.factorial * Matrix.permanent fun i j ↦ ∑ c, v i c * v j c := by
  have h (σ τ : Perm (Fin n)) : ∑ g : Fin n → ι, (∏ i, v (σ i) (g i)) * ∏ i, v (τ i) (g i) =
      ∏ i, ∑ c, v (σ i) c * v (τ i) c := by
    simp_rw [← prod_mul_distrib]
    exact (Fintype.prod_sum fun i c ↦ v (σ i) c * v (τ i) c).symm
  have h' (τ : Perm (Fin n)) : ∑ σ : Perm (Fin n), ∏ i, ∑ c, v (σ i) c * v (τ i) c =
      Matrix.permanent fun i j ↦ ∑ c, v i c * v j c :=
    Matrix.permanent_permute_rows τ (fun i j ↦ ∑ c, v i c * v j c)
  calc _ = ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), ∏ i, ∑ c, v (σ i) c * v (τ i) c := by
        simp_rw [sq, sum_mul_sum, ← h]
        rw [sum_comm]
        refine (sum_congr rfl fun σ _ ↦ sum_comm).trans sum_comm
    _ = _ := by simp [h', Fintype.card_perm]

/-- **A positive permanent**: that of the products of vectors that are not zero. -/
theorem permanent_pos {v : Fin n → ι → ℚ} (hv : ∀ i, v i ≠ 0) :
    0 < Matrix.permanent (fun i j ↦ ∑ c, v i c * v j c) := by
  have h := sum_sq_eq_factorial_mul_permanent v
  have hn : (0 : ℚ) < n.factorial := by exact_mod_cast n.factorial_pos
  refine pos_of_mul_pos_right (h ▸ ?_) hn.le
  refine (sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ ?_
  have h1 : ∀ g : Fin n → ι, ∑ σ : Perm (Fin n), ∏ i, v (σ i) (g i) = 0 := fun g ↦
    pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0 g
      (mem_univ g))
  have h2 : (n.factorial : MvPolynomial ι ℚ) * ∏ i, ∑ c, C (v i c) * X c = 0 := by
    calc _ = ∑ σ : Perm (Fin n), ∏ i, ∑ c, C (v (σ i) c) * X c := by
          simp_rw [Equiv.prod_comp _ fun i ↦ ∑ c, C (v i c) * (X c : MvPolynomial ι ℚ)]
          simp [Fintype.card_perm]
      _ = ∑ g : Fin n → ι, C (∑ σ : Perm (Fin n), ∏ i, v (σ i) (g i)) * ∏ i, X (g i) := by
          simp_rw [Fintype.prod_sum, prod_mul_distrib, map_sum, map_prod, sum_mul]
          exact sum_comm
      _ = 0 := by simp [h1]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact n.factorial_ne_zero (Nat.cast_eq_zero.1 h3)
  · obtain ⟨i, -, h4⟩ := prod_eq_zero_iff.1 h3
    refine hv i (funext fun c ↦ ?_)
    classical
    have h5 := congrArg (coeff (Finsupp.single c 1)) h4
    simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj] using h5

end StatementNotions.CommutingPairs
