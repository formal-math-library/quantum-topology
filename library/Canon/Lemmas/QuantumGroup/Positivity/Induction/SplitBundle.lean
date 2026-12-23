/-
The Chern classes of a split bundle in a Lefschetz algebra.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Signature
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Chern classes of split bundles

* `HodgeRiemann.LefschetzAlgebra.coeff_prod_X_sub_C_mem`: for classes `l t` of degree `1` the
  coefficients of `∏ (X - l t)` are homogeneous of the complementary degrees.
-/

open Polynomial

namespace HodgeRiemann

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The coefficient at `X ^ k` of a product of `n` factors `X - l t` has degree `n - k`. -/
theorem LefschetzAlgebra.coeff_prod_X_sub_C_mem (L : LefschetzAlgebra A) :
    ∀ {n : ℕ} {l : Fin n → A}, (∀ t, l t ∈ L.gr 1) →
      ∀ k, (∏ t, (X - C (l t))).coeff k ∈ L.gr (n - k)
  | 0, l, _, k => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, coeff_one]
    split
    · simpa using L.one_mem
    · exact zero_mem _
  | n + 1, l, hl, k => by
    have ih := L.coeff_prod_X_sub_C_mem (l := fun t => l t.succ) fun t => hl t.succ
    rw [Fin.prod_univ_succ, sub_mul, coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, neg_mem_iff]
      simpa [Nat.add_comm 1 n] using L.mul_mem (hl 0) (ih 0)
    | succ k =>
      rw [coeff_X_mul, Nat.add_sub_add_right]
      refine sub_mem (ih k) ?_
      by_cases hk : k + 1 ≤ n
      · simpa [show 1 + (n - (k + 1)) = n - k by omega] using L.mul_mem (hl 0) (ih (k + 1))
      · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
        · exact zero_mem _
        · refine lt_of_le_of_lt (natDegree_prod_le _ _) (lt_of_le_of_lt
            (Finset.sum_le_card_nsmul _ _ 1 fun t _ => natDegree_X_sub_C_le _) ?_)
          simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega

end HodgeRiemann
