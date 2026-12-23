/-
Kronecker products of matrices over a non-commutative ring with an identity matrix.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The two legs of a Kronecker product

Over a non-commutative ring `B` the matrices `A ⊗ₖ 1` and `1 ⊗ₖ C` multiply separately, and
commute when the entries of `A` commute with those of `C`.
-/

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {B : Type*} [Ring B] {l m n o p : Type*}

theorem kronecker_one_apply [DecidableEq n] (A : Matrix l m B) (x : l × n) (y : m × n) :
    (A ⊗ₖ (1 : Matrix n n B)) x y = if x.2 = y.2 then A x.1 y.1 else 0 := by
  simp [kroneckerMap_apply, Matrix.one_apply]

theorem one_kronecker_apply [DecidableEq n] (A : Matrix l m B) (x : n × l) (y : n × m) :
    ((1 : Matrix n n B) ⊗ₖ A) x y = if x.1 = y.1 then A x.2 y.2 else 0 := by
  simp [kroneckerMap_apply, Matrix.one_apply]

variable [Fintype m] [Fintype n] [DecidableEq n]

theorem kronecker_one_mul (A : Matrix l m B) (C : Matrix m p B) :
    (A ⊗ₖ (1 : Matrix n n B)) * (C ⊗ₖ (1 : Matrix n n B)) = (A * C) ⊗ₖ (1 : Matrix n n B) := by
  ext x y
  simp only [Matrix.mul_apply, kronecker_one_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  by_cases h : x.2 = y.2 <;> simp [h]

theorem one_kronecker_mul (A : Matrix l m B) (C : Matrix m p B) :
    ((1 : Matrix n n B) ⊗ₖ A) * ((1 : Matrix n n B) ⊗ₖ C) = (1 : Matrix n n B) ⊗ₖ (A * C) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [one_kronecker_apply, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.mul_apply]
  by_cases h : x.1 = y.1 <;> simp [h]

variable [DecidableEq l] [DecidableEq m] [Fintype l] [DecidableEq o] [Fintype o]

omit [DecidableEq l] [Fintype l] [DecidableEq o] [Fintype o] in
theorem kronecker_one_mul_one_kronecker (A : Matrix l m B) (C : Matrix n o B) :
    (A ⊗ₖ (1 : Matrix n n B)) * ((1 : Matrix m m B) ⊗ₖ C) = A ⊗ₖ C := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
    mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- The two legs commute if their entries do. -/
theorem one_kronecker_mul_kronecker_one (A : Matrix l m B) (C : Matrix n o B)
    (h : ∀ i j a b, Commute (A i j) (C a b)) :
    ((1 : Matrix l l B) ⊗ₖ C) * (A ⊗ₖ (1 : Matrix o o B)) = A ⊗ₖ C := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
    mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact (h _ _ _ _).eq.symm

theorem kronecker_one_comm (A : Matrix l m B) (C : Matrix n o B)
    (h : ∀ i j a b, Commute (A i j) (C a b)) :
    (A ⊗ₖ (1 : Matrix n n B)) * ((1 : Matrix m m B) ⊗ₖ C) =
      ((1 : Matrix l l B) ⊗ₖ C) * (A ⊗ₖ (1 : Matrix o o B)) := by
  rw [kronecker_one_mul_one_kronecker, one_kronecker_mul_kronecker_one A C h]

omit [Fintype m] [Fintype n] [DecidableEq m] [Fintype l] [DecidableEq l] [DecidableEq o]
  [Fintype o] in
theorem kronecker_one_submatrix_swap (A : Matrix l m B) :
    (A ⊗ₖ (1 : Matrix n n B)).submatrix Prod.swap Prod.swap = (1 : Matrix n n B) ⊗ₖ A := by
  ext x y
  rw [submatrix_apply, kronecker_one_apply, one_kronecker_apply]
  rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [Fintype l] [DecidableEq l] [DecidableEq o]
  [Fintype o] in
theorem one_kronecker_submatrix_swap (A : Matrix l m B) :
    ((1 : Matrix n n B) ⊗ₖ A).submatrix Prod.swap Prod.swap = A ⊗ₖ (1 : Matrix n n B) := by
  ext x y
  rw [submatrix_apply, kronecker_one_apply, one_kronecker_apply]
  rfl

end QuantumGroup.QuiverFrobenius
