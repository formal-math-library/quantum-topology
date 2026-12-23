/-
A square matrix as the lower right block of a matrix one size larger.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The block embedding of square matrices

A real `n × n` matrix `B` gives the `(n + 1) × (n + 1)` matrix whose first row and first column
are those of the identity matrix and whose remaining block is `B`.  It has the determinant of
`B`.  More generally a matrix whose first column is the first coordinate vector has the
determinant of its lower right block.

## Main definitions and results

* `Matrix.succBlock B`: the enlarged matrix.
* `Matrix.det_eq_det_submatrix_succ`, `Matrix.det_succBlock`: the determinants.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- If the first column of a square matrix is the first coordinate vector, its determinant is
the determinant of the block obtained by removing the first row and the first column. -/
theorem det_eq_det_submatrix_succ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ a, A a 0 = if a = 0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * A i.succ 0 *
      (A.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hA, if_neg (Fin.succ_ne_zero i), mul_zero, zero_mul]
  rw [h0, add_zero, hA, if_pos rfl, Fin.val_zero, pow_zero, one_mul, one_mul]
  rfl

/-- The square matrix with first row and first column those of the identity matrix and the
given matrix as the remaining block. -/
def succBlock (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b)
    (fun a' => Fin.cases 0 (fun b' => B a' b') b) a

/-- The corner entry of the enlarged matrix. -/
@[simp] theorem succBlock_zero_zero (B : Matrix (Fin n) (Fin n) ℝ) : succBlock B 0 0 = 1 := rfl

/-- The other entries of the first row of the enlarged matrix. -/
@[simp] theorem succBlock_zero_succ (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    succBlock B 0 b.succ = 0 := rfl

/-- The other entries of the first column of the enlarged matrix. -/
@[simp] theorem succBlock_succ_zero (B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    succBlock B a.succ 0 = 0 := rfl

/-- The block of the enlarged matrix. -/
@[simp] theorem succBlock_succ_succ (B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    succBlock B a.succ b.succ = B a b := rfl

/-- The identity matrix is enlarged to the identity matrix. -/
theorem succBlock_one : succBlock (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext a b
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · simp
  · simp [(Fin.succ_ne_zero b').symm]
  · simp [Fin.succ_ne_zero a']
  · simp [Matrix.one_apply]

/-- The enlarged matrix has the determinant of the block. -/
theorem det_succBlock (B : Matrix (Fin n) (Fin n) ℝ) : (succBlock B).det = B.det := by
  rw [det_eq_det_submatrix_succ (A := succBlock B)]
  · rfl
  · intro a
    refine Fin.cases ?_ (fun a' => ?_) a
    · simp
    · simp [Fin.succ_ne_zero a']

/-- The enlarged matrix depends continuously on the block. -/
theorem continuous_succBlock : Continuous (succBlock (n := n)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply b').comp (continuous_apply a')

end Matrix
