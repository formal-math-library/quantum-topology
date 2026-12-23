/-
Independent columns completed to a matrix of positive determinant.
-/
import Canon.Lemmas.Matrix.DetPosLoops
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Columns completed to a matrix of positive determinant

The `n` columns of a real matrix with `n + 1` rows and the column of their cofactors before them
form a square matrix, whose determinant is the sum of the squares of the cofactors.  So it is
positive if the columns are independent.

## Main definitions and results

* `Matrix.cofactorColumn B`, `Matrix.complete B`: the column and the square matrix.
* `Matrix.complete_mem_detPos`: its determinant is positive for independent columns.
* `Matrix.complete_mul`: a change of the columns of determinant one.
-/

open Set Function

namespace Matrix

variable {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin n) ℝ}

/-- The cofactors of a column before the columns of `B`. -/
def cofactorColumn (B : Matrix (Fin (n + 1)) (Fin n) ℝ) (i : Fin (n + 1)) : ℝ :=
  (-1) ^ (i : ℕ) * (B.submatrix i.succAbove id).det

/-- The column of the cofactors and the columns of `B`. -/
def complete (B : Matrix (Fin (n + 1)) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i => Fin.cons (cofactorColumn B i) (B i)

/-- A determinant by the cofactors of its first column. -/
theorem det_cons_eq_sum (x : Fin (n + 1) → ℝ) :
    (of fun i => (Fin.cons (x i) (B i) : Fin (n + 1) → ℝ)).det = ∑ i, x i * cofactorColumn B i := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cofactorColumn, mul_comm ((-1 : ℝ) ^ _) (of _ _ _), mul_assoc]
  rfl

/-- Independent columns with the column of their cofactors have positive determinant. -/
theorem complete_mem_detPos (h : LinearIndependent ℝ B.col) :
    complete B ∈ DetPos (Fin (n + 1)) := by
  show 0 < (complete B).det
  rw [complete, det_cons_eq_sum]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
  have hc : ∀ i, cofactorColumn B i = 0 := fun i => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i
      (Finset.mem_univ i))
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span ℝ (range B.col) := by
    by_contra! hall
    have h1 := finrank_span_eq_card h
    rw [(Submodule.eq_top_iff'.2 hall : Submodule.span ℝ (range B.col) = ⊤), finrank_top] at h1
    simp at h1
  have hli : LinearIndependent ℝ (Fin.cons x B.col : Fin (n + 1) → Fin (n + 1) → ℝ) :=
    linearIndependent_finCons.2 ⟨h, hx⟩
  have hu : IsUnit (of fun i => (Fin.cons (x i) (B i) : Fin (n + 1) → ℝ)) := by
    have he : (of fun i => (Fin.cons (x i) (B i) : Fin (n + 1) → ℝ)).col = Fin.cons x B.col :=
      funext fun j => funext fun i => by refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    exact linearIndependent_cols_iff_isUnit.1 (he ▸ hli)
  refine ((isUnit_iff_isUnit_det _).1 hu).ne_zero ?_
  rw [det_cons_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [hc, mul_zero]

/-- The completed matrix depends continuously on the columns. -/
theorem continuous_complete : Continuous (complete (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const.mul ((continuous_id.matrix_submatrix i.succAbove id).matrix_det)
  · exact (continuous_apply j).comp (continuous_apply i)

/-- A change of the columns by a matrix of determinant one. -/
theorem complete_mul {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.det = 1) :
    complete (B * R) = complete B * succBlock R := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · have h : (B * R).submatrix i.succAbove id = B.submatrix i.succAbove id * R := by
      ext a b
      rfl
    simp [complete, cofactorColumn, h, hR]
  · simp [complete, mul_apply]

end Matrix
