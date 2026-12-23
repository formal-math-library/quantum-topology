/-
The determinant of Morse coordinates completed along a clean intersection.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant of Morse coordinates at a clean intersection

Let `Y` be a linear map whose rows kill the columns of `V` and let the rows `W` be a left inverse
of `V`.  The determinant of the stacked rows `[Y; W]` orients the Morse coordinates `Y`: it changes
by a determinant when the rows along the intersection or the coordinates change.

## Main results

* `FarTopology.SkeinFloer.det_rows_mul_det_cols`: stacked rows times columns.
* `FarTopology.SkeinFloer.det_rows_of_mul_eq`: change of the rows along the intersection.
* `FarTopology.SkeinFloer.det_rows_mul_left`: linear change of the Morse coordinates.
-/

open Matrix

namespace FarTopology.SkeinFloer

variable {K : Type*} [CommRing K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k] [Fintype m] [DecidableEq m]

variable (e : n ≃ m ⊕ k)

/-- Stacked rows times columns, the last columns killed by the first rows. -/
theorem det_rows_mul_det_cols {Y : Matrix m n K} {W : Matrix k n K} {U : Matrix n m K}
    {V : Matrix n k K} (hYV : Y * V = 0) :
    ((fromRows Y W).submatrix e id).det * ((fromCols U V).submatrix id e).det =
      (Y * U).det * (W * V).det := by
  rw [← det_mul, ← submatrix_mul _ _ e id e Function.bijective_id, fromRows_mul_fromCols, hYV,
    det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- **Change of the rows along the intersection.** -/
theorem det_rows_of_mul_eq {Y : Matrix m n K} {W W' : Matrix k n K} {U : Matrix n m K}
    {V : Matrix n k K} (hYU : Y * U = 1) (hYV : Y * V = 0) (hW : W * V = 1) :
    ((fromRows Y W').submatrix e id).det =
      (W' * V).det * ((fromRows Y W).submatrix e id).det := by
  have h := det_rows_mul_det_cols e (W := W) (U := U) hYV
  have h' := det_rows_mul_det_cols e (W := W') (U := U) hYV
  rw [hYU, det_one, one_mul] at h h'
  rw [hW, det_one] at h
  rw [← h', mul_assoc, mul_comm _ ((fromRows Y W).submatrix e id).det, h, mul_one]

/-- **Linear change of the Morse coordinates.** -/
theorem det_rows_mul_left (O : Matrix m m K) (Y : Matrix m n K) (W : Matrix k n K) :
    ((fromRows (O * Y) W).submatrix e id).det =
      O.det * ((fromRows Y W).submatrix e id).det := by
  have h : (fromRows (O * Y) W).submatrix e id =
      (fromBlocks O 0 0 1).submatrix e e * (fromRows Y W).submatrix e id := by
    rw [submatrix_mul_equiv]
    congr 1
    rw [fromBlocks_mul_fromRows]
    simp
  rw [h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one]

end FarTopology.SkeinFloer
