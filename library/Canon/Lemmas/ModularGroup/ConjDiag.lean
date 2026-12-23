/-
Conjugation of SL(2, ℤ) by the diagonal matrix with entries 1, -1.
-/
import Canon.Lemmas.ModularGroup.Presentation

/-!
# Conjugation of `SL(2, ℤ)` by `!![1, 0; 0, -1]`

The matrix `J = !![1, 0; 0, -1]` has determinant `-1` and normalises `SL(2, ℤ)`.  Conjugation by
`J` changes the sign of the two off-diagonal entries; it sends the generators `S` and `T` to
their inverses.

* `ModularGroup.conjDiag`: the automorphism `g ↦ J g J⁻¹` as a homomorphism.
* `ModularGroup.conjDiag_S`, `ModularGroup.conjDiag_T`: its values on the generators.
-/

open Matrix MatrixGroups

namespace ModularGroup

/-- The square matrix obtained by changing the sign of the two off-diagonal entries. -/
def conjDiagMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![A 0 0, -A 0 1; -A 1 0, A 1 1]

/-- Changing the sign of the off-diagonal entries is compatible with the product of matrices. -/
theorem conjDiagMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    conjDiagMatrix (A * B) = conjDiagMatrix A * conjDiagMatrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Changing the sign of the off-diagonal entries fixes the identity matrix. -/
theorem conjDiagMatrix_one : conjDiagMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjDiagMatrix]

/-- Changing the sign of the off-diagonal entries does not change the determinant. -/
theorem det_conjDiagMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : (conjDiagMatrix A).det = A.det := by
  rw [conjDiagMatrix, Matrix.det_fin_two_of, Matrix.det_fin_two]
  ring

/-- Conjugation of `SL(2, ℤ)` by `!![1, 0; 0, -1]`: the off-diagonal entries change sign. -/
def conjDiag : SL(2, ℤ) →* SL(2, ℤ) where
  toFun g := ⟨conjDiagMatrix g, by rw [det_conjDiagMatrix, g.det_coe]⟩
  map_one' := Subtype.ext conjDiagMatrix_one
  map_mul' g h := Subtype.ext (conjDiagMatrix_mul g h)

/-- Conjugation by `!![1, 0; 0, -1]` sends `S` to its inverse. -/
theorem conjDiag_S : conjDiag S = S⁻¹ := by
  decide

/-- Conjugation by `!![1, 0; 0, -1]` sends `T` to its inverse. -/
theorem conjDiag_T : conjDiag T = T⁻¹ := by
  decide

end ModularGroup
