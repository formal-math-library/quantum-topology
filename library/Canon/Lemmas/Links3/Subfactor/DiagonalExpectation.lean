/-
The conditional expectation of matrices onto diagonal matrices.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The diagonal part of a matrix

Taking the diagonal part of a matrix of size two is a conditional expectation of the matrices onto
the subalgebra of the diagonal matrices.  The identity matrix and the permutation matrix of the
exchange of the two coordinates are a basis that is dual to itself.
-/

namespace Published3.Subfactor

/-- The subalgebra of the diagonal matrices of size two with entries in `R`. -/
def diagonalSubalgebra (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 2) (Fin 2) R) :=
  (Matrix.diagonalAlgHom R (n := Fin 2) (α := R)).range

/-- The map that sends a matrix of size two to its diagonal part. -/
def diagonalExpectation (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] diagonalSubalgebra R where
  toFun m := ⟨Matrix.diagonal fun i => m i i, ⟨fun i => m i i, rfl⟩⟩
  map_add' _ _ := Subtype.ext (Matrix.diagonal_add _ _).symm
  map_smul' r _ := Subtype.ext (Matrix.diagonal_smul r _)

theorem diagonalExpectation_mul_mul (R : Type*) [CommRing R] (a b : diagonalSubalgebra R)
    (m : Matrix (Fin 2) (Fin 2) R) :
    diagonalExpectation R (a * m * b) = a * diagonalExpectation R m * b := by
  obtain ⟨_, x, rfl⟩ := a
  obtain ⟨_, y, rfl⟩ := b
  refine Subtype.ext ?_
  simp [diagonalExpectation, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The identity matrix and the matrix that exchanges the two coordinates. -/
def diagonalBasis (R : Type*) [CommRing R] : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![1, !![0, 1; 1, 0]]

theorem sum_diagonalBasis_mul (R : Type*) [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) :
    ∑ i, diagonalBasis R i * (diagonalExpectation R (diagonalBasis R i * m) :
      Matrix (Fin 2) (Fin 2) R) = m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalBasis, diagonalExpectation, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail,
      Matrix.vecMul, dotProduct]

theorem sum_mul_diagonalBasis (R : Type*) [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) :
    ∑ i, (diagonalExpectation R (m * diagonalBasis R i) : Matrix (Fin 2) (Fin 2) R) *
      diagonalBasis R i = m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalBasis, diagonalExpectation, Matrix.mul_apply, Matrix.diagonal, Matrix.add_apply]

end Published3.Subfactor
