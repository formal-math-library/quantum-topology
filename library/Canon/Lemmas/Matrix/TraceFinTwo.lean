import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace identities for two-by-two matrices

Over a commutative ring, a two-by-two matrix `A` satisfies `A + adjugate A = tr A • 1`
(the Cayley–Hamilton theorem in the form used for `SL₂`).  Multiplying by a second matrix and
taking traces gives the fundamental identity `tr (A * B) + tr (adjugate A * B) = tr A * tr B`;
for a matrix of determinant one the adjugate is the inverse, so that
`tr (AB) + tr (A⁻¹B) = tr A · tr B`.
-/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- A two-by-two matrix plus its adjugate is the scalar matrix of its trace. -/
theorem add_adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A + adjugate A = Matrix.trace A • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two, add_comm]

/-- A two-by-two matrix and its adjugate have the same trace. -/
theorem trace_adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (adjugate A) = Matrix.trace A := by
  simp [adjugate_fin_two, trace_fin_two, add_comm]

/-- The fundamental identity for traces of two-by-two matrices:
`tr (A * B) + tr (adjugate A * B) = tr A * tr B`. -/
theorem trace_mul_add_trace_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A * B) + Matrix.trace (adjugate A * B) = Matrix.trace A * Matrix.trace B := by
  rw [← trace_add, ← add_mul, add_adjugate_fin_two, smul_mul_assoc, one_mul, trace_smul,
    smul_eq_mul]

/-- The fundamental identity for traces of two-by-two matrices, adjugate on the right:
`tr (A * B) + tr (A * adjugate B) = tr A * tr B`. -/
theorem trace_mul_add_trace_mul_adjugate (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A * B) + Matrix.trace (A * adjugate B) = Matrix.trace A * Matrix.trace B := by
  rw [← trace_add, ← mul_add, add_adjugate_fin_two, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul, mul_comm]

/-- If `C * A = 1` and `A` is a two-by-two matrix of determinant one, then `C` is the adjugate
of `A`. -/
theorem eq_adjugate_of_mul_eq_one {A C : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1)
    (hC : C * A = 1) : C = adjugate A := by
  have h : A * adjugate A = 1 := by rw [mul_adjugate, hA, one_smul]
  calc C = C * (A * adjugate A) := by rw [h, mul_one]
    _ = adjugate A := by rw [← mul_assoc, hC, one_mul]

end Matrix
