/-
The adjugate of the Cartan matrix of a datum of finite type, multiplied by the symmetrizers, is
symmetric.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The adjugate of the Cartan matrix in finite type

For a Cartan datum of finite type with Cartan matrix `a` and symmetrizers `d`, the matrix
`diag(d) adj(a)` is symmetric: it is `det(a)` times the inverse of the symmetric matrix
`a diag(d)⁻¹`.  It is the matrix of the form `det(a) (x, y)` on the weight lattice in the basis
of the fundamental weights.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.diagonal_mul_adjugate_apply_comm`: the matrix
  `diag(d) adj(a)` is symmetric.
* `QuantumGroup.CartanDatum.diagonal_mul_adjugate_mul`: `diag(d) adj(a) a = det(a) diag(d)`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

open Matrix

variable (C) in
/-- `diag(d) adj(a) a = det(a) diag(d)`. -/
theorem diagonal_mul_adjugate_mul :
    Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate * C.cartan =
      C.cartan.det • Matrix.diagonal (fun i => (C.d i : ℤ)) := by
  rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]

/-- For a datum of finite type the matrix `diag(d) adj(a)` is symmetric. -/
theorem IsFiniteType.diagonal_mul_adjugate_apply_comm (hC : C.IsFiniteType) (i j : I) :
    (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) i j =
      (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) j i := by
  set A := C.cartan with hA
  set P : Matrix I I ℤ := Matrix.diagonal (fun i => (C.d i : ℤ)) with hP
  have hdet : A.det ≠ 0 := hC.det_cartan_pos.ne'
  have hPA : P * A = Aᵀ * P := by
    ext a b
    rw [hP, diagonal_mul, mul_diagonal, transpose_apply, C.symm a b, mul_comm]
  have h1 : P * A.adjugate * A = A.det • P := diagonal_mul_adjugate_mul C
  have h2 : (P * A.adjugate)ᵀ * A = A.det • P := by
    rw [transpose_mul, hP, diagonal_transpose, ← hP, adjugate_transpose, Matrix.mul_assoc, hPA,
      ← Matrix.mul_assoc, adjugate_mul, det_transpose, Matrix.smul_mul, Matrix.one_mul]
  have h3 : A.det • (P * A.adjugate)ᵀ = A.det • (P * A.adjugate) := by
    calc A.det • (P * A.adjugate)ᵀ = (P * A.adjugate)ᵀ * (A * A.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = P * A.adjugate * (A * A.adjugate) := by
          rw [← Matrix.mul_assoc, h2, ← h1, Matrix.mul_assoc]
      _ = A.det • (P * A.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h4 := congrFun (congrFun (smul_right_injective _ hdet h3) j) i
  rw [transpose_apply] at h4
  exact h4

end CartanDatum

end QuantumGroup
