import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Congruence of square matrices

Two square matrices over a commutative ring are congruent when an invertible change of basis,
possibly also of the index type, carries one to the other as symmetric bilinear forms.

## Main definitions

* `Canon.MatrixCongruent`: `B = Pᵀ A P` for an invertible `P`.
-/

namespace Canon

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
variable {m n l m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype l] [DecidableEq l] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- `B` is congruent to `A`: `B = Pᵀ A P` for a matrix `P` with a two-sided inverse; the index
types may differ. -/
def MatrixCongruent (A : Matrix m m R) (B : Matrix n n R) : Prop :=
  ∃ (P : Matrix m n R) (Q : Matrix n m R), P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * A * P = B

namespace MatrixCongruent

/-- Every matrix is congruent to itself. -/
theorem refl (A : Matrix m m R) : MatrixCongruent A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Congruence is symmetric. -/
theorem symm {A : Matrix m m R} {B : Matrix n n R} (h : MatrixCongruent A B) :
    MatrixCongruent B A := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  refine ⟨Q, P, hQP, hPQ, ?_⟩
  calc Qᵀ * (Pᵀ * A * P) * Q = (P * Q)ᵀ * A * (P * Q) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = A := by simp [hPQ]

/-- Congruence is transitive. -/
theorem trans {A : Matrix m m R} {B : Matrix n n R} {C : Matrix l l R} (h : MatrixCongruent A B)
    (h' : MatrixCongruent B C) : MatrixCongruent A C := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  obtain ⟨P', Q', hPQ', hQP', rfl⟩ := h'
  refine ⟨P * P', Q' * Q, ?_, ?_, by simp only [transpose_mul, Matrix.mul_assoc]⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', hPQ', Matrix.one_mul, hPQ]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, hQP']

/-- A change of basis by a square matrix with unit determinant is a congruence. -/
theorem of_isUnit_det (A : Matrix m m R) {P : Matrix m m R} (hP : IsUnit P.det) :
    MatrixCongruent A (Pᵀ * A * P) :=
  ⟨P, P⁻¹, mul_nonsing_inv P hP, nonsing_inv_mul P hP, rfl⟩

/-- Re-indexing is a congruence. -/
theorem of_equiv (A : Matrix m m R) (e : n ≃ m) : MatrixCongruent A (A.submatrix e e) := by
  refine ⟨(1 : Matrix m m R).submatrix id e, (1 : Matrix m m R).submatrix e id, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  · rw [← submatrix_mul _ _ e id e Function.bijective_id, Matrix.one_mul, submatrix_one_equiv]
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, submatrix_apply, ite_mul, mul_ite]

/-- Congruent blocks give congruent block diagonal matrices. -/
theorem fromBlocks {A : Matrix m m R} {B : Matrix n n R} {A' : Matrix m' m' R}
    {B' : Matrix n' n' R} (h : MatrixCongruent A A') (h' : MatrixCongruent B B') :
    MatrixCongruent (Matrix.fromBlocks A 0 0 B) (Matrix.fromBlocks A' 0 0 B') := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  obtain ⟨P', Q', hPQ', hQP', rfl⟩ := h'
  refine ⟨Matrix.fromBlocks P 0 0 P', Matrix.fromBlocks Q 0 0 Q', ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, hPQ, hPQ']
  · simp [fromBlocks_multiply, hQP, hQP']
  · simp [fromBlocks_transpose, fromBlocks_multiply]

end MatrixCongruent

end Canon
