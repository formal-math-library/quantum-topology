/-
Diagonal matrices of signs as orthogonal matrices.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Diagonal matrices of signs

The diagonal matrix with entries `1` and `-1` is orthogonal, and its determinant is the
product of its entries. These matrices give explicit elements of the orthogonal group with
either determinant: a reflection in a coordinate hyperplane, a half turn in a coordinate
plane.

## Main definitions

* `Matrix.orthogonalGroup.signDiagonal ε`: the diagonal matrix of the signs `ε`, in `O(n)`.

## Main results

* `Matrix.orthogonalGroup.det_signDiagonal`: its determinant is the product of the signs.
* `Matrix.orthogonalGroup.det_signDiagonal_update`: the reflection that changes the sign of
  one coordinate has determinant `-1`.
* `Matrix.orthogonalGroup.det_signDiagonal_update_update`: the half turn that changes the
  signs of two coordinates has determinant `1`.
* `Matrix.orthogonalGroup.signDiagonal_injective`: distinct signs give distinct matrices.
-/

namespace Matrix.orthogonalGroup

variable {n : ℕ}

/-- The diagonal matrix of the signs `ε`, as an orthogonal matrix. -/
def signDiagonal (ε : Fin n → ℤˣ) : orthogonalGroup (Fin n) ℝ :=
  ⟨diagonal fun i => ((ε i : ℤ) : ℝ), by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    have h : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = (((ε i * ε i : ℤˣ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h, Int.units_mul_self]
    simp⟩

/-- The matrix of the diagonal matrix of signs. -/
theorem coe_signDiagonal (ε : Fin n → ℤˣ) :
    (signDiagonal ε : Matrix (Fin n) (Fin n) ℝ) = diagonal fun i => ((ε i : ℤ) : ℝ) :=
  rfl

/-- The determinant of the diagonal matrix of signs is the product of the signs. -/
theorem det_signDiagonal (ε : Fin n → ℤˣ) :
    (signDiagonal ε : Matrix (Fin n) (Fin n) ℝ).det = (((∏ i, ε i : ℤˣ) : ℤ) : ℝ) := by
  rw [coe_signDiagonal, det_diagonal]
  push_cast
  rfl

/-- The reflection that changes the sign of the coordinate `i` has determinant `-1`. -/
theorem det_signDiagonal_update (i : Fin n) :
    (signDiagonal (Function.update 1 i (-1)) : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  rw [det_signDiagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

/-- The half turn that changes the signs of two distinct coordinates has determinant `1`. -/
theorem det_signDiagonal_update_update {i j : Fin n} (h : i ≠ j) :
    (signDiagonal (Function.update (Function.update 1 i (-1)) j (-1)) :
      Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [det_signDiagonal, Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.prod_update_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, by simpa using h⟩)]
  simp

/-- Distinct families of signs give distinct diagonal matrices. -/
theorem signDiagonal_injective : Function.Injective (signDiagonal (n := n)) := by
  intro ε ε' h
  have h1 := congrArg (fun g : orthogonalGroup (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ)) h
  simp only [coe_signDiagonal] at h1
  funext i
  have h2 := congrFun (diagonal_injective h1) i
  exact Units.ext (by exact_mod_cast h2)

/-- The diagonal matrix of the signs `1` is the identity. -/
theorem signDiagonal_one : signDiagonal (1 : Fin n → ℤˣ) = 1 := by
  apply Subtype.ext
  rw [coe_signDiagonal]
  simp

end Matrix.orthogonalGroup
