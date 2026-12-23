import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ClebschGordan
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tensor powers of a square matrix over a noncommutative ring

For a matrix `w` over a ring `A` the `k`-th tensor power has rows and columns numbered by
multi-indices, and its entry at `(I, J)` is the product `w (I 0) (J 0) ⋯ w (I (k - 1)) (J (k - 1))`
in this order. These are the matrices of the tensor powers of a corepresentation.

## Main definitions

* `FreeOrth.wordPow`: the tensor power.
-/

namespace FreeOrth

open Matrix
open scoped Kronecker

variable {n k l : ℕ} {A : Type*}

section Semiring

variable [Semiring A]

/-- The `k`-th tensor power of a matrix: its entries are ordered products of entries. -/
def wordPow (w : Matrix (Fin n) (Fin n) A) (k : ℕ) : Matrix (Fin k → Fin n) (Fin k → Fin n) A :=
  Matrix.of fun I J => (List.ofFn fun i => w (I i) (J i)).prod

variable (w : Matrix (Fin n) (Fin n) A)

/-- Entries of a tensor power. -/
theorem wordPow_apply (I J : Fin k → Fin n) :
    wordPow w k I J = (List.ofFn fun i => w (I i) (J i)).prod := rfl

/-- The empty tensor power is the identity. -/
theorem wordPow_zero : wordPow w 0 = 1 := by
  ext I J
  obtain rfl := Subsingleton.elim I J
  simp [wordPow_apply]

/-- Entries of a tensor power with one more factor on the right. -/
theorem wordPow_succ_apply' (I J : Fin (k + 1) → Fin n) :
    wordPow w (k + 1) I J =
      wordPow w k (Fin.init I) (Fin.init J) * w (I (Fin.last k)) (J (Fin.last k)) := by
  rw [wordPow_apply, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp [wordPow_apply, Fin.init]

/-- Entries at concatenated multi-indices. -/
theorem wordPow_append (I J : Fin k → Fin n) (I' J' : Fin l → Fin n) :
    wordPow w (k + l) (Fin.append I I') (Fin.append J J') =
      wordPow w k I J * wordPow w l I' J' := by
  have : (fun i => w (Fin.append I I' i) (Fin.append J J' i)) =
      Fin.append (fun i => w (I i) (J i)) fun i => w (I' i) (J' i) := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [wordPow_apply, this, List.ofFn_fin_append, List.prod_append]
  rfl

/-- A tensor power of a sum of exponents is a Kronecker product. -/
theorem wordPow_add :
    wordPow w (k + l) = (wordPow w k ⊗ₖ wordPow w l).submatrix (Fin.appendEquiv k l).symm
      (Fin.appendEquiv k l).symm := by
  ext I J
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv k l).surjective I
  obtain ⟨⟨c, d⟩, rfl⟩ := (Fin.appendEquiv k l).surjective J
  simp only [submatrix_apply, Equiv.symm_apply_apply, kronecker_apply]
  exact wordPow_append w a c b d

/-- The first tensor power is the matrix itself. -/
theorem wordPow_one_apply (I J : Fin 1 → Fin n) : wordPow w 1 I J = w (I 0) (J 0) := by
  simp [wordPow_apply]

end Semiring

section Star

variable [Ring A] [StarRing A] (w : Matrix (Fin n) (Fin n) A)

/-- Tensor powers of a unitary are unitary. -/
theorem wordPow_mem_unitary (hw : w ∈ unitary (Matrix (Fin n) (Fin n) A)) (k : ℕ) :
    wordPow w k ∈ unitary (Matrix (Fin k → Fin n) (Fin k → Fin n) A) := by
  induction k with
  | zero => rw [wordPow_zero]; exact one_mem _
  | succ k ih =>
    have h₁ : wordPow w 1 = w.submatrix (fun I => I 0) (fun I => I 0) := by
      ext I J
      exact wordPow_one_apply w I J
    have h := kronecker_mem_unitary ih (w := wordPow w 1) <| by
      rw [h₁, Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix]
      rw [Unitary.mem_iff, star_eq_conjTranspose] at hw
      let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
      rw [show (fun I : Fin 1 → Fin n => I 0) = e from rfl, submatrix_mul_equiv,
        submatrix_mul_equiv, hw.1, hw.2, submatrix_one_equiv]
      exact ⟨rfl, rfl⟩
    rw [wordPow_add]
    rw [Unitary.mem_iff, star_eq_conjTranspose] at h
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, h.1, h.2, submatrix_one_equiv]
    exact ⟨rfl, rfl⟩

end Star

end FreeOrth
