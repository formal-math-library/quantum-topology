import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Pauli matrices as a projective representation of the four-group

The matrices `X ^ a₁ * Z ^ a₂`, for `(a₁, a₂)` in `(ℤ/2)²`, where `X` and `Z` are the Pauli
matrices, multiply up to the sign `(-1) ^ (a₂ * b₁)`. This sign is a 2-cocycle on the four-group
with values in `ℂˣ`, and the four matrices are a basis of the `2 × 2` complex matrices.
-/

namespace PauliRep

/-- The sign `(-1) ^ (a₂ * b₁)` for `a = (a₁, a₂)` and `b = (b₁, b₂)` in `(ℤ/2)²`, as a unit of
`ℂ`. -/
def cocycle (a b : Multiplicative (ZMod 2 × ZMod 2)) : ℂˣ :=
  if a.toAdd.2 = 1 ∧ b.toAdd.1 = 1 then -1 else 1

/-- The matrix `X ^ a₁ * Z ^ a₂` for `a = (a₁, a₂)` in `(ℤ/2)²`, where `X = !![0, 1; 1, 0]` and
`Z = !![1, 0; 0, -1]` are Pauli matrices. -/
def matrix (a : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if a.toAdd.1 = 1 then !![0, 1; 1, 0] else 1) * (if a.toAdd.2 = 1 then !![1, 0; 0, -1] else 1)

theorem forall_iff {p : Multiplicative (ZMod 2 × ZMod 2) → Prop} :
    (∀ a, p a) ↔ p (Multiplicative.ofAdd (0, 0)) ∧ p (Multiplicative.ofAdd (1, 0)) ∧
      p (Multiplicative.ofAdd (0, 1)) ∧ p (Multiplicative.ofAdd (1, 1)) := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h00, h10, h01, h11⟩ a
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective a
    fin_cases x <;> fin_cases y
    · exact h00
    · exact h01
    · exact h10
    · exact h11

theorem matrix_zero_zero : matrix (Multiplicative.ofAdd (0, 0)) = 1 := by
  simp [matrix]

theorem matrix_one_zero : matrix (Multiplicative.ofAdd (1, 0)) = !![0, 1; 1, 0] := by
  simp [matrix]

theorem matrix_zero_one : matrix (Multiplicative.ofAdd (0, 1)) = !![1, 0; 0, -1] := by
  simp [matrix]

theorem matrix_one_one : matrix (Multiplicative.ofAdd (1, 1)) = !![0, -1; 1, 0] := by
  simp [matrix]

theorem matrix_one : matrix 1 = 1 := matrix_zero_zero

theorem cocycle_one_one : cocycle 1 1 = 1 := by
  simp [cocycle]

theorem one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- The matrices multiply up to the sign: `matrix a * matrix b = cocycle a b • matrix (a * b)`. -/
theorem matrix_mul (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    matrix a * matrix b = (cocycle a b : ℂ) • matrix (a * b) := by
  revert a b
  simp only [forall_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [← ofAdd_add, Prod.mk_add_mk, cocycle, toAdd_ofAdd, one_add_one, add_zero,
      zero_add, matrix_zero_zero, matrix_one_zero, matrix_zero_one, matrix_one_one] <;>
    norm_num [Matrix.one_fin_two] <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- The sign is a 2-cocycle. -/
theorem cocycle_cocycle (f g h : Multiplicative (ZMod 2 × ZMod 2)) :
    cocycle f g * cocycle (f * g) h = cocycle g h * cocycle f (g * h) := by
  revert f g h
  simp only [forall_iff]
  simp only [cocycle, ← ofAdd_add, Prod.mk_add_mk, toAdd_ofAdd, one_add_one, add_zero, zero_add]
  norm_num

/-- Every `2 × 2` complex matrix is a combination of the four matrices, with these coefficients. -/
theorem eq_smul_add (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ((M 0 0 + M 1 1) / 2) • matrix (Multiplicative.ofAdd (0, 0)) +
      ((M 0 1 + M 1 0) / 2) • matrix (Multiplicative.ofAdd (1, 0)) +
      ((M 0 0 - M 1 1) / 2) • matrix (Multiplicative.ofAdd (0, 1)) +
      ((M 1 0 - M 0 1) / 2) • matrix (Multiplicative.ofAdd (1, 1)) := by
  rw [matrix_zero_zero, matrix_one_zero, matrix_zero_one, matrix_one_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end PauliRep
