import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Matrix.ElementaryBasicFurtherChecks

universe u

/-- **The product and unit of `M_n(C)`.** For a commutative ring `C` and `n : ℕ`, in
`Matrix (Fin n) (Fin n) C` the `(i, j)` entry of `M N` is `∑ k, M i k * N k j` and the `(i, j)`
entry of `1` is `1` if `i = j` and `0` otherwise.

See more: Frohman, Kania-Bartoszynska, Lê, *Unicity for representations of the Kauffman bracket
skein algebra*, §2.1, unnumbered.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem mul_apply_and_one_apply :
    ∀ (C : Type u) [CommRing C] (n : ℕ) (M N : Matrix (Fin n) (Fin n) C) (i j : Fin n),
      (M * N) i j = ∑ k, M i k * N k j ∧
        (1 : Matrix (Fin n) (Fin n) C) i j = if i = j then 1 else 0 :=
  fun _ _ _ _ _ _ _ => ⟨Matrix.mul_apply, Matrix.one_apply⟩

/-- **The ring structure `Matrix.instRing` on `M_n(C)` is the matrix ring.** Its multiplication
is the row-by-column product and its unit is the identity matrix.

See more: Frohman, Kania-Bartoszynska, Lê, *Unicity for representations of the Kauffman bracket
skein algebra*, §2.1, unnumbered.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem instRing_mul_apply_and_one_apply (C : Type u) [CommRing C] (n : ℕ)
    (M N : Matrix (Fin n) (Fin n) C) (i j : Fin n) :
    (Matrix.instRing : Ring (Matrix (Fin n) (Fin n) C)).mul M N i j = ∑ k, M i k * N k j ∧
      (Matrix.instRing : Ring (Matrix (Fin n) (Fin n) C)).one i j = if i = j then 1 else 0 :=
  ⟨Matrix.mul_apply, Matrix.one_apply⟩

/-- **A separating value: the product of `M_2(ℤ)` is not entrywise.** The matrix `N` with rows
`(0, 1)`, `(0, 0)` is nonzero, its square in `Matrix.instRing` is `0`, and its entrywise
(Hadamard) square is `N` itself.

See more: Frohman, Kania-Bartoszynska, Lê, *Unicity for representations of the Kauffman bracket
skein algebra*, §2.1, unnumbered.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem instRing_mul_self_nilpotent_example :
    (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 0 ∧
      (Matrix.instRing : Ring (Matrix (Fin 2) (Fin 2) ℤ)).mul
        (Matrix.of ![![0, 1], ![0, 0]]) (Matrix.of ![![0, 1], ![0, 0]]) = 0 ∧
      Matrix.hadamard (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix.of ![![0, 1], ![0, 0]]) = Matrix.of ![![0, 1], ![0, 0]] ∧
      (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    exact one_ne_zero (congrFun (congrFun h 0) 1)

/-- **`M_2(ℤ)` is not commutative.** In `Matrix.instRing` the matrix units `E₁₂` and `E₂₁` do not
commute: `E₁₂ E₂₁` has `(1, 1)` entry `1` and `E₂₁ E₁₂` has `(1, 1)` entry `0`.

See more: Frohman, Kania-Bartoszynska, Lê, *Unicity for representations of the Kauffman bracket
skein algebra*, §2.1, unnumbered.
Catalogue: qt-not-ring-of-n-n-matrices-over-a-commutative-ring. -/
theorem instRing_mul_not_comm :
    (Matrix.instRing : Ring (Matrix (Fin 2) (Fin 2) ℤ)).mul !![0, 1; 0, 0] !![0, 0; 1, 0] ≠
      (Matrix.instRing : Ring (Matrix (Fin 2) (Fin 2) ℤ)).mul !![0, 0; 1, 0] !![0, 1; 0, 0] := by
  intro h
  exact one_ne_zero (congrFun (congrFun h 0) 0)

end Matrix.ElementaryBasicFurtherChecks
