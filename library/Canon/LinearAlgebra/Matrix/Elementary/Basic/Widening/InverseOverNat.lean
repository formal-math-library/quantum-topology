import Canon.LinearAlgebra.Matrix.Elementary.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Group.Nat.Units

namespace Matrix.ElementaryBasicInverseOverNat

/-- **An inverse over `ℕ`.** In `Matrix (Fin 2) (Fin 2) ℕ` the swap matrix `P` with rows `(0, 1)`,
`(1, 0)` satisfies `PP = PP = I`, so `P` is an inverse of itself and a unit of the matrix
semiring; `P` is not the identity. The entries lie in `ℕ`, a semiring that is not a ring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered,
pdf p. 404.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem isInverse_nat_swap_example :
    IsInverse (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) !![0, 1; 1, 0] ∧
      IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ≠ 1 := by
  have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨h, h⟩, ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], h, h⟩, rfl⟩, fun h1 => ?_⟩
  exact one_ne_zero (congrFun (congrFun h1 0) 0).symm

/-- **`ℕ` is not a ring in the print's sense.** In a ring every element has an additive inverse;
in `ℕ` the element `1` has none, so the entries of `isInverse_nat_swap_example` lie outside the
source's hypothesis that `R` is a ring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered,
pdf p. 404.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem nat_one_not_isAddUnit : ¬ IsAddUnit (1 : ℕ) := by
  rw [isAddUnit_iff_eq_zero]
  exact one_ne_zero

/-- **The printed case.** Over the ring `ℤ`, where `1` has an additive inverse, the matrix with
rows `(1, -1)`, `(-1, 2)` is an inverse of the matrix with rows `(2, 1)`, `(1, 1)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered,
pdf p. 404.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem isInverse_int_printed_case :
    IsInverse (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) !![1, -1; -1, 2] ∧
      IsAddUnit (1 : ℤ) := by
  refine ⟨⟨?_, ?_⟩, AddGroup.isAddUnit 1⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

end Matrix.ElementaryBasicInverseOverNat
