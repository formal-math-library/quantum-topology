import Canon.LinearAlgebra.Matrix.Elementary.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Group.Nat.Units

namespace Matrix.ElementaryBasicPowerOverNat

/-- **A matrix power over `ℕ`.** In `Matrix (Fin 2) (Fin 2) ℕ`, with the monoid structure of
`Matrix.semiring`, the matrix `A` with rows `(1, 1)`, `(0, 1)` has `A^0 = I` and `A^3` with rows
`(1, 3)`, `(0, 1)`; the cube is computed both as `A ^ 3` and by the `npow` field of
`Matrix.semiring`. The entries lie in `ℕ`, a semiring that is not a ring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered,
pdf p. 398.
Catalogue: nt-not-matrix-power. -/
theorem pow_nat_example :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℕ) ^ 0 = 1 ∧
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℕ) ^ 3 = !![1, 3; 0, 1] ∧
      (Matrix.semiring : Semiring (Matrix (Fin 2) (Fin 2) ℕ)).npow 3 !![1, 1; 0, 1] =
        !![1, 3; 0, 1] := by
  refine ⟨pow_zero _, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- **`ℕ` is not a ring in the print's sense.** In a ring every element has an additive inverse;
in `ℕ` the element `1` has none, so the entries of `pow_nat_example` lie outside the source's
standing assumption that `R` is a ring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered,
pdf p. 398.
Catalogue: nt-not-matrix-power. -/
theorem nat_one_not_isAddUnit : ¬ IsAddUnit (1 : ℕ) := by
  rw [isAddUnit_iff_eq_zero]
  exact one_ne_zero

/-- **The printed case.** Over a ring `R` and for `n × n` matrices, `A^0 = I` and
`A^(k+1) = A^k A`, so `A^k` is the product of `k` factors `A`; over `ℤ` the matrix with rows
`(1, 1)`, `(0, 1)` has cube with rows `(1, 3)`, `(0, 1)`, and there `1` has an additive inverse.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered,
pdf p. 398.
Catalogue: nt-not-matrix-power. -/
theorem pow_ring_printed_case :
    (∀ (R : Type) [Ring R] (n k : ℕ) (A : Matrix (Fin n) (Fin n) R),
        A ^ 0 = 1 ∧ A ^ (k + 1) = A ^ k * A) ∧
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = !![1, 3; 0, 1] ∧
      IsAddUnit (1 : ℤ) := by
  refine ⟨fun _ _ _ k A => ⟨pow_zero A, pow_succ A k⟩, ?_, AddGroup.isAddUnit 1⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Matrix.ElementaryBasicPowerOverNat
