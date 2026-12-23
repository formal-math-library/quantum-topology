import Canon.Algebra.Module.Elementary.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol

namespace Matrix

variable {m n α : Type*}

/-- **The `i`th row of a matrix, as a `1 × n` matrix.** For `A ∈ R^{m×n}` and a row index `i`,
`Row_i(A)` is the `1 × n` matrix `(a_{i1}, …, a_{in})`, whose `(1, j)` entry is `A(i, j)`. It is
`Matrix.replicateRow (Fin 1)` applied to Mathlib's row tuple `A.row i`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
def rowMatrix (A : Matrix m n α) (i : m) : Matrix (Fin 1) n α :=
  replicateRow (Fin 1) (A.row i)

/-- **The `j`th column of a matrix, as an `m × 1` matrix.** For `A ∈ R^{m×n}` and a column index
`j`, `Col_j(A)` is the `m × 1` matrix `(a_{1j}, …, a_{mj})^T`, whose `(i, 1)` entry is
`A(i, j)`. It is `Matrix.replicateCol (Fin 1)` applied to Mathlib's column tuple `A.col j`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
def colMatrix (A : Matrix m n α) (j : n) : Matrix m (Fin 1) α :=
  replicateCol (Fin 1) (A.col j)

/-- The entries of `Row_i(A)`: its `(1, j)` entry is `A(i, j)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
@[simp]
theorem rowMatrix_apply (A : Matrix m n α) (i : m) (k : Fin 1) (j : n) :
    A.rowMatrix i k j = A i j :=
  rfl

/-- The entries of `Col_j(A)`: its `(i, 1)` entry is `A(i, j)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
@[simp]
theorem colMatrix_apply (A : Matrix m n α) (j : n) (i : m) (k : Fin 1) :
    A.colMatrix j i k = A i j :=
  rfl

/-- **`B` is an inverse of `A`.** For square matrices `A, B ∈ R^{n×n}`, `B` is an inverse of `A`
if `BA = AB = I`, the `n × n` identity matrix. Both products are required, since `R` need not be
commutative. `A` has an inverse exactly when it is a unit (`IsUnit A`, Shoup's ⸢invertible⸣ or
⸢non-singular⸣), and the inverse is then unique and equal to `Ring.inverse A`. Stated for a
semiring `R`, which is wider than the source's ring and changes nothing in the definition.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
def IsInverse [Fintype n] [DecidableEq n] [Semiring α] (A B : Matrix n n α) : Prop :=
  B * A = 1 ∧ A * B = 1

end Matrix
