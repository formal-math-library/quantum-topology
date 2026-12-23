import Canon.LinearAlgebra.Matrix.Elementary.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.LinearAlgebra.Matrix.Echelon.Basic

namespace Matrix

/-- **Elementary row operation.** One of Shoup's three types of elementary row operation on
matrices with rows indexed by `m` and entries in `R`. Type I swaps two distinct rows `i ≠ j`.
Type II multiplies row `i` on the left by a unit `c`; over a field the units are exactly the
non-zero scalars (`Units.mk0`). Type III adds `c` times row `j` to a different row `i ≠ j`, for
any `c`, including `c = 0`. Shoup works over a field; this is stated over a monoid of scalars.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, unnumbered.
Catalogue: nt-def-elementary-row-operation. -/
inductive ElementaryRowOp (m R : Type*) [Monoid R] where
  | swap (i j : m) (hij : i ≠ j)
  | scale (i : m) (c : Rˣ)
  | addMul (i j : m) (c : R) (hij : i ≠ j)

namespace ElementaryRowOp

variable {m n R : Type*} [DecidableEq m] [Ring R]

/-- **The action of an elementary row operation on a matrix.** Type I exchanges rows `i` and `j`.
Type II replaces row `i` by `c · Row_i(B)`. Type III replaces row `i` by
`Row_i(B) + c · Row_j(B)`. Every other row is unchanged, and scalars act on the left.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, unnumbered.
Catalogue: nt-def-elementary-row-operation. -/
def apply : ElementaryRowOp m R → Matrix m n R → Matrix m n R
  | swap i j _, B => B.submatrix (Equiv.swap i j) id
  | scale i c, B => B.updateRow i ((c : R) • B i)
  | addMul i j c _, B => B.updateRow i (B i + c • B j)

/-- **A sequence of elementary row operations, performed in order.** It is applied to `B`,
starting with the head of the list.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, unnumbered.
Catalogue: nt-def-elementary-row-operation. -/
def applyList (l : List (ElementaryRowOp m R)) (B : Matrix m n R) : Matrix m n R :=
  l.foldl (fun B e => e.apply B) B

end ElementaryRowOp

/-- **Pivot sequence.** The leading (first non-zero) column of each non-zero row of `B`, listed
from the top row down. When `B` is in (reduced) row echelon form this is Shoup's pivot sequence
`(p_1, …, p_r)`, shifted to `0`-based columns. It is strictly increasing, and its length `r` is
the number of non-zero rows. The zero matrix has the empty sequence. The function is total; on
a matrix that is not in echelon form it is only the list of leading columns, which is not a
pivot sequence in Shoup's sense.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, unnumbered.
Catalogue: nt-def-pivot-sequence. -/
def pivotSequence {R : Type*} [Zero R] [DecidableEq R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) : List (Fin n) :=
  (List.finRange m).filterMap fun i => Fin.find? fun j => B i j ≠ 0

variable {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}

/-- **Pivot search in Gaussian elimination.** The first row `ℓ` with index at least `r` such that
`B(ℓ, j) ≠ 0`, returned together with these two facts, or `none` if there is no such row.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, Fig. 14.1.
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.3.
Catalogue: nt-con-gaussian-elimination. -/
def findPivotRow? (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (j : Fin n) :
    Option {i : Fin m // r ≤ i.val ∧ B i j ≠ 0} :=
  ((List.finRange m).filterMap fun i =>
    if h : r ≤ i.val ∧ B i j ≠ 0 then some ⟨i, h⟩ else none).head?

/-- **One column of Gaussian elimination.** The state is the current matrix `B`, the number `r`
of pivots found so far, and the row operations performed so far. If no row at or below row `r`
has a non-zero entry in column `j`, the state is unchanged. Otherwise, with `ℓ` the first such
row and `p = r`:
- rows `p` and `ℓ` are swapped (Type I; only if `ℓ ≠ p`);
- row `p` is scaled by `B(ℓ, j)⁻¹` (Type II), so the pivot entry becomes `1`;
- for each other row `i`, `-B(i, j)` times row `p` is added to row `i` (Type III);
- `r` becomes `r + 1`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, Fig. 14.1.
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.3.
Catalogue: nt-con-gaussian-elimination. -/
def gaussianEliminationStep
    (s : Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F)) (j : Fin n) :
    Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) :=
  match findPivotRow? s.1 s.2.1 j with
  | none => s
  | some ⟨ℓ, hr, hne⟩ =>
    let p : Fin m := ⟨s.2.1, hr.trans_lt ℓ.isLt⟩
    let ops₁ : List (ElementaryRowOp (Fin m) F) :=
      (if h : p = ℓ then [] else [.swap p ℓ h]) ++
        [.scale p (Units.mk0 (s.1 ℓ j)⁻¹ (inv_ne_zero hne))]
    let B₁ := ElementaryRowOp.applyList ops₁ s.1
    let ops₂ : List (ElementaryRowOp (Fin m) F) := (List.finRange m).filterMap fun i =>
      if h : i = p then none else some (.addMul i p (-B₁ i j) h)
    (ElementaryRowOp.applyList ops₂ B₁, s.2.1 + 1, s.2.2 ++ ops₁ ++ ops₂)

/-- **Gaussian elimination.** The output `B` of Shoup's Fig. 14.1 on `A ∈ F^{m×n}`. Start from
`B = A` and `r = 0`, and run `gaussianEliminationStep` on the columns `j = 0, …, n - 1` in turn.
If `m = 0` or `n = 0`, the output is `A`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, Fig. 14.1.
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.3.
Catalogue: nt-con-gaussian-elimination. -/
def gaussianElimination (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  ((List.finRange n).foldl gaussianEliminationStep (A, 0, [])).1

/-- **The row operations performed by Gaussian elimination.** The list of elementary row
operations that Fig. 14.1 performs on `A`, in order. Its length is the algorithm's count of
row operations.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, Fig. 14.1.
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.3.
Catalogue: nt-con-gaussian-elimination. -/
def gaussianEliminationOps (A : Matrix (Fin m) (Fin n) F) : List (ElementaryRowOp (Fin m) F) :=
  ((List.finRange n).foldl gaussianEliminationStep (A, 0, [])).2.2

/-- **Extended Gaussian elimination.** The pair `(B, X)`. `B` is the output of Gaussian
elimination on `A`. `X ∈ F^{m×m}` starts as the identity matrix and undergoes, in the same order,
each elementary row operation performed on `B`. (Shoup then shows that `X` is invertible and
`B = XA`.)

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.4, unnumbered.
Catalogue: nt-con-extended-gaussian-elimination. -/
def extendedGaussianElimination (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin m) F :=
  (gaussianElimination A, ElementaryRowOp.applyList (gaussianEliminationOps A) 1)

end Matrix
