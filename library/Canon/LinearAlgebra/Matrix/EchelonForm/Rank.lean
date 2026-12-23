import Canon.LinearAlgebra.Matrix.EchelonForm.Basic
import Canon.LinearAlgebra.Matrix.Elementary.ToLin
import Canon.LinearAlgebra.Basis.Elementary
import Canon.Algebra.Module.Elementary.Submodule
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

open Matrix

namespace Matrix

variable {m n R F : Type*}

/-- **Row space.** The subspace of `F^{1×n}` spanned by the rows `Row_i(A)` of `A`. It is the
image of `λ_A : v ↦ v ᵥ* A` when `m` is finite. Defined over any semiring, with the left action
of scalars. A matrix with no rows has row space `0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5, unnumbered.
Catalogue: nt-def-row-space-of-a-matrix. -/
def rowSpace [Semiring R] (A : Matrix m n R) : Submodule R (n → R) :=
  Submodule.span R (Set.range A.row)

/-- **Column space.** The subspace of `F^{m×1}` spanned by the columns `Col_j(A)` of `A`. It is
`{A *ᵥ z}`, the range of `Matrix.mulVecLin A`, when `n` is finite (`Matrix.range_mulVecLin`).
A matrix with no columns has column space `0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
Catalogue: nt-def-column-space-of-a-matrix. -/
def colSpace [CommSemiring R] (A : Matrix m n R) : Submodule R (m → R) :=
  Submodule.span R (Set.range A.col)

/-- **Row rank.** The dimension over `F` of the row space of `A`. For `n` finite the row space
is finite-dimensional, so `Module.finrank` is its dimension.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
Catalogue: nt-def-row-rank-of-a-matrix. -/
noncomputable def rowRank [Field F] (A : Matrix m n F) : ℕ :=
  Module.finrank F A.rowSpace

/-- **Column rank.** The dimension over `F` of the column space of `A`. For `m` finite the column
space is finite-dimensional. The column rank is Mathlib's `Matrix.rank`, by
`Matrix.rank_eq_finrank_span_cols`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
Catalogue: nt-def-column-rank-of-a-matrix. -/
noncomputable def colRank [Field F] (A : Matrix m n F) : ℕ :=
  Module.finrank F A.colSpace

/-- **Column null space.** The kernel of left multiplication by `A`,
`{z ∈ F^{n×1} : A *ᵥ z = 0}`, a subspace of `F^{n×1}`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
Catalogue: nt-def-column-null-space-of-a-matrix. -/
def colNullSpace [CommSemiring R] [Fintype n] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.ker A.mulVecLin

/-- **Solving `v A = w` by extended Gaussian elimination.** Let `(B, X)` be the output of extended
Gaussian elimination on `A` (`X A = B` with `X` invertible and `B` in reduced row echelon form),
and let `(p_1, …, p_r)` be the pivot sequence of `B`. The candidate `v ∈ F^{1×m}` has `i`-th entry
`w_{p_i}` for `i < r` and `0` elsewhere. If `v B = w` the result is `some (v X)`, a solution of
`v A = w`; otherwise there is no solution and the result is `none`. Rows and pivots are indexed
from `0`. When `A` is invertible the result is `some (w X)`, the unique solution.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5 (algorithm).
Catalogue: nt-con-algorithm-to-decide-solvability-and-solve-a-linear-system-vi. -/
def solveVecMul? [Field F] [DecidableEq F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (w : Fin n → F) : Option (Fin m → F) :=
  let E := extendedGaussianElimination A
  let p := pivotSequence E.1
  let v : Fin m → F := fun i => if h : i.val < p.length then w p[i.val] else 0
  if v ᵥ* E.1 = w then some (v ᵥ* E.2) else none

/-- **Self-orthogonal vector.** A row vector `u` with `u u^T = u ⬝ᵥ u = 0`. As in the source, the
zero vector is self-orthogonal. An isotropic vector in the sense that requires `u ≠ 0` is a
non-zero self-orthogonal vector. Defined over any commutative semiring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
Catalogue: nt-def-isotropic-vector. -/
def IsSelfOrthogonal [CommSemiring R] [Fintype n] (u : n → R) : Prop :=
  u ⬝ᵥ u = 0

/-- **Pairwise orthogonal family.** A family `(v_i)_{i ∈ ι}` of row vectors with
`v_i v_j^T = v i ⬝ᵥ v j = 0` for all `i ≠ j`. This is Mathlib's `LinearMap.IsOrthoᵢ` for the
dot-product bilinear form. Nothing is required of `v_i ⬝ᵥ v_i`. The source works over `ℝ`; this
is stated over any commutative semiring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
Exercise 14.22, definition embedded in the exercise statement.
Catalogue: nt-def-pairwise-orthogonal-family-of-vectors. -/
def IsPairwiseOrthogonal [CommSemiring R] [Fintype n] {ι : Type*} (v : ι → n → R) : Prop :=
  (dotProductBilin R R).IsOrthoᵢ v

end Matrix

namespace Submodule

variable {n R : Type*}

/-- **Orthogonal complement for the dot product.** For a subspace `U` of `F^{1×n}`,
`U^⊥ = {u : u' ⬝ᵥ u = 0 for every u' ∈ U}`. This is Mathlib's `Submodule.orthogonalBilin` for
the dot-product bilinear form. When `U` is the row space of `A`, `U^⊥` consists of the `u` with
`uᵀ` in the column null space of `A`. The dot product need not be anisotropic, so `U ⊓ U^⊥` can be
non-zero. Defined over any commutative semiring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered.
Catalogue: nt-def-orthogonal-complement. -/
def dotProductOrthogonal [CommSemiring R] [Fintype n] (U : Submodule R (n → R)) :
    Submodule R (n → R) :=
  U.orthogonalBilin (dotProductBilin R R)

end Submodule
