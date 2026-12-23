import Canon.LinearAlgebra.Matrix.Elementary.Basic
import Canon.LinearAlgebra.Basis.Elementary
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.DegreeLT

open Matrix Polynomial

namespace LinearMap

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]

/-- **The matrix of a linear map relative to bases, in the row convention.** Let `S = (αᵢ)_{i ∈ ι}`
be a finite basis of `M`, `T = (βₖ)_{k ∈ κ}` a finite basis of `N`, and `ρ : M → N` an `R`-linear
map. `Mat_{S,T}(ρ)` is the `ι × κ` matrix whose `i`th row is the coordinate vector of `ρ(αᵢ)`
relative to `T`: its `(i, k)` entry is the `k`th coordinate of `ρ(αᵢ)` (INFORMAL CONSEQUENCE,
proved as `Matrix.ToLinSanity.toMatrixRow_entry`). It is the unique matrix `A` with
`Vec_T(ρ(α)) = Vec_S(α) · A` for every `α ∈ M`, row vector on the left (INFORMAL CONSEQUENCE,
proved as `Matrix.ToLinSanity.toMatrixRow_characterisation`).

Mathlib's `LinearMap.toMatrix S T ρ` is the `κ × ι` matrix with these coordinate vectors as
columns (`Vec_T(ρ(α)) = A · Vec_S(α)`); Shoup's matrix is its transpose. Over a commutative
semiring, wider than the source's commutative ring. The bases are indexed by arbitrary finite
types; `ι` or `κ` may be empty (the zero module), and then the matrix is empty.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered
(eq. 14.2).
Catalogue: nt-def-matrix-of-a-linear-map-relative-to-a-basis. -/
noncomputable def toMatrixRow (S : Module.Basis ι R M) (T : Module.Basis κ R N)
    (ρ : M →ₗ[R] N) : Matrix ι κ R :=
  (LinearMap.toMatrix S T ρ)ᵀ

end LinearMap

namespace Polynomial.degreeLT

variable {R : Type*} [Semiring R]

/-- **Multi-point evaluation on polynomials of degree `< k`.** For points `x₁, …, x_k ∈ R`, the
`R`-linear map `ρ : R[X]_{<k} → R^k`, `g ↦ (g(x₁), …, g(x_k))`, from the module of polynomials of
degree `< k` (Mathlib's `Polynomial.degreeLT R k`). Each coordinate is Mathlib's evaluation map
`Polynomial.leval (x j)` restricted to `R[X]_{<k}`. The points need not be distinct; for `k = 0`
it is the zero map between zero modules (proved as
`Matrix.ToLinSanity.multiEval_claims`). Stated over a semiring, wider than the source.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
noncomputable def multiEval {k : ℕ} (x : Fin k → R) : degreeLT R k →ₗ[R] (Fin k → R) :=
  LinearMap.pi fun j => (leval (x j)).comp (degreeLT R k).subtype

end Polynomial.degreeLT

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The Vandermonde matrix of `x₁, …, x_k`, in the evaluation convention.** The `k × k` matrix
`A` with `A(i, j) = x_j^{i}` for `i, j ∈ {0, …, k-1}` (Shoup's `x_j^{i-1}` with indices from `1`):
row `i` lists the `i`th powers of the points. It is the matrix of the multi-point evaluation map
`Polynomial.degreeLT.multiEval x` relative to the monomial basis `1, X, …, X^{k-1}` of `R[X]_{<k}`
and the standard basis of `R^k`, in the row convention of `LinearMap.toMatrixRow`.

Mathlib's `Matrix.vandermonde x` has `(i, j)` entry `x_i^j` (rows indexed by the points); Shoup's
matrix is its transpose. The points need not be distinct; for `k = 0` the matrix is empty.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
def vandermondeEval {k : ℕ} (x : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  (vandermonde x)ᵀ

end Matrix
