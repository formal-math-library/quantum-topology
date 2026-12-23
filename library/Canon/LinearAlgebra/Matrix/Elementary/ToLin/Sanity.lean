import Canon.LinearAlgebra.Matrix.Elementary.ToLin
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Polynomial

namespace Matrix.ToLinSanity

/-- `λ_I` is the identity map on `R^n`, and `λ_A` sends the first standard row vector to the first
row of `A` (for `A = [[1, 2], [3, 4]]`, to `(1, 2)`, not to the first column `(1, 3)`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered.
Catalogue: nt-con-linear-map-corresponding-to-a-matrix. -/
theorem vecMulLinear_one_and_single {R : Type*} [Semiring R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).vecMulLinear = LinearMap.id ∧
      (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).vecMulLinear (Pi.single 0 1) = ![1, 2] := by
  refine ⟨LinearMap.ext fun v => by simp, ?_⟩
  rw [vecMulLinear_apply, single_vecMul, one_smul]
  ext j
  fin_cases j <;> rfl

/-- The `n × n` identity matrix over a field has rank `n`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5, unnumbered.
Catalogue: nt-def-rank-of-a-matrix. -/
theorem rank_one_fin {F : Type*} [Field F] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) F).rank = n := by
  rw [rank_one, Fintype.card_fin]

/-- The `m × n` zero matrix over a field has rank `0`, for all sizes, including the empty
matrices (`m = 0` or `n = 0`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.5, unnumbered.
Catalogue: nt-def-rank-of-a-matrix. -/
theorem rank_zero_fin {F : Type*} [Field F] (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) F).rank = 0 :=
  rank_zero

section toMatrixRow

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]

/-- The matrix of the identity map relative to one basis `S` on both sides is the identity
matrix: `Mat_{S,S}(id) = I`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered
(eq. 14.2).
Catalogue: nt-def-matrix-of-a-linear-map-relative-to-a-basis. -/
theorem toMatrixRow_id (S : Module.Basis ι R M) :
    LinearMap.toMatrixRow S S LinearMap.id = 1 := by
  rw [LinearMap.toMatrixRow, LinearMap.toMatrix_id, transpose_one]

/-- The defining property of `Mat_{S,T}(ρ)`: `Vec_T(ρ(α)) = Vec_S(α) · Mat_{S,T}(ρ)` for every
`α ∈ M`, the coordinate row vector of `α` on the left.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered
(eq. 14.2).
Catalogue: nt-def-matrix-of-a-linear-map-relative-to-a-basis. -/
theorem toMatrixRow_coords (S : Module.Basis ι R M) (T : Module.Basis κ R N)
    (ρ : M →ₗ[R] N) (α : M) :
    T.equivFun (ρ α) = S.equivFun α ᵥ* LinearMap.toMatrixRow S T ρ := by
  rw [LinearMap.toMatrixRow, vecMul_transpose]
  ext k
  rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr S T ρ α]
  rfl

/-- `Mat_{S,T}(ρ)` is the only matrix with the defining property: if
`Vec_T(ρ(α)) = Vec_S(α) · A` for every `α`, then `A = Mat_{S,T}(ρ)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered
(eq. 14.2).
Catalogue: nt-def-matrix-of-a-linear-map-relative-to-a-basis. -/
theorem toMatrixRow_unique (S : Module.Basis ι R M) (T : Module.Basis κ R N)
    (ρ : M →ₗ[R] N) (A : Matrix ι κ R)
    (hA : ∀ α : M, T.equivFun (ρ α) = S.equivFun α ᵥ* A) :
    A = LinearMap.toMatrixRow S T ρ := by
  have key : ∀ (i : ι) (B : Matrix ι κ R), S.equivFun (S i) ᵥ* B = B i := by
    intro i B
    have hs : S.equivFun (S i) = Pi.single i 1 := by
      ext j
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [hs, single_vecMul, one_smul]
    rfl
  ext i k
  have h := (hA (S i)).symm.trans (toMatrixRow_coords S T ρ (S i))
  rw [key, key] at h
  exact congrFun h k

end toMatrixRow

/-- Relative to the standard bases, the matrix of `λ_A : v ↦ vA` is `A` itself (not `Aᵀ`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered
(eq. 14.2).
Catalogue: nt-def-matrix-of-a-linear-map-relative-to-a-basis. -/
theorem toMatrixRow_vecMulLinear {R : Type*} [CommSemiring R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrixRow (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) A.vecMulLinear = A := by
  ext i j
  simp [LinearMap.toMatrixRow, single_vecMul]

/-- Evaluating the polynomial `X ∈ ℤ[X]_{<2}` at the points `(2, 3)` gives `(2, 3)`, in order.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
theorem multiEval_X :
    degreeLT.multiEval (![2, 3] : Fin 2 → ℤ) (degreeLT.basis ℤ 2 1) = ![2, 3] := by
  ext j
  fin_cases j <;> simp [degreeLT.multiEval]

/-- Multi-point evaluation at a repeated point is not injective: at `(0, 0)` over `ℚ` it kills
the nonzero polynomial `X ∈ ℚ[X]_{<2}`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
theorem multiEval_zero_zero_not_injective :
    ¬ Function.Injective (degreeLT.multiEval (![0, 0] : Fin 2 → ℚ)) := by
  intro h
  have h1 : degreeLT.multiEval (![0, 0] : Fin 2 → ℚ) (degreeLT.basis ℚ 2 1) =
      degreeLT.multiEval (![0, 0] : Fin 2 → ℚ) 0 := by
    rw [map_zero]
    ext j
    fin_cases j <;> simp [degreeLT.multiEval]
  exact (degreeLT.basis ℚ 2).ne_zero 1 (h h1)

/-- The Vandermonde matrix is the matrix of multi-point evaluation `g ↦ (g(x₁), …, g(x_k))`
relative to the monomial basis `1, X, …, X^{k-1}` of `R[X]_{<k}` and the standard basis of `R^k`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
theorem toMatrixRow_multiEval {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → R) :
    LinearMap.toMatrixRow (degreeLT.basis R k) (Pi.basisFun R (Fin k)) (degreeLT.multiEval x) =
      vandermondeEval x := by
  ext i j
  simp [LinearMap.toMatrixRow, LinearMap.toMatrix_apply, degreeLT.multiEval, vandermondeEval,
    vandermonde_apply]

/-- For `k = 2` and the points `x₁ = 0, x₂ = 1` over `ℚ`, the Vandermonde matrix is
`[[1, 1], [0, 1]]`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
theorem vandermondeEval_zero_one :
    vandermondeEval (![0, 1] : Fin 2 → ℚ) = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vandermondeEval, vandermonde_apply]

/-- The determinant of the Vandermonde matrix is `∏_{i < j} (x_j - x_i)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 14.2.
Catalogue: nt-def-vandermonde-matrix. -/
theorem det_vandermondeEval {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → R) :
    (vandermondeEval x).det = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [vandermondeEval, det_transpose, det_vandermonde]

end Matrix.ToLinSanity
