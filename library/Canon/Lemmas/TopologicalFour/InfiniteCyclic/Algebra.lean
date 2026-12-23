/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# Dual lagrangian combinations for a metabolic Seifert form with trivial Alexander polynomial

Let `V` be the Seifert matrix `[[0, A], [B, C]]` in a basis whose first half `a` spans a
metaboliser.  In the complement of the pushed-in surface the discs on the curves `a` meet the
spheres over the basis by the `a` rows of `V - u⁻¹ Vᵀ`, and the spheres meet each other by
`(1 - u) V + (1 - u⁻¹) Vᵀ`, where `u` is the generator of the deck group.  If
`det (V - u⁻¹ Vᵀ)` is a unit, then some combinations of the spheres are dual to the discs and do
not meet each other.

The ring is any commutative ring with an involution `σ` and a unit `u` with `σ u = u⁻¹`; the
entries of `V` are fixed by `σ`, as integers are.

## Main results

* `TopologicalFour.InfiniteCyclic.isUnit_det_block_of_isUnit_det`: the block `A - σ u • Bᵀ`.
* `TopologicalFour.InfiniteCyclic.exists_dual_lagrangian`: the combinations.
* `TopologicalFour.InfiniteCyclic.exists_dual_lagrangian_laurent`: the case of `ℤ[t, t⁻¹]`.
-/

open Matrix
open scoped LaurentPolynomial

namespace TopologicalFour.InfiniteCyclic

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

/-- If the pencil of a metabolic form has unit determinant, so has its off-diagonal block. -/
theorem isUnit_det_block_of_isUnit_det (A B C : Matrix m m R) (s : R)
    (h : IsUnit (Matrix.fromBlocks 0 A B C - s • (Matrix.fromBlocks 0 A B C)ᵀ).det) :
    IsUnit (A - s • Bᵀ).det := by
  have e : Matrix.fromBlocks 0 A B C - s • (Matrix.fromBlocks 0 A B C)ᵀ =
      Matrix.fromBlocks 0 (A - s • Bᵀ) (B - s • Aᵀ) (C - s • Cᵀ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> simp
  obtain ⟨X, hX⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h
  refine Matrix.isUnit_det_of_right_inverse (B := ((↑X⁻¹ : Matrix (m ⊕ m) (m ⊕ m) R)).toBlocks₂₁) ?_
  have h1 := X.mul_inv
  rw [hX, e, ← Matrix.fromBlocks_toBlocks (↑X⁻¹ : Matrix (m ⊕ m) (m ⊕ m) R),
    Matrix.fromBlocks_multiply] at h1
  have h2 := congrArg Matrix.toBlocks₁₁ h1
  rw [Matrix.toBlocks_fromBlocks₁₁, zero_mul, zero_add, ← Matrix.fromBlocks_one,
    Matrix.toBlocks_fromBlocks₁₁] at h2
  exact h2

variable (σ : R →+* R) (A B C : Matrix m m R) (u : R)

/-- **Dual lagrangian combinations.**  With `V = [[0, A], [B, C]]`, entries fixed by the
involution, and `A - σ u • Bᵀ` invertible, some matrix `X` of combinations has
`(V - σ u • Vᵀ)` times `X` equal to the identity in the first half of the rows, and
`(σ X)ᵀ H X = 0` for `H = (1 - u) • V + (1 - σ u) • Vᵀ`. -/
theorem exists_dual_lagrangian (hσ : ∀ r, σ (σ r) = r) (hu : u * σ u = 1)
    (hA : A.map σ = A) (hB : B.map σ = B) (hC : C.map σ = C)
    (hP : IsUnit (A - σ u • Bᵀ).det) :
    ∃ X : Matrix (m ⊕ m) m R,
      ((Matrix.fromBlocks 0 A B C - σ u • (Matrix.fromBlocks 0 A B C)ᵀ) * X).submatrix Sum.inl id
          = 1 ∧
        (X.map σ)ᵀ * ((1 - u) • Matrix.fromBlocks 0 A B C +
          (1 - σ u) • (Matrix.fromBlocks 0 A B C)ᵀ) * X = 0 := by
  set P := A - σ u • Bᵀ with hPdef
  set Y := P⁻¹
  have hPY : P * Y = 1 := Matrix.mul_nonsing_inv P hP
  -- the lower left block is the conjugate transpose of the upper right one
  have hQ : B - σ u • Aᵀ = -σ u • (P.map σ)ᵀ := by
    ext i j
    have ha := congrFun (congrFun hA j) i
    have hb := congrFun (congrFun hB i) j
    simp only [Matrix.map_apply] at ha hb
    simp only [hPdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.map_apply, map_sub, smul_eq_mul, map_mul, hσ, ha, hb]
    linear_combination -B i j * hu
  set W := (Y.map σ)ᵀ * C * Y
  refine ⟨Matrix.fromRows (-(W.map σ)ᵀ) Y, ?_, ?_⟩
  · have e : Matrix.fromBlocks 0 A B C - σ u • (Matrix.fromBlocks 0 A B C)ᵀ =
        Matrix.fromBlocks 0 P (B - σ u • Aᵀ) (C - σ u • Cᵀ) := by
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul]
      ext (i | i) (j | j) <;> simp [hPdef]
    rw [e, Matrix.fromBlocks_mul_fromRows]
    ext i j
    simp [hPY]
  · -- the hermitian form is `1 - u` times the pencil
    have hfac : (1 : R) - σ u = (1 - u) * -σ u := by linear_combination -hu
    have e : (1 - u) • Matrix.fromBlocks 0 A B C + (1 - σ u) • (Matrix.fromBlocks 0 A B C)ᵀ =
        (1 - u) • Matrix.fromBlocks 0 P (-σ u • (P.map σ)ᵀ) (C - σ u • Cᵀ) := by
      rw [← hQ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
      ext (i | i) (j | j) <;>
        simp [hPdef, hfac, sub_eq_add_neg, mul_comm, mul_left_comm]
    have hYP : (Y.map σ)ᵀ * (P.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, hPY, Matrix.map_one σ (map_zero σ) (map_one σ),
        Matrix.transpose_one]
    have hWσ : (W.map σ)ᵀ = (Y.map σ)ᵀ * Cᵀ * Y := by
      have hY : (Y.map σ).map σ = Y := by ext i j; simp [hσ]
      rw [Matrix.map_mul, Matrix.map_mul, hC, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_map, hY, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    have hX : ((Matrix.fromRows (-(W.map σ)ᵀ) Y).map σ)ᵀ =
        Matrix.fromCols (-W) (Y.map σ)ᵀ := by
      ext i (j | j) <;> simp [hσ]
    rw [e, hX, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hYP, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc W, hPY, Matrix.mul_one, hWσ, neg_smul]
    rw [show (Y.map σ)ᵀ * C * Y = W from rfl]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring

/-- The case of the integral Laurent polynomials: an integer metabolic form whose pencil
`V - t⁻¹ Vᵀ` has unit determinant has dual lagrangian combinations. -/
theorem exists_dual_lagrangian_laurent (A B C : Matrix m m ℤ)
    (h : IsUnit ((Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C -
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) •
        ((Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C)ᵀ).det) :
    ∃ X : Matrix (m ⊕ m) m ℤ[T;T⁻¹],
      (((Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) •
            ((Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C)ᵀ) * X).submatrix Sum.inl id
          = 1 ∧
        (X.map LaurentPolynomial.invert)ᵀ *
          ((1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
              (Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C +
            (1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) •
              ((Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C)ᵀ) * X = 0 := by
  set σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := LaurentPolynomial.invert.toRingHom
  have hσ : ∀ r, σ (σ r) = r := LaurentPolynomial.involutive_invert
  have hσT : σ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1) := LaurentPolynomial.invert_T 1
  have hfix : ∀ M : Matrix m m ℤ, (M.map LaurentPolynomial.C).map σ = M.map LaurentPolynomial.C :=
    fun M => by ext i j; simp [σ]
  have hmap : (Matrix.fromBlocks 0 A B C).map LaurentPolynomial.C =
      Matrix.fromBlocks (0 : Matrix m m ℤ[T;T⁻¹]) (A.map LaurentPolynomial.C)
        (B.map LaurentPolynomial.C) (C.map LaurentPolynomial.C) := by
    rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  rw [hmap, ← hσT] at h ⊢
  exact exists_dual_lagrangian σ _ _ _ _ hσ
    (by rw [hσT, ← LaurentPolynomial.T_add]; simp) (hfix A) (hfix B) (hfix C)
    (isUnit_det_block_of_isUnit_det _ _ _ _ h)

end TopologicalFour.InfiniteCyclic
