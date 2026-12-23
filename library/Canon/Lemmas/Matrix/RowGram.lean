/-
The positive square root of `T * Tᴴ` for a complex square matrix.
-/
import Mathlib.Analysis.Matrix.Order

/-!
# The positive square root of `T * Tᴴ`

For a complex square matrix `T`, the matrix `Matrix.rowGram T` is the positive semidefinite
square root of `T * Tᴴ`.  It is multiplicative for Kronecker products, and when `T` is an
involution it is positive definite and makes `T` self-adjoint: `T * rowGram T = rowGram T * Tᴴ`.

## Main definitions

* `Matrix.rowGram T`: the positive semidefinite square root of `T * Tᴴ`.

## Main results

* `Matrix.rowGram_eq_of`: it is the only positive semidefinite matrix with square `T * Tᴴ`.
* `Matrix.rowGram_kronecker`: `rowGram (T ⊗ₖ S) = rowGram T ⊗ₖ rowGram S`.
* `Matrix.mul_rowGram`: `T * rowGram T = rowGram T * Tᴴ` for an involution `T`.
* `Matrix.commute_rowGram`: a matrix that commutes with `T * Tᴴ` commutes with `rowGram T`.
* `Matrix.PosDef.exists_normalizer`: a positive definite matrix `K` has an invertible matrix
  `C` with `C * K * Cᴴ = 1` that commutes with every matrix commuting with `K`.
-/

open scoped MatrixOrder Kronecker ComplexOrder

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The positive semidefinite square root of `T * Tᴴ`. -/
noncomputable def rowGram (T : Matrix n n ℂ) : Matrix n n ℂ := CFC.sqrt (T * Tᴴ)

/-- The matrix `rowGram T` is positive semidefinite. -/
theorem rowGram_posSemidef (T : Matrix n n ℂ) : (rowGram T).PosSemidef :=
  nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (T * Tᴴ))

/-- The square of `rowGram T` is `T * Tᴴ`. -/
theorem rowGram_mul_self (T : Matrix n n ℂ) : rowGram T * rowGram T = T * Tᴴ :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose T).nonneg

/-- A positive semidefinite matrix whose square is `T * Tᴴ` is `rowGram T`. -/
theorem rowGram_eq_of (T : Matrix n n ℂ) {B : Matrix n n ℂ} (hB : B.PosSemidef)
    (h : B * B = T * Tᴴ) : rowGram T = B :=
  CFC.sqrt_unique h hB.nonneg

/-- For the identity matrix, `rowGram` is the identity matrix. -/
theorem rowGram_one : rowGram (1 : Matrix n n ℂ) = 1 :=
  rowGram_eq_of _ PosSemidef.one (by simp)

/-- For a Kronecker product, `rowGram` is the Kronecker product of the two values. -/
theorem rowGram_kronecker (T : Matrix n n ℂ) (S : Matrix m m ℂ) :
    rowGram (T ⊗ₖ S) = rowGram T ⊗ₖ rowGram S :=
  rowGram_eq_of _ ((rowGram_posSemidef T).kronecker (rowGram_posSemidef S)) (by
    rw [← mul_kronecker_mul, rowGram_mul_self, rowGram_mul_self, conjTranspose_kronecker,
      mul_kronecker_mul])

/-- A matrix that commutes with `T * Tᴴ` commutes with `rowGram T`. -/
theorem commute_rowGram {T E : Matrix n n ℂ} (h : Commute (T * Tᴴ) E) :
    Commute (rowGram T) E := by
  rw [rowGram, CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

/-- For an involution `T`, the matrix `rowGram T` has the inverse `rowGram T * (Tᴴ * T)`. -/
theorem rowGram_mul_inv {T : Matrix n n ℂ} (hT : T * T = 1) :
    rowGram T * (rowGram T * (Tᴴ * T)) = 1 := by
  have h : Tᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, hT, conjTranspose_one]
  rw [← Matrix.mul_assoc, rowGram_mul_self, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ,
    h, Matrix.one_mul, hT]

/-- For an involution `T`, the matrix `rowGram T` is positive definite. -/
theorem rowGram_posDef {T : Matrix n n ℂ} (hT : T * T = 1) : (rowGram T).PosDef :=
  (rowGram_posSemidef T).posDef_iff_isUnit.2
    (IsUnit.of_mul_eq_one _ (rowGram_mul_inv hT))

/-- An involution `T` is self-adjoint for the hermitian form of `rowGram T` on row vectors:
`T * rowGram T = rowGram T * Tᴴ`. -/
theorem mul_rowGram {T : Matrix n n ℂ} (hT : T * T = 1) :
    T * rowGram T = rowGram T * Tᴴ := by
  have h : Tᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, hT, conjTranspose_one]
  have h1 : rowGram T * (Tᴴ * T) * rowGram T = 1 := mul_eq_one_comm.1 (rowGram_mul_inv hT)
  have h2 : rowGram T = T * rowGram T * Tᴴ := by
    refine rowGram_eq_of T ((rowGram_posSemidef T).mul_mul_conjTranspose_same T) ?_
    calc T * rowGram T * Tᴴ * (T * rowGram T * Tᴴ)
        = T * (rowGram T * (Tᴴ * T) * rowGram T) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = T * Tᴴ := by rw [h1, Matrix.mul_one]
  calc T * rowGram T = T * rowGram T * (Tᴴ * Tᴴ) := by rw [h, Matrix.mul_one]
    _ = T * rowGram T * Tᴴ * Tᴴ := by rw [Matrix.mul_assoc (T * rowGram T)]
    _ = rowGram T * Tᴴ := by rw [← h2]

/-- A positive definite matrix `K` is normalised by an invertible matrix `C` that commutes with
every matrix commuting with `K`: `C * K * Cᴴ = 1`. -/
theorem PosDef.exists_normalizer {K : Matrix n n ℂ} (hK : K.PosDef) :
    ∃ C D : Matrix n n ℂ, C * D = 1 ∧ D * C = 1 ∧ C * K * Cᴴ = 1 ∧
      ∀ E : Matrix n n ℂ, Commute K E → Commute C E ∧ Commute D E := by
  have hs : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self _ hK.posSemidef.nonneg
  have hsH : (CFC.sqrt K)ᴴ = CFC.sqrt K :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)).isHermitian
  have hdet : IsUnit (CFC.sqrt K).det := by
    have h1 : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK.isUnit
    rw [← hs, det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  have h1 : (CFC.sqrt K)⁻¹ * CFC.sqrt K = 1 := nonsing_inv_mul _ hdet
  have h2 : CFC.sqrt K * (CFC.sqrt K)⁻¹ = 1 := mul_nonsing_inv _ hdet
  refine ⟨(CFC.sqrt K)⁻¹, CFC.sqrt K, h1, h2, ?_, fun E hE => ?_⟩
  · rw [conjTranspose_nonsing_inv, hsH]
    calc (CFC.sqrt K)⁻¹ * K * (CFC.sqrt K)⁻¹
        = (CFC.sqrt K)⁻¹ * (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt K)⁻¹ := by rw [hs]
      _ = (CFC.sqrt K)⁻¹ * CFC.sqrt K * (CFC.sqrt K * (CFC.sqrt K)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.one_mul]
  · have hc : Commute (CFC.sqrt K) E := by
      rw [CFC.sqrt_eq_cfc]
      exact hE.cfc_nnreal _
    refine ⟨?_, hc⟩
    change (CFC.sqrt K)⁻¹ * E = E * (CFC.sqrt K)⁻¹
    calc (CFC.sqrt K)⁻¹ * E = (CFC.sqrt K)⁻¹ * E * (CFC.sqrt K * (CFC.sqrt K)⁻¹) := by
          rw [h2, Matrix.mul_one]
      _ = (CFC.sqrt K)⁻¹ * (E * CFC.sqrt K) * (CFC.sqrt K)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt K)⁻¹ * (CFC.sqrt K * E) * (CFC.sqrt K)⁻¹ := by rw [hc.eq]
      _ = E * (CFC.sqrt K)⁻¹ := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end Matrix
