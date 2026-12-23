/-
Simultaneous diagonalisation of a positive definite and a symmetric matrix.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Simultaneous diagonalisation of two quadratic forms

A positive definite matrix `G` and a symmetric matrix `S` become the identity and a diagonal
matrix in one basis. The numbers on the diagonal are the eigenvalues of `G⁻¹ * S`, so they compute
the traces of its powers and bound `S` from below against `G`.

* `Riemannian.ThreeDim.exists_congr_one_diagonal`: the basis.
* `Riemannian.ThreeDim.trace_pow_inv_mul`: the traces of the powers of `G⁻¹ * S`.
* `Riemannian.ThreeDim.le_of_posSemidef_sub`: a lower bound of `S` by a multiple of `G` bounds
  the numbers on the diagonal.
-/

open Matrix

namespace Riemannian

namespace ThreeDim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G S P : Matrix ι ι ℝ} {d : ι → ℝ}

/-- A symmetric real matrix is diagonal in an orthonormal basis. -/
theorem exists_orthogonal_diagonal (hS : S.IsSymm) :
    ∃ (V : Matrix ι ι ℝ) (d : ι → ℝ), Vᵀ * V = 1 ∧ Vᵀ * S * V = diagonal d := by
  have hS' : S.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    using hS.eq
  refine ⟨hS'.eigenvectorUnitary, hS'.eigenvalues, ?_, ?_⟩
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS'.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS'.conjStarAlgAut_star_eigenvectorUnitary

/-- A positive definite matrix is the identity and a symmetric one diagonal in a common basis. -/
theorem exists_congr_one_diagonal (hG : G.PosDef) (hS : S.IsSymm) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), Pᵀ * G * P = 1 ∧ Pᵀ * S * P = diagonal d := by
  have hGs : G.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      hG.isHermitian
  obtain ⟨U, a, hU, ha⟩ := exists_orthogonal_diagonal hGs
  have hapos : ∀ i, 0 < a i := fun i => by
    have hUi : IsUnit U := IsUnit.of_mul_eq_one_right Uᵀ hU
    have h1 := hG.conjTranspose_mul_mul_same (B := U) (Matrix.mulVec_injective_iff_isUnit.2 hUi)
    rw [conjTranspose_eq_transpose_of_trivial, ha] at h1
    exact posDef_diagonal_iff.1 h1 i
  let Q : Matrix ι ι ℝ := U * diagonal fun i => (√(a i))⁻¹
  have hQ : Qᵀ * G * Q = 1 := by
    have : Qᵀ * G * Q = diagonal (fun i => (√(a i))⁻¹) * (Uᵀ * G * U) *
        diagonal fun i => (√(a i))⁻¹ := by
      simp [Q, transpose_mul, mul_assoc]
    rw [this, ha, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have hs := Real.sqrt_pos.2 (hapos i)
    field_simp
    exact (Real.sq_sqrt (hapos i).le).symm
  obtain ⟨V, d, hV, hd⟩ := exists_orthogonal_diagonal (S := Qᵀ * S * Q) (by
    simp [Matrix.IsSymm, transpose_mul, hS.eq, mul_assoc])
  refine ⟨Q * V, d, ?_, ?_⟩
  · have : (Q * V)ᵀ * G * (Q * V) = Vᵀ * (Qᵀ * G * Q) * V := by simp [transpose_mul, mul_assoc]
    rw [this, hQ, mul_one, hV]
  · rw [← hd]
    simp [transpose_mul, mul_assoc]

/-- The inverse of `G` in a basis that makes it the identity. -/
theorem inv_eq_mul_transpose (hG : Pᵀ * G * P = 1) : G⁻¹ = P * Pᵀ := by
  refine Matrix.inv_eq_left_inv ?_
  have h : P * (Pᵀ * G) = 1 := mul_eq_one_comm.1 hG
  rwa [← mul_assoc] at h

/-- The powers of `G⁻¹ * S` in a common diagonalising basis. -/
theorem pow_inv_mul_mul (hG : Pᵀ * G * P = 1) (hS : Pᵀ * S * P = diagonal d) (k : ℕ) :
    (G⁻¹ * S) ^ k * P = P * diagonal (d ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : G⁻¹ * S * P = P * diagonal d := by
      rw [inv_eq_mul_transpose hG, ← hS]
      simp [mul_assoc]
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, diagonal_mul_diagonal, pow_succ']
    rfl

/-- The trace of a power of `G⁻¹ * S` is the sum of the powers on the diagonal. -/
theorem trace_pow_inv_mul (hG : Pᵀ * G * P = 1) (hS : Pᵀ * S * P = diagonal d) (k : ℕ) :
    ((G⁻¹ * S) ^ k).trace = ∑ i, d i ^ k := by
  have h : P * (Pᵀ * G) = 1 := mul_eq_one_comm.1 hG
  calc ((G⁻¹ * S) ^ k).trace = ((G⁻¹ * S) ^ k * P * (Pᵀ * G)).trace := by
        rw [mul_assoc, h, mul_one]
    _ = (P * diagonal (d ^ k) * (Pᵀ * G)).trace := by rw [pow_inv_mul_mul hG hS]
    _ = (Pᵀ * G * P * diagonal (d ^ k)).trace := by rw [Matrix.trace_mul_comm, ← mul_assoc]
    _ = ∑ i, d i ^ k := by simp [hG, Matrix.trace_diagonal]

/-- A lower bound of `S` by `c • G` bounds the numbers on the diagonal from below. -/
theorem le_of_posSemidef_sub (hG : Pᵀ * G * P = 1) (hS : Pᵀ * S * P = diagonal d) {c : ℝ}
    (h : (S - c • G).PosSemidef) (i : ι) : c ≤ d i := by
  have h1 := h.conjTranspose_mul_mul_same P
  rw [conjTranspose_eq_transpose_of_trivial,
    show Pᵀ * (S - c • G) * P = Pᵀ * S * P - c • (Pᵀ * G * P) by
      simp [mul_sub, sub_mul], hG, hS] at h1
  simpa using h1.diag_nonneg (i := i)

end ThreeDim

end Riemannian
