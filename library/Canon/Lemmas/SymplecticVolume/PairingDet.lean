/-
The determinant of a pairing on the cohomology of a self-dual three-term complex.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Basic

/-!
# Self-dual three-term complexes

For a complex `ℝⁿ → ℝᵐ → ℝⁿ` with maps `d₀`, `d₁` and a matrix `M` of determinant `±1` that
exchanges the complex with its transpose, a frame made of the coboundaries, of cocycles `h` and
of any right inverse of `d₁` has the square of its determinant equal, up to sign, to the
determinant of the pairing `hᵀ M h`.  This is the comparison of a symplectic volume with a
torsion, in linear algebra.

## Main statements

* `Matrix.sq_det_frame_eq_abs_det_cocyclePairing`: the comparison.
-/

namespace Matrix

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- Let `d₁ d₀ = 0`, `d₀ᵀ M = d₁`, `M d₀ = -d₁ᵀ` and `|det M| = 1`, let the columns of `h` be
cocycles, `d₁ h = 0`, and let `d₁ s = 1`.  Then the square of the determinant of the columns of
`d₀`, `h` and `s` together is the absolute value of the determinant of the pairing `hᵀ M h`. -/
theorem sq_det_frame_eq_abs_det_cocyclePairing (d₀ : Matrix ι ν ℝ) (d₁ : Matrix ν ι ℝ)
    (M : Matrix ι ι ℝ) (h : Matrix ι κ ℝ) (s : Matrix ι ν ℝ) (e : (ν ⊕ κ) ⊕ ν ≃ ι)
    (hd : d₁ * d₀ = 0) (hl : d₀ᵀ * M = d₁) (hr : M * d₀ = -d₁ᵀ) (hM : |M.det| = 1)
    (hh : d₁ * h = 0) (hs : d₁ * s = 1) :
    ((fromCols (fromCols d₀ h) s).submatrix id e.symm).det ^ 2 = |(hᵀ * M * h).det| := by
  set T := fromCols (fromCols d₀ h) s with hT
  have hpair : Tᵀ * M * T =
      fromBlocks (fromBlocks 0 0 0 (hᵀ * M * h)) (fromRows (1 : Matrix ν ν ℝ) (hᵀ * M * s))
        (fromCols (-1 : Matrix ν ν ℝ) (sᵀ * M * h)) (sᵀ * M * s) := by
    have a₁ : d₀ᵀ * M * d₀ = 0 := by rw [hl, hd]
    have a₂ : d₀ᵀ * M * h = 0 := by rw [hl, hh]
    have a₃ : hᵀ * M * d₀ = 0 := by
      rw [Matrix.mul_assoc, hr, Matrix.mul_neg, ← transpose_mul, hh, transpose_zero, neg_zero]
    have a₄ : d₀ᵀ * M * s = 1 := by rw [hl, hs]
    have a₅ : sᵀ * M * d₀ = -1 := by
      rw [Matrix.mul_assoc, hr, Matrix.mul_neg, ← transpose_mul, hs, transpose_one]
    simp only [hT, transpose_fromCols, fromRows_mul, mul_fromCols, a₁, a₂, a₃, a₄, a₅]
    ext ((a | a) | a) ((b | b) | b) <;> rfl
  have hdetpair : |(Tᵀ * M * T).det| = |(hᵀ * M * h).det| := by
    rw [hpair]
    set σ : (ν ⊕ κ) ⊕ ν ≃ (ν ⊕ κ) ⊕ ν :=
      (Equiv.sumAssoc ν κ ν).trans ((Equiv.sumComm ν (κ ⊕ ν)).trans
        (Equiv.sumCongr (Equiv.sumComm κ ν) (Equiv.refl ν))) with hσ
    set P := fromBlocks (fromBlocks 0 0 0 (hᵀ * M * h)) (fromRows (1 : Matrix ν ν ℝ) (hᵀ * M * s))
        (fromCols (-1 : Matrix ν ν ℝ) (sᵀ * M * h)) (sᵀ * M * s) with hP
    have hQ : P.submatrix id σ.symm =
        fromBlocks (fromBlocks 1 0 (hᵀ * M * s) (hᵀ * M * h)) 0
          (fromCols (sᵀ * M * s) (sᵀ * M * h)) (-1) := by
      ext ((a | a) | a) ((b | b) | b) <;> simp [hP, hσ]
    have hperm : |P.det| = |(P.submatrix id σ.symm).det| := by
      rw [det_permute' σ.symm P, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h' | h' <;> simp [h']
    rw [hperm, hQ, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_neg]
    simp [abs_mul]
  have hfull : (T.submatrix id e.symm)ᵀ * M * T.submatrix id e.symm =
      (Tᵀ * M * T).submatrix e.symm e.symm := by
    ext i j
    simp [mul_apply, Finset.sum_mul]
  have h' := congrArg (fun N => |det N|) hfull
  simp only [det_mul, det_transpose, det_submatrix_equiv_self, abs_mul, hM, mul_one,
    hdetpair] at h'
  rw [← sq, sq_abs] at h'
  exact h'

end Matrix
