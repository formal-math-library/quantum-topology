/-
Derivatives of the orthonormal bases on a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.FlagRow
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Variation

/-!
# Derivatives of the orthonormal bases on a permutohedron

The derivatives of the rows of `StatementNotions.KhovanovFlow.unitCoord` in the directions along the
permutohedron are a variation of the rows in the sense of
`StatementNotions.KhovanovFlow.sum_sum_mul_variation`.
-/

open Finset
open scoped ContDiff

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {lam p q δ : ι → ℝ} {B S T U : Finset ι}
  {c d : ι} {i j : ℕ} (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
include hlam hp

theorem hasFDerivAt_row (hc : c ∈ S) (i : ℕ) :
    HasFDerivAt (fun p => row (unitCoord lam S p) S i c)
      (fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p) p :=
  ((contDiffAt_row hlam hp hc i).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of the matrix. -/
theorem fderiv_jacobi (i j : ℕ) (δ : ι → ℝ) :
    fderiv ℝ (fun p => jacobi lam (unitCoord lam S p) S i j) p δ =
      ∑ c ∈ S, lam c * (fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p δ *
        row (unitCoord lam S p) S j c + row (unitCoord lam S p) S i c *
          fderiv ℝ (fun p => row (unitCoord lam S p) S j c) p δ) := by
  have h := HasFDerivAt.fun_sum fun c (hc : c ∈ S) =>
    ((hasFDerivAt_row hlam hp hc i).fun_mul (hasFDerivAt_row hlam hp hc j)).const_mul (lam c)
  unfold jacobi
  rw [h.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  exact sum_congr rfl fun c _ => by ring

/-- The derivative of the matrix with orthonormal columns, in a direction along the
permutohedron. -/
theorem sum_fderiv_row (hδ : ∑ i ∈ S, δ i = 0) (hc : c ∈ S) (hd : d ∈ S) :
    ∑ i ∈ range S.card, (fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p δ *
      row (unitCoord lam S p) S i d + row (unitCoord lam S p) S i c *
        fderiv ℝ (fun p => row (unitCoord lam S p) S i d) p δ) = 0 := by
  have h := HasFDerivAt.fun_sum fun i (_ : i ∈ range S.card) =>
    (hasFDerivAt_row hlam hp hc i).fun_mul (hasFDerivAt_row hlam hp hd i)
  have h' := hp.fderiv_eq_zero (f := fun p => ∑ i ∈ range S.card, row (unitCoord lam S p) S i c *
    row (unitCoord lam S p) S i d - if c = d then 1 else 0) (h.sub_const _).differentiableAt
      (fun q hq => ?_) hδ
  · rw [(h.sub_const _).fderiv] at h'
    rw [← h']
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    exact sum_congr rfl fun c _ => by ring
  · rw [sum_col_mul_col (fun i hi j hj => sum_row_unitCoord hlam hq hi hj) hc hd, sub_self]

end StatementNotions.KhovanovFlow
