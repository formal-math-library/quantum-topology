/-
The inverse of a smooth metric is smooth.
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Riemannian.CurvatureTensor

/-!
# Smoothness of the inverse metric

## Main statements

* `Published3.Riemannian.contDiffOn_inverseMetric`: the components `g^ij` of the inverse of a smooth
  metric are smooth.
-/

namespace Published3.Riemannian

open scoped ContDiff

open _root_.Riemannian (IsMetricOn)

/-- The determinant of a smooth family of matrices is smooth. -/
theorem contDiffOn_det {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    [DecidableEq κ] {A : E → Matrix κ κ ℝ} {U : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U) : ContDiffOn ℝ ∞ (fun y => (A y).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hA _ _)

/-- The inverse of a smooth family of invertible matrices is smooth. -/
theorem contDiffOn_matrix_inv {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    [DecidableEq κ] {A : E → Matrix κ κ ℝ} {U : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U) (h0 : ∀ y ∈ U, (A y).det ≠ 0) (i j : κ) :
    ContDiffOn ℝ ∞ (fun y => (A y)⁻¹ i j) U := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((contDiffOn_det hA).inv h0).mul (contDiffOn_det fun k l => ?_)
  by_cases h : k = j
  · subst h
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using hA k l

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The components of the inverse metric are smooth. -/
theorem contDiffOn_inverseMetric (h : IsMetricOn g U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => inverseMetric g y i j) U :=
  contDiffOn_matrix_inv
    (fun _ _ => (h.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    (fun y hy => det_metric_ne_zero (h.symm y) (h.pos y hy)) i j

end Published3.Riemannian
