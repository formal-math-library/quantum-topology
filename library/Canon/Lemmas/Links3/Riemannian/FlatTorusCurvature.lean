/-
The curvature of the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.RicciFlow

/-!
# The flat torus is flat

In the charts of the torus `ℝᵈ / ℤᵈ` the flat metric is the constant inner product of `ℝᵈ`, so its
curvature vanishes and the constant family is a Ricci flow.

* `Published3.FlatTorus.chartMetric_eq`: the coordinate expression.
* `Published3.FlatTorus.curvatureNorm_eq_zero`, `Published3.FlatTorus.ricciTensor_eq_zero`.
* `Published3.FlatTorus.isRicciFlowOn_const`: the constant Ricci flow.
-/

open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.FlatTorus

open Manifold Manifold.FlatTorus

variable {d : ℕ}

/-- In a chart of the torus the flat metric is the inner product of `ℝᵈ`. -/
theorem chartMetric_eq {e : OpenPartialHomeomorph (FlatTorus d) (EuclideanSpace ℝ (Fin d))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) (FlatTorus d)) :
    chartMetric (metric d).inner e = fun _ => innerSL ℝ := by
  obtain ⟨q, rfl⟩ : ∃ q : FlatTorus d, chartAt (EuclideanSpace ℝ (Fin d)) q = e := by
    obtain ⟨q, hq⟩ := he
    exact ⟨q, hq⟩
  have hsymm : ((chartAt (EuclideanSpace ℝ (Fin d)) q).symm :
      EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj := by
    funext z
    simpa only [extChartAt, mfld_simps] using extChartAt_symm_apply q z
  funext y
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  unfold chartMetric
  rw [hsymm]
  simp only [mfderiv_proj]
  rfl

/-- A metric with constant coefficients has vanishing curvature tensor. -/
theorem curvature_const (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (y u v w : EuclideanSpace ℝ (Fin d)) : Riemannian.curvature (fun _ => B) y u v w = 0 := by
  simp [Riemannian.curvature, Riemannian.christoffel, Riemannian.christoffelLower]

/-- The flat torus has `|Rm| = 0`. -/
theorem curvatureNorm_eq_zero (q : FlatTorus d) : Riemannian.curvatureNorm (metric d) q = 0 := by
  simp [Riemannian.curvatureNorm, Riemannian.curvatureNormSq, chartMetric_eq (chart_mem_atlas _ q),
    curvature_const]

/-- The flat torus has vanishing Ricci tensor. -/
theorem ricciTensor_eq_zero (q : FlatTorus d) (v w : TangentSpace (𝓡 d) q) :
    Riemannian.ricciTensor (metric d) q v w = 0 := by
  rw [Riemannian.ricciTensor, chartMetric_eq (chart_mem_atlas _ q)]
  exact Finset.sum_eq_zero fun i _ => congrArg (fun u : EuclideanSpace ℝ (Fin d) => u i)
    (curvature_const (innerSL ℝ) _ _ _ _)

/-- The flat metric of the torus, at all times of an interval, is a Ricci flow. -/
theorem isRicciFlowOn_const {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) :
    Riemannian.IsRicciFlowOn (fun _ => metric d) I where
  ordConnected := hI
  nontrivial := hI'
  contDiffOn_chartMetric e he := by
    simp only [chartMetric_eq he]
    exact contDiffOn_const
  derivWithin_inner t _ q v w := by
    simp [ricciTensor_eq_zero]

end Published3.FlatTorus
