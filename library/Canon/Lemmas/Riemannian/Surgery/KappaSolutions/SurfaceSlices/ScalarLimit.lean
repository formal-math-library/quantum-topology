/-
Lower bounds of the scalar curvature of surfaces pass to smooth limits.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit
import Canon.Lemmas.Riemannian.Global.ChartFormula

/-!
# The scalar curvature of limits of surfaces

* `Riemannian.le_scal_of_tendstoNear`: if metrics of a surface converge with two derivatives
  and have scalar curvature at least `δ`, so has the limit.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {H : Type*} [TopologicalSpace H] [ChartedSpace (Space 2) H] [IsManifold (𝓡 2) ∞ H]

/-- A lower bound of the scalar curvature of surfaces passes to `C²` limits. -/
theorem le_scal_of_tendstoNear
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (Space 2) (fun x : H => TangentSpace (𝓡 2) x))
    (gH : ℕ → ContMDiffRiemannianMetric (𝓡 2) ∞ (Space 2)
      (fun x : H => TangentSpace (𝓡 2) x))
    (hconv : ∀ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ H, ∀ y ∈ c.target,
      SmoothConvergence.TendstoNear atTop (fun k => chartMetric (gH k).inner c)
        (chartMetric g.inner c) y)
    {δ : ℝ} (hδ : ∀ k x, δ ≤ Global.scal (gH k) x) (x : H) : δ ≤ Global.scal g x := by
  set c := chartAt (Space 2) x
  have hc : c ∈ atlas (Space 2) H := chart_mem_atlas _ x
  set y := Global.chartPt (n := 2) x
  have hy : y ∈ c.target := Global.chartPt_mem x
  have hT := hconv c (IsManifold.subset_maximalAtlas hc) y hy
  set b : Module.Basis (Fin 2) ℝ (Space 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hli : LinearIndependent ℝ ![b 0, b 1] := by
    have e : ![b 0, b 1] = ⇑b := by
      ext i : 1
      fin_cases i <;> rfl
    rw [e]
    exact b.linearIndependent
  have hg := isMetricOn_chartMetric g hc
  have hlim := IsMetricOn.tendsto_sectionalCurvature
    (Eventually.of_forall fun k => ⟨isMetricOn_chartMetric (gH k) hc, hy⟩) hg hy hT.tendsto_apply
    hT.fderiv.tendsto_apply hT.fderiv.fderiv.tendsto_apply hli
  rw [Coord.sectionalCurvature_eq_half_scal hg hy hli] at hlim
  have h2 : δ / 2 ≤ Coord.scal (chartMetric g.inner c) y / 2 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    rw [Coord.sectionalCurvature_eq_half_scal (isMetricOn_chartMetric (gH k) hc) hy hli]
    have := hδ k x
    rw [Global.scal_eq (gH k) hc (mem_chart_source _ x)] at this
    exact div_le_div_of_nonneg_right this two_pos.le
  rw [Global.scal_eq g hc (mem_chart_source _ x)]
  show δ ≤ Coord.scal (chartMetric g.inner c) y
  linarith

end Riemannian
