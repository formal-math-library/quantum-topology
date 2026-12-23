/-
Metrics on the torus that come from periodic metrics on Euclidean space.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Riemannian.LocalModels

/-!
# Periodic metrics

A metric on `ℝᵈ` with periodic coefficients is the pull-back of a metric on the torus `ℝᵈ / ℤᵈ`.

* `Published3.Riemannian.periodicMetric`: the metric on the torus.
* `Published3.Riemannian.chartMetric_periodicMetric`: its expression in the charts of the torus.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open Manifold Manifold.FlatTorus
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Riemannian

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- The metric on the torus `ℝᵈ / ℤᵈ` whose pull-back to `ℝᵈ` is the periodic metric `G`. -/
noncomputable def periodicMetric (hG : ContDiff ℝ ∞ G) (hs : ∀ y u v, G y u v = G y v u)
    (hp : ∀ y u, u ≠ 0 → 0 < G y u u) (hper : ∀ x y, proj x = proj y → G x = G y) :
    ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun q : FlatTorus d => TangentSpace (𝓡 d) q) where
  inner q := G (lift q)
  symm q := hs _
  pos q := hp _
  isVonNBounded q := _root_.Riemannian.LocalModels.isVonNBounded_setOf_lt_one _ (hp (lift q))
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hc : ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∞
        (fun y => G (chartAt (EuclideanSpace ℝ (Fin d)) x y)) x :=
      hG.contMDiff.contMDiffAt.comp x
        ((contMDiffOn_chart (I := 𝓡 d) (n := ∞)).contMDiffAt
          ((chartAt (EuclideanSpace ℝ (Fin d)) x).open_source.mem_nhds (mem_chart_source _ x)))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin d)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    have hl : G (lift y) = G (chartAt (EuclideanSpace ℝ (Fin d)) x y) := hper _ _ <| by
      rw [proj_lift]
      exact (proj_extChartAt x (by simpa using hy)).symm
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy,
      fderiv_chart_transition hy (mem_chart_source _ y), hl]
    rfl

/-- In every chart of the torus the metric is the periodic metric of `ℝᵈ`. -/
theorem chartMetric_periodicMetric (hG : ContDiff ℝ ∞ G) (hs : ∀ y u v, G y u v = G y v u)
    (hp : ∀ y u, u ≠ 0 → 0 < G y u u) (hper : ∀ x y, proj x = proj y → G x = G y)
    {e : OpenPartialHomeomorph (FlatTorus d) (EuclideanSpace ℝ (Fin d))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) (FlatTorus d)) :
    chartMetric (periodicMetric hG hs hp hper).inner e = G := by
  obtain ⟨q, rfl⟩ : ∃ q : FlatTorus d, chartAt (EuclideanSpace ℝ (Fin d)) q = e := he
  have hsymm : ((chartAt (EuclideanSpace ℝ (Fin d)) q).symm :
      EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj := by
    funext z
    simpa only [extChartAt, mfld_simps] using extChartAt_symm_apply q z
  funext y
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  unfold chartMetric
  rw [hsymm]
  simp only [mfderiv_proj]
  exact congrArg (fun B => B v w) (hper _ _ (proj_lift _))

end Published3.Riemannian
