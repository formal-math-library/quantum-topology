/-
A space with compatible local parametrisations admits a complete metric with prescribed curvatures.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.ParamAtlas

/-!
# Complete metrics from local parametrisations

* `Riemannian.ParamAtlas.admits`: a Hausdorff space with countably many parametrisations whose
  metrics have their sectional curvatures in `K` admits a complete metric with curvatures in `K`,
  as soon as a proper function on the space is `C¹` in the parameters with derivative bounded by
  the norms of the metrics.
-/

open scoped Manifold ContDiff

namespace Riemannian

namespace ParamAtlas

/-- A Hausdorff space with countably many local parametrisations by open subsets of `ℝⁿ`, with
compatible metrics whose sectional curvatures lie in `K`, admits a complete metric with
curvatures in `K` as soon as it carries a function `β` with compact sublevel sets that, read in
each parametrisation, is `C¹` with derivative bounded by the norm of the metric. -/
theorem admits {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    (P : ParamAtlas n X) [Countable P.ι] {K : Set ℝ}
    (hK : ∀ a, ∀ y ∈ P.dom a, ∀ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
      sectionalCurvature (P.metric a) y u v ∈ K)
    (β : X → ℝ) (hβ : ∀ a, ContDiffOn ℝ 1 (β ∘ P.param a) (P.dom a))
    (hβ' : ∀ a, ∀ y ∈ P.dom a, ∀ v, |fderiv ℝ (β ∘ P.param a) y v| ≤ √(P.metric a y v v))
    (hproper : ∀ c : ℝ, IsCompact {x | β x ≤ c}) :
    AdmitsCompleteMetricWithCurvatureIn n X K := by
  have := P.secondCountableTopology
  refine LocalModels.admits P.chart (fun j => P.metric j.1) P.exists_mem_chart_source
    P.contDiffOn_chart_symm_trans
    (fun j => (P.contDiffOn_metric j.1).mono (P.chart_target_subset j))
    (fun j y hy => P.symm j.1 y (P.chart_target_subset j hy))
    (fun j y hy => P.pos j.1 y (P.chart_target_subset j hy))
    (fun i j x hx hx' u v => P.metric_compat i j hx hx' u v)
    (fun j y hy => hK j.1 y (P.chart_target_subset j hy)) ?_
  intro cs m G hatlas hG
  -- the preferred chart at a point is one of the charts of the parametrisations
  have hchart : ∀ x : X, ∃ j, P.chart j = chartAt (EuclideanSpace ℝ (Fin n)) x := by
    intro x
    have := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
    rw [hatlas] at this
    exact this
  have hβm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 β := by
    intro x
    obtain ⟨j, hj⟩ := hchart x
    have hx : x ∈ (P.chart j).source := hj ▸ mem_chart_source _ x
    have hc : ContMDiffOn (𝓡 n) (𝓡 n) 1 (P.chart j) (P.chart j).source := by
      rw [hj]
      exact (contMDiffOn_chart (n := ∞)).of_le (by simp)
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 ((β ∘ P.param j.1) ∘ P.chart j) (P.chart j).source :=
      (hβ j.1).contMDiffOn.comp hc fun z hz =>
        P.chart_target_subset j ((P.chart j).map_source hz)
    have h2 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 β (P.chart j).source :=
      h1.congr fun z hz => by simp [P.param_chart j hz]
    exact h2.contMDiffAt ((P.chart j).open_source.mem_nhds hx)
  refine IsComplete.of_lipschitz_proper G β hβm ?_ hproper
  intro x v
  obtain ⟨j, hj⟩ := hchart x
  have hx : x ∈ (P.chart j).source := hj ▸ mem_chart_source _ x
  have hy : P.chart j x ∈ (P.chart j).target := (P.chart j).map_source hx
  have hd : (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) β x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      fderiv ℝ (β ∘ P.param j.1) (P.chart j x) := by
    rw [LocalModels.mfderiv_eq_fderiv_comp_symm ((hβm x).mdifferentiableAt (by simp)), ← hj,
      P.coe_chart_symm]
  have hGx : G.inner x = P.metric j.1 (P.chart j x) := by
    rw [← hG j _ hy, hj]
    exact (LocalModels.chartMetric_chartAt G.inner x).symm
  rw [hGx]
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => |A v|) hd).trans_le
    (hβ' j.1 _ (P.chart_target_subset j hy) v)

end ParamAtlas

end Riemannian
