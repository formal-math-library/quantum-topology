import Canon.Lemmas.Topology.TorusChain.Smooth

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" m:max => EuclideanSpace ℝ (Fin m)

namespace StandardSurface.TorusChain.CurveRow

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- Near a point of its source, a chart of `Y2` reads `proj` as a translation. -/
theorem chart_proj_eventually (y₀ : Y2) {w₀ : 𝔼 2} (h : proj w₀ ∈ (chartAt (𝔼 2) y₀).source) :
    ∃ c : 𝔼 2, ∀ᶠ w in 𝓝 w₀, chartAt (𝔼 2) y₀ (proj w) = w + c := by
  obtain ⟨c, hc⟩ := trans2_eventuallyEq 0 0 (ctr y₀.1) (ctr y₀.2) (z := w₀ - pt 0 0) (by
    rw [← proj_eq_symm]
    exact h)
  refine ⟨c - pt 0 0, ?_⟩
  have ht : Tendsto (fun w : 𝔼 2 => w - pt 0 0) (𝓝 w₀) (𝓝 (w₀ - pt 0 0)) :=
    (continuous_sub_right _).tendsto w₀
  filter_upwards [ht.eventually hc] with w hw
  rw [proj_eq_symm 0 0]
  change (chart2 (ctr y₀.1) (ctr y₀.2) ∘ (chart2 0 0).symm) (w - pt 0 0) = _
  rw [hw]
  abel

end StandardSurface.TorusChain.CurveRow
