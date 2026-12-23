/-
The identity theorem for holomorphic maps to complex manifolds.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The identity theorem for holomorphic maps

## Main result

* `Manifold.eqOn_of_mdifferentiableOn`: two holomorphic maps from a connected part of the plane to a
  complex manifold which agree near one point are equal.
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- **The identity theorem** for holomorphic maps from a part of the plane to a complex manifold. -/
theorem eqOn_of_mdifferentiableOn {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {f f' : ℂ → X}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) f O) (hf' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) f' O) {z₀ : ℂ}
    (hz₀ : z₀ ∈ O) (h : f =ᶠ[𝓝 z₀] f') : EqOn f f' O := by
  have hm {k : ℂ → X} (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) k O) {z} (hz : z ∈ O) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) k z := (hk z hz).mdifferentiableAt (hO.mem_nhds hz)
  have hs := hc.subset_of_closure_inter_subset (u := {z | f =ᶠ[𝓝 z] f'})
    isOpen_setOfPred_eventually_nhds ⟨z₀, hz₀, h⟩ fun z hz => ?_
  · exact fun z hz => (hs hz).self_of_nhds
  obtain ⟨hz, hzO⟩ := hz
  have h1 := mem_closure_iff_frequently.1 hz
  have h2 : f z = f' z := tendsto_nhds_unique_of_frequently_eq (hm hf hzO).continuousAt
    (hm hf' hzO).continuousAt (h1.mono fun w hw => hw.self_of_nhds)
  -- the two maps in a chart
  set e := chartAt E (f z)
  have he {k : ℂ → X} (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) k O) (hkz : k z ∈ e.source) :
      ∀ᶠ w in 𝓝 z, w ∈ O ∧ k w ∈ e.source :=
    (hO.eventually_mem hzO).and ((hm hk hzO).continuousAt.eventually
      (e.open_source.mem_nhds hkz))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((he hf (mem_chart_source E (f z))).and (he hf' (h2 ▸ mem_chart_source E (f z))))
  have ha {k : ℂ → X} (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) k O)
      (hb : ∀ w ∈ ball z ε, w ∈ O ∧ k w ∈ e.source) : AnalyticOnNhd ℂ (e ∘ k) (ball z ε) :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas E (f z))
        (hb w hw).2).comp w (hm hk (hb w hw).1))).differentiableWithinAt) isOpen_ball
  obtain ⟨w, hw, hwε⟩ := (h1.and_eventually (ball_mem_nhds z hε)).exists
  have h3 : EqOn (e ∘ f) (e ∘ f') (ball z ε) :=
    (ha hf fun w hw => (hball w hw).1).eqOn_of_preconnected_of_eventuallyEq
      (ha hf' fun w hw => (hball w hw).2) (convex_ball z ε).isPreconnected hwε
        (hw.mono fun w hw => congrArg e hw)
  filter_upwards [ball_mem_nhds z hε] with w hw
  exact e.injOn (hball w hw).1.2 (hball w hw).2.2 (h3 hw)

end Manifold
