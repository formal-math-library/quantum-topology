/-
The identity theorem for holomorphic maps of Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Holomorphic maps that agree near a point

Two holomorphic maps of Riemann surfaces that agree near a point agree on its component: the
points near which they agree form an open set, closed by the identity theorem in charts.

## Main results

* `StableMappingClass.Moduli.apply_eq_of_eventuallyEq`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- **Maps agreeing near a point agree on its component.** -/
theorem apply_eq_of_eventuallyEq {f g : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {x₀ : X} (h : f =ᶠ[𝓝 x₀] g) {x : X}
    (hx : x ∈ connectedComponent x₀) : f x = g x := by
  obtain ⟨S, hS⟩ : ∃ S, S = {y | f =ᶠ[𝓝 y] g} := ⟨_, rfl⟩
  have hopen : IsOpen S := hS ▸ isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun q hq => ?_
    have hqe : f q = g q := closure_minimal (fun y hy => (hS.le hy : f =ᶠ[𝓝 y] g).eq_of_nhds)
      (isClosed_eq hf.continuous hg.continuous) hq
    set c := chartAt ℂ q
    set d := chartAt ℂ (f q)
    have hev : ∀ᶠ z in 𝓝 q, z ∈ c.source ∧ f z ∈ d.source ∧ g z ∈ d.source := by
      refine (c.open_source.eventually_mem (mem_chart_source ℂ q)).and ?_
      exact (hf.continuous.continuousAt.eventually_mem
        (d.open_source.mem_nhds (mem_chart_source ℂ _))).and
        (hg.continuous.continuousAt.eventually_mem
          (d.open_source.mem_nhds (hqe ▸ mem_chart_source ℂ (f q))))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((c.open_target.eventually_mem (mem_chart_target ℂ q)).and
        ((c.tendsto_symm (mem_chart_source ℂ q)).eventually hev))
    have han : ∀ k : X → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k →
        (∀ z ∈ ball (c q) ρ, k (c.symm z) ∈ d.source) →
        AnalyticOnNhd ℂ (d ∘ k ∘ c.symm) (ball (c q) ρ) := fun k hk hks => by
      refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_)
        isOpen_ball
      refine mdifferentiableAt_iff_differentiableAt.1 ?_
      exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (hks z hz)).comp (c.symm z)
        (hk _)).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q) (hball z hz).1)
    obtain ⟨p, ⟨hp₁, hp₂⟩, hpS⟩ := mem_closure_iff.1 hq _
      (c.isOpen_inter_preimage isOpen_ball) ⟨mem_chart_source ℂ q, mem_ball_self hρ⟩
    have heq : (d ∘ f ∘ c.symm) =ᶠ[𝓝 (c p)] (d ∘ g ∘ c.symm) := by
      have h' := (c.tendsto_symm hp₁).eventually (hS.le hpS : f =ᶠ[𝓝 p] g)
      exact h'.mono fun z hz => congrArg d hz
    have hall := (han f hf fun z hz => (hball z hz).2.2.1).eqOn_of_preconnected_of_eventuallyEq
      (han g hg fun z hz => (hball z hz).2.2.2) (convex_ball _ _).isPreconnected hp₂ heq
    rw [hS]
    filter_upwards [(c.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ q, mem_ball_self hρ⟩] with z hz
    obtain ⟨hzs, hzb⟩ := hz
    have h₁ := (hball _ hzb).2.2
    rw [c.left_inv hzs] at h₁
    refine d.injOn h₁.1 h₁.2 ?_
    simpa [c.left_inv hzs] using hall hzb
  have hxS : x ∈ S := IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (hS ▸ h) hx
  exact (hS.le hxS : f =ᶠ[𝓝 x] g).eq_of_nhds

end StableMappingClass.Moduli
