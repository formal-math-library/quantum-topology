/-
The flows at the edge of a compact side, compared with isolating blocks.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Published3.Dynamics.IsolatingBlock
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Edge flows and isolating blocks

The edge flows of the proofs are the flows with an isolating block whose boundary they cross at a
rate proportional to the function that divides it, up to a positive factor.  If the boundary is
divided by the rate itself, these are the isolating blocks that the trajectories touch from outside
in second order.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published3.Links.EdgeFlow

open Canon Canon.Sutured Published3.Dynamics

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}

/-- An edge flow is a flow with an isolating block that it enters and leaves at a rate proportional
to `s`, up to a positive factor, and whose zeros of `s` on the boundary it crosses with `s`
increasing. -/
theorem isEdgeFlow_iff : IsEdgeFlow h s X φ ↔
    IsIsolatingBlock (fun x => X x) h s ∧ IsFlowOf φ X ∧
      (∃ c : N → ℝ, Continuous c ∧ ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x)) ∧
      ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x := by
  constructor
  · intro H
    obtain ⟨c, hc, hr⟩ := H.rate_edge
    refine ⟨?_, H.isFlow, H.rate_edge, H.rate_sign⟩
    exact
    { contMDiff_field := H.contMDiff_field
      contMDiff_region := H.side.contMDiff
      contMDiff_division := H.contMDiff_sign
      isCompact := H.side.isCompact
      regular_boundary := H.side.regular
      enters := fun x hx hs => by
        refine lt_of_lt_of_eq ?_ (hr x hx).2.symm
        nlinarith [(hr x hx).1]
      leaves := fun x hx hs => by
        refine lt_of_eq_of_lt (hr x hx).2 ?_
        nlinarith [(hr x hx).1]
      tangent := fun x hx hs => by
        refine (hr x hx).2.trans ?_
        rw [hs, mul_zero, neg_zero]
      external := fun γ hγ hx hs => by
        have h1 : γ =ᶠ[𝓝 0] fun t => φ t (γ 0) :=
          isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
            ((H.contMDiff_field (γ 0)).of_le (by simp)) hγ
            ((H.isFlow.isIntegralCurve (γ 0)).isMIntegralCurveAt 0) (H.isFlow.map_zero _).symm
        have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), h (φ t (γ 0)) < 0 := by
          rw [← Iio_union_Ioi, nhdsWithin_union]
          exact eventually_sup.2
            ⟨H.eventually_neg_before hx hs.le, H.eventually_neg_after hx hs.ge⟩
        filter_upwards [h2, h1.filter_mono nhdsWithin_le_nhds] with t ht he
        rwa [he]
      regular_tangency := fun x hx hs => ⟨X x, by
        refine (hr x hx).2.trans ?_
        rw [hs, mul_zero, neg_zero], (H.rate_sign x hx hs).ne'⟩ }
  · rintro ⟨H, hφ, hr, hs⟩
    exact ⟨⟨H.contMDiff_region, H.regular_boundary, H.isCompact⟩, H.contMDiff_division, hφ,
      H.contMDiff_field, hr, hs⟩

/-- If the boundary of an isolating block is divided by the rate at which the field leaves the
block, the flow is an edge flow if and only if the contact at the points of tangency has second
order. -/
theorem isEdgeFlow_neg_rateAlong_iff : IsEdgeFlow h (fun x => -rateAlong X h x) X φ ↔
    IsIsolatingBlock (fun x => X x) h (fun x => -rateAlong X h x) ∧ IsFlowOf φ X ∧
      ∀ x, h x = 0 → rateAlong X h x = 0 → rateAlong X (rateAlong X h) x < 0 := by
  have hn : ∀ x, rateAlong X (fun y => -rateAlong X h y) x = -rateAlong X (rateAlong X h) x := by
    intro x
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -rateAlong X h y) x =
        -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (rateAlong X h) x := mfderiv_neg
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (X x)) h1
  rw [isEdgeFlow_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H x hx h0 => ?_, fun H =>
    ⟨⟨fun _ => 1, continuous_const, fun x _ => ⟨one_pos, by ring⟩⟩, fun x hx h0 => ?_⟩⟩
  · have := H.2 x hx (neg_eq_zero.2 h0)
    rw [hn] at this
    exact neg_pos.1 this
  · rw [hn]
    exact neg_pos.2 (H x hx (neg_eq_zero.1 h0))

end Published3.Links.EdgeFlow
