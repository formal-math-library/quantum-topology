/-
The derivative in time of the coordinates along a smooth path of pointed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve

/-!
# Derivatives in time of the coordinates

On a smooth path of pointed curves the coordinate at each point is differentiable in time at every
place near that point, so the derivative which enters the speeds of a motion is the true one.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.eventually_hasDerivAt_coord`.
-/

noncomputable section

open BordismB Filter Set
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- Along a smooth path the derivative in time of the coordinate at a point exists at every place
near the point. -/
theorem IsSmoothPath.eventually_hasDerivAt_coord (h : IsSmoothPath c) (t : ℝ)
    (i : PointIndex S m) :
    ∀ᶠ y in 𝓝 ((c t).point i),
      HasDerivAt (fun τ => (c τ).coord i y) (deriv (fun τ => (c τ).coord i y) t) t := by
  obtain ⟨U, hU, -, hsm⟩ := h.2 t i
  filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually
    (eventually_mem_nhds_iff.2 hU)] with y hy
  have h := (hsm.contMDiffAt hy).comp t (f := fun τ : ℝ => (τ, y))
    (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)).hasDerivAt

end FarTopology.ConformalBlocks.PointedCurve

end
