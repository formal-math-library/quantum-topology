import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed

/-!
# Motions by all families of coordinates

* `FarTopology.ConformalBlocks.PointedCurve.isMotion_iff_forall`: along a motion the speeds of all
  smooth families of holomorphic coordinates are holomorphic.
-/

open BordismB Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}
  {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex S m → LaurentSeries ℂ}

/-- **Motions of a smooth path.** The vector field `V` with the Laurent series `ℓ` is a motion of
the smooth path `c` at time `t` exactly when off the points the speed along `V` of every smooth
family `z` of holomorphic coordinates of the curves is holomorphic, and `ℓ i` is the expansion of
the speed of the coordinate at the point `i`. -/
theorem isMotion_iff_forall (hc : IsSmoothPath c) : IsMotion c t V ℓ ↔
    (∀ x ∉ range (c t).point, ∀ z, IsCoordinateFamilyAt c z t x →
      ∃ W ∈ 𝓝 x, (c t).complexStructure.IsHolomorphicOn (flowSpeed z t V) W) ∧
    ∀ i, (ℓ i).IsExpansionAtZero
      fun s => flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s) := by
  refine and_congr_left' (forall₂_congr fun x _ => ⟨?_, fun h => ?_⟩)
  · rintro ⟨z₀, hz₀, W, hW, h⟩ z ⟨U, hU, hz, hzh, -⟩
    exact (eventually_mdifferentiableAt_flowSpeed hz₀ hW h hU hz hzh).exists_mem
  · obtain ⟨z, hz⟩ := hc.1 t x
    exact ⟨z, hz, h z hz⟩

end FarTopology.ConformalBlocks.PointedCurve
