import Canon.Lemmas.Port.Topology.CircleMapLoop
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscExistence

/-!
# Injective boundary

The boundary of a 3-manifold is π₁-injective iff every closed curve on it that is null-homotopic in
the manifold is null-homotopic in the boundary.

## Main result

* `Published3.Links.InjectiveBoundary.hasInjectiveBoundary_iff`.
-/

namespace Published3.Links.InjectiveBoundary

/-- A space has injective boundary in the sense of closed curves iff its boundary is
π₁-injective. -/
theorem hasInjectiveBoundary_iff (X : Type) [TopologicalSpace X] :
    LowDimensionalTopology.HasInjectiveBoundary X ↔
      Manifold3.IsPi1Injective (Canon.manifoldBoundary 3 X) := by
  refine ⟨fun h x => ?_, fun h γ hγ => Port.nullhomotopic_of_injective _ γ (h (γ 1)) hγ⟩
  by_contra hf
  obtain ⟨γ, -, h1, h2⟩ := Port.exists_circleMap_of_not_injective _ hf
  exact h1 (h γ h2)

end Published3.Links.InjectiveBoundary
