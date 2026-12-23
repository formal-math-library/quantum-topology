/-
The groups of the boundary components and the peripheral structure.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Homeomorph

/-!
# The groups of the boundary components

## Main results

* `Published3.Links.BoundaryGroups.peripheralStructureB_eq_range`: the conjugacy classes of the
  groups of the boundary components are the peripheral structure.
-/

open Canon (manifoldBoundary)

namespace Published3.Links.BoundaryGroups

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- **Peripheral structures agree**: the groups of the boundary at one point of every component,
read along paths to the base point, represent the classes of the peripheral structure. -/
theorem peripheralStructureB_eq_range (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {x : M}
    {ι : Type} {a : ι → manifoldBoundary 3 M} (γ : ∀ j, Path (a j : M) x)
    (ha : Function.Surjective fun j => ConnectedComponents.mk (a j)) :
    FundamentalGroup.peripheralStructureB 3 M x =
      Set.range fun j => {K | ∃ g : FundamentalGroup M x,
        K = (LowDimensionalTopology.boundaryGroups a γ j).map (MulAut.conj g).toMonoidHom} := by
  have := (hM.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  rw [FundamentalGroup.peripheralStructure_eq, TopManifold.boundary_eq_other_of_other hM]
  ext S
  constructor
  · rintro ⟨b, δ, rfl⟩
    obtain ⟨j, hj⟩ := ha (ConnectedComponents.mk b)
    have hb : b ∈ pathComponent (a j) :=
      pathComponent_eq_connectedComponent (a j) ▸ ConnectedComponents.coe_eq_coe'.1 hj.symm
    exact ⟨j, FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined _ hb.somePath _ _⟩
  · rintro ⟨j, rfl⟩
    exact ⟨a j, γ j, rfl⟩

end Published3.Links.BoundaryGroups
