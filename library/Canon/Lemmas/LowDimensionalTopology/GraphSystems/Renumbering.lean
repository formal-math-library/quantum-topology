/-
Marked vertices that differ by a renumbering along an isomorphism.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.GluedEnds
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Renumberings of marked vertices

A renumbering of a marked vertex is an isomorphism of the groups and maps of the numbers of the
ends and of the mirrors that carry the parity, the marks, the mirrors and the fibre to those of
the second vertex.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedVertex.IsRenumbering`.
-/

namespace LowDimensionalTopology.GraphSystems.MarkedVertex

universe u

variable {G G' : Type u} [Group G] [Group G']

/-- The isomorphism and the maps of numbers carry one marked vertex to the other. -/
structure IsRenumbering (X : MarkedVertex G) (Y : MarkedVertex G') (ψ : G ≃* G')
    (σ τ : ℕ → ℕ) : Prop where
  /-- The parities correspond. -/
  parity_eq : ∀ g, Y.parity (ψ g) = X.parity g
  /-- The ends are listed in the same order. -/
  ends_eq : X.ends.map σ = Y.ends
  /-- The marks of the ends correspond. -/
  mark_eq : ∀ e ∈ X.ends, Y.mark (σ e) = (X.mark e).map ψ.toMonoidHom
  /-- The mirrors are listed in the same order. -/
  mirrors_eq : X.mirrors.map τ = Y.mirrors
  /-- The reflections of the mirrors correspond. -/
  mirror_eq : ∀ j ∈ X.mirrors, Y.mirror (τ j) = ψ (X.mirror j)
  /-- The fibres correspond. -/
  fibre_eq : Y.fibre = ψ X.fibre

end LowDimensionalTopology.GraphSystems.MarkedVertex
