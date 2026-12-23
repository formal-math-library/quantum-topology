/-
Regluing the two pieces of a splitting by a map of the splitting surface.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions

/-!
# Regluing along a splitting surface

A space `M` is cut along the intersection `H₁ ∩ H₂` of two pieces and glued again by a map `ψ`
of this intersection.  The result is the adjunction space of the two pieces along `ψ`.

## Main definitions

* `Manifold3.IsRegluing H₁ H₂ ψ N`: the space `N` is obtained from the pieces `H₁`, `H₂` of `M` by
  gluing a point `x` of `H₁ ∩ H₂` in the first to the point `ψ x` in the second.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The space `N` is obtained by **cutting `M` along `H₁ ∩ H₂` and regluing by `ψ`**: it is
homeomorphic to the quotient of the disjoint union of `H₁` and `H₂` in which the point `x` of the
first piece is identified with the point `ψ x` of the second, for every `x` in `H₁ ∩ H₂`.

See more: hain-looijenga-mapping-class-groups p.22
Convention: the adjunction space, stated for any two subsets and any map of their intersection; for a splitting it is the standard cutting and regluing; by the first piece's point, x is glued to ψ x, and the inverse convention gives the regluing by ψ⁻¹. -/
def IsRegluing (H₁ H₂ : Set M) (ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) (N : Type*) [TopologicalSpace N] :
    Prop :=
  Nonempty (N ≃ₜ Quot fun a b : ↥H₁ ⊕ ↥H₂ =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ x, (ψ x).2.2⟩)

end Manifold3
