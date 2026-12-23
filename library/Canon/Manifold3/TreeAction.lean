import Canon.TopManifold.Basic
import Canon.TopManifold.Submanifold
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Fixed vertices and edges for a surface in a 3-manifold and an action on a tree

Culler and Shalen attach surfaces in a 3-manifold `M` to an action of `π₁(M)` on a tree.  The
surfaces that they construct have two properties: the fundamental group of each piece of `M` cut
along the surface fixes a vertex of the tree, and that of each component of the surface fixes an
edge.  This file states the two properties, `Manifold3.HasFixedVerticesAndEdges`, for a properly
embedded surface `S` in a 3-manifold `M` and an action given through a homomorphism `ρ` from
`π₁(M, x₀)` to a group that acts on the vertices of the tree.  The theorems on ideal points of
curves of characters call a surface with these two properties associated to the action.

Base points are handled by paths: a loop `ℓ` at a point `a` and a path `p` from `x₀` to `a` give
the class of `p · ℓ · p⁻¹` in `π₁(M, x₀)`. For a fixed `a` and `p` these classes, with `ℓ` running
over the loops inside a subset `A`, form the image of the fundamental group of the component of
`A` through `a`; another choice of `a` and `p` for the same component gives a conjugate.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- The class in `π₁(M, x₀)` of the loop that follows the path `p` from `x₀` to `a`, then the
loop `ℓ` at `a`, then `p` backwards. -/
noncomputable def conjLoop {x₀ a : M} (p : Path x₀ a) (ℓ : Path a a) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm))

/-- A surface `S` in a 3-manifold `M` with base point `x₀` has fixed vertices and edges for the
action of `π₁(M, x₀)` on the tree `T` that a homomorphism `ρ : π₁(M, x₀) →* Γ` and an action of
the group `Γ` on the vertices of `T` give, when

* `M` is a topological manifold of dimension 3, possibly with boundary, and `S` is a properly
  embedded surface in `M`: a closed subset that is a proper locally flat submanifold of
  dimension 2;
* `T` is a tree, and `π₁(M, x₀)` acts on it through `ρ` by automorphisms and without inversions:
  every `ρ γ` sends adjacent vertices to adjacent vertices, and none exchanges the two ends of an
  edge;
* for every point `a` outside `S` and every path `p` from `x₀` to `a`, one vertex is fixed by
  `ρ [p · ℓ · p⁻¹]` for all loops `ℓ` at `a` that avoid `S`: the fundamental group of each
  component of the complement of `S` fixes a vertex;
* for every point `a` of `S` and every path `p` from `x₀` to `a`, two adjacent vertices are both
  fixed by `ρ [p · ℓ · p⁻¹]` for all loops `ℓ` at `a` inside `S`: the fundamental group of each
  component of `S` fixes an edge.

The last two conditions are the ones that Culler and Shalen prove for the surfaces that they
construct from an action on a tree, and by which the theorems on ideal points say that a surface
is associated to the action.  A surface that is dual to an equivariant map from the universal
cover of `M` to the tree, that is, the preimage of the midpoints of the edges, has fixed vertices
and edges; the converse is not asked for, and no such map is part of this notion.

The sources apply this to a connected 3-manifold; here points that no path joins to `x₀` impose
no condition.  The surface may be empty or disconnected, and is not asked to be two-sided or
essential.

See more: Garden and Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic,
arXiv:2411.06859, Section 4.3, Corollary 27 (after Culler and Shalen, 1983)
Convention: as we read it, an edge counts as fixed when both its ends are, which for an action without inversions is the same as the edge being mapped to itself; the claim as we formalise it fails unless M is a 3-manifold, S a properly embedded surface and the action is on a tree, by automorphisms and without inversions. -/
def HasFixedVerticesAndEdges (T : SimpleGraph V) (x₀ : M) (ρ : FundamentalGroup M x₀ →* Γ)
    (S : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
  T.IsTree ∧
  (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → T.Adj (ρ γ • v) (ρ γ • w)) ∧
  (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → ¬ (ρ γ • v = w ∧ ρ γ • w = v)) ∧
  (∀ (a : M) (p : Path x₀ a), a ∉ S →
      ∃ v : V, ∀ ℓ : Path a a, (∀ t, ℓ t ∉ S) → ρ (conjLoop p ℓ) • v = v) ∧
  (∀ (a : M) (p : Path x₀ a), a ∈ S →
      ∃ v w : V, T.Adj v w ∧ ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) →
        ρ (conjLoop p ℓ) • v = v ∧ ρ (conjLoop p ℓ) • w = w)

end Manifold3
