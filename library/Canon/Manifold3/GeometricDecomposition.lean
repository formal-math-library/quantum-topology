/-
Geometric decompositions of 3-manifolds along incompressible tori.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.Incompressible
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Boundary
import Mathlib.Topology.Connected.Basic

/-!
# Geometric decompositions along tori

A 3-manifold is cut along a finite family of disjoint two-sided incompressible tori into pieces,
the connected components of the complement of the tori, and the family is a geometric
decomposition when every piece is Seifert fibred or hyperbolic. A piece is hyperbolic when its
interior carries a complete hyperbolic structure of finite volume; in a compact manifold whose
boundary is not a union of tori the volume may be infinite.

A family of tori is a set `𝒯 : Set (Set M)` of subsets of `M`, and the boundary of `M` is the
intrinsic boundary `TopManifold.boundary 3 M`.

## Main definition

* `Manifold3.IsGeometricDecomposition 𝒯`: the family `𝒯` is a geometric decomposition of `M`. The
  minimal such families, `Minimal IsGeometricDecomposition 𝒯` in Mathlib's sense, are the families
  of JSJ tori of `M`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The family `𝒯` of subsets of `M` is a **geometric decomposition** of `M`: the family is
finite, its members are pairwise disjoint, each member `T` is an embedded torus (a subset
homeomorphic to `S¹ × S¹`) that is two-sided and incompressible, and every connected component `P`
of the complement of the union of the members either admits a Seifert fibration or is hyperbolic:
its interior, the part of `P` off the boundary of `M`, carries a complete hyperbolic structure of
finite volume.

The volume may be infinite in one case: when `M` is compact and some connected component of its
boundary is not a torus. The interior of a ball or of a handlebody is hyperbolic in this sense.

The empty family is allowed: it is a geometric decomposition exactly when every connected
component of `M` is Seifert fibred or hyperbolic.

See more: afw-3-manifold-groups p.13 ; afw-3-manifold-groups p.12 ; detcherry-kalfagianni-gromov-norm p.6
Convention: tori two-sided (automatic for tame tori in an orientable 3-manifold); hyperbolic piece: the piece minus the boundary of M has a complete hyperbolic structure, of finite volume unless M is compact with a boundary component that is not a torus, where the second source asks none.
-/
def IsGeometricDecomposition (𝒯 : Set (Set M)) : Prop :=
  𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
    (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
    ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
      ∃ S : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M),
        S.volume < ⊤ ∨ (CompactSpace M ∧ ∃ y ∈ TopManifold.boundary 3 M,
          IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle))

end Manifold3
