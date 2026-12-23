/-
Exteriors of links in 3-manifolds.
-/
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# The exterior of a link

Removing a link `L` from a 3-manifold `N` leaves a manifold that is not compact, even if `N` is.
Removing instead an open tubular neighbourhood leaves the exterior of `L`.  If `N` is closed, the
exterior is compact, its boundary is one torus for each component, and its interior is
homeomorphic to `N ∖ L`.

* `Manifold3.IsExterior L M`: the space `M` is an exterior of the link `L` in `N`.
-/

namespace Manifold3

/-- The space `M` is an **exterior** of the link `L` in the 3-manifold `N`: there are disjoint
open solid tori in `N`, given by an open embedding `ν` of finitely many copies of `S¹ × ℂ`, whose
core circles make up `L`, and `M` is homeomorphic to what remains of `N` when the open unit tubes
`ν (S¹ × {‖w‖ < 1})` around the cores are removed.

See more: bdky-growth-quantum-6j p.2
See more: thurston-gt3m-notes p.9
See more: kegel-legendrian-knot-complement p.9
Convention: a link is tame, its tubular neighbourhoods being solid tori (as every tame link in an orientable manifold has); it may be empty, N then being its own exterior; M is taken up to homeomorphism, over any choice of tubes; N is any 3-manifold, closed or not, and L is interior, as the tubes are open. -/
structure IsExterior {N : Type*} [TopologicalSpace N] (L : Set N) (M : Type*)
    [TopologicalSpace M] : Prop where
  /-- The ambient space is a 3-manifold. -/
  isTopologicalManifold_ambient : TopManifold.IsTopologicalManifold 3 N
  /-- The link is the union of the cores of open solid tori, and `M` is homeomorphic to the
  complement of the open unit tubes around them. -/
  exists_tubes : ∃ (n : ℕ) (ν : Fin n × (Circle × ℂ) → N),
    Topology.IsOpenEmbedding ν ∧ ν '' {p | p.2.2 = 0} = L ∧
      Nonempty (M ≃ₜ ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ)

end Manifold3
