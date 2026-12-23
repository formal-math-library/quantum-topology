/-
Trivalent graphs embedded in a topological space.
-/
import Canon.Surface.Curve
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Embedded trivalent graphs

A trivalent graph in a space `X`, such as the spine of a handlebody that is dual to a system of
meridian discs, consists of vertices and edges: every vertex is a point of `X` at which exactly three
half-edges end, and every edge is either an arc between two vertices, a loop at one vertex, or a
closed curve through no vertex at all (the core circle of a solid torus is a graph of this last kind,
with one edge and no vertex).  The graphs of the literature have finitely many vertices and edges;
here that is asked of the types `V` and `E` below, where it is needed.

The incidences are recorded by a map `ends : V → Fin 3 → E`, where `V` is the type of vertices
and `E` the type of edges: the three half-edges at the vertex `v` lie on the edges `ends v 0`,
`ends v 1` and `ends v 2`.  A half-edge is thus a pair in `V × Fin 3`.

## Main definitions

* `Manifold3.IsTrivalentGraph ends vert edge`: the points `vert v` and the subsets `edge e` of
  `X` form an embedded trivalent graph with the incidences `ends`.
-/

namespace Manifold3

variable {X : Type*} [TopologicalSpace X] {V E : Type*}

/-- The points `vert v` and the subsets `edge e` of a topological space `X` form a *trivalent
graph embedded in `X`* with incidences `ends` (the `i`-th half-edge at the vertex `v` lies on the
edge `ends v i`) if:

* distinct vertices are distinct points;
* a vertex lies on an edge exactly when one of its three half-edges lies on that edge;
* two distinct edges meet at vertices only;
* every edge either carries no half-edge and is a simple closed curve, or carries exactly two
  half-edges `p ≠ q` and is the image of a path from the vertex of `p` to the vertex of `q` that
  is injective, except that its two end points coincide when `p` and `q` are at the same vertex
  (the edge is then a loop).

The graph itself is the union of the sets `edge e`.  Every vertex has valence three, loops
counted twice.

See more: korinman-stated-skein-survey p.40
Convention: every vertex has valence three: ends of valence one, as a uni-trivalent graph may have, are left out; closed edges through no vertex and loops are allowed; the graph is not banded, need not be connected or finite, and its edges are only continuous, not tame; the space need not be Hausdorff. -/
def IsTrivalentGraph (ends : V → Fin 3 → E) (vert : V → X) (edge : E → Set X) : Prop :=
  Function.Injective vert ∧
  (∀ v e, vert v ∈ edge e ↔ ∃ i, ends v i = e) ∧
  (∀ e e', e ≠ e' → edge e ∩ edge e' ⊆ Set.range vert) ∧
  ∀ e,
    ((∀ v i, ends v i ≠ e) ∧ Surface.IsSimpleClosedCurve (edge e)) ∨
    ∃ p q : V × Fin 3, p ≠ q ∧ (∀ r : V × Fin 3, ends r.1 r.2 = e ↔ r = p ∨ r = q) ∧
      ∃ c : C(unitInterval, X), Set.range c = edge e ∧ c 0 = vert p.1 ∧ c 1 = vert q.1 ∧
        ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

end Manifold3
