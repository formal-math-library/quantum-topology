/-
Pointed graphs that carry their type of vertices, and pointed graphs on a given type.
-/
import Canon.Bridge.Proofs.Subfactor.Graph

/-!
# Pointed graphs with and without a fixed type of vertices

A graph with a marked vertex is given either with its type of vertices as a part of the data, or
on a type that is named beforehand. Passing from one to the other keeps the numbers of edges, the
marked vertex, isomorphisms and the norm of the adjacency matrix.

## Main definitions

* `SharedLemmasB.pointedGraphEquiv`: a graph that carries its type of vertices is a type with a
  graph on it.

## Main results

* `SharedLemmasB.isomorphic_pointedGraphEquiv_iff`: isomorphic graphs are the same in both forms.
* `SharedLemmasB.graphNorm_pointedGraphEquiv`: the norm is the same in both forms.
* `SharedLemmasB.graphNorm_eq_of_isomorphic`: isomorphic graphs have the same norm.
-/

namespace SharedLemmasB

universe u v

/-- A pointed graph that carries its type of vertices is a type with a pointed graph on it. -/
def pointedGraphEquiv : Canon.Subfactor.PointedGraph.{u} ≃ Σ V : Type u, PointedGraph V where
  toFun G := ⟨G.V, G.mult, G.mult_comm, G.base⟩
  invFun G := ⟨G.1, G.2.adj, G.2.adj_comm, G.2.base⟩

/-- Two graphs that carry their types of vertices are isomorphic exactly when the graphs on these
types are. -/
theorem isomorphic_pointedGraphEquiv_iff (G : Canon.Subfactor.PointedGraph.{u})
    (G' : Canon.Subfactor.PointedGraph.{v}) :
    (pointedGraphEquiv G).2.Isomorphic (pointedGraphEquiv G').2 ↔ G.IsIsomorphic G' :=
  exists_congr fun _ => and_comm

/-- A graph that carries its type of vertices has the norm of the graph on that type. -/
theorem graphNorm_pointedGraphEquiv (G : Canon.Subfactor.PointedGraph.{u}) :
    (pointedGraphEquiv G).2.graphNorm = G.graphNorm :=
  (PointedGraph.graphNorm_other_eq _ G (Equiv.refl _) fun _ _ => rfl).symm

/-- Isomorphic pointed graphs have the same norm. -/
theorem graphNorm_eq_of_isomorphic {V : Type u} {W : Type v} {Γ : PointedGraph V}
    {Δ : PointedGraph W} (h : Γ.Isomorphic Δ) : Γ.graphNorm = Δ.graphNorm := by
  obtain ⟨e, -, h⟩ := h
  exact (PointedGraph.graphNorm_other_eq Γ (pointedGraphEquiv.symm ⟨W, Δ⟩) e h).symm.trans
    (graphNorm_pointedGraphEquiv (pointedGraphEquiv.symm ⟨W, Δ⟩)).symm

end SharedLemmasB
