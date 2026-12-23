import Canon.Bridge.Proofs.Clasper.Model.Forth
import Canon.Bridge.Proofs.Clasper.TreeCompare

/-!
# Tree claspers: the two definitions agree

An atlas of a graph clasper over star charts gives a graph clasper over box charts with the same
pieces and the same incidences, `Clasper.IsAtlas.toOtherClasper`. The one is a tree clasper exactly
when the other is.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.TreeClasper

open Clasper

/-- The graph clasper over box charts that an atlas of a graph clasper `G` over star charts gives is
a tree clasper exactly when `G` is. -/
theorem isTree_toOtherClasper_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (S : ForthModel) :
    (h.toOtherClasper S).IsTree ↔ G.IsTree :=
  (G.isTree_iff_other (h.toOtherClasper S) (e := constituentEquiv _ _ _) h
    (fun v w _ => h.adjacent_toOtherClasper_iff S v w) rfl).symm

end SharedLemmasB.TreeClasper
