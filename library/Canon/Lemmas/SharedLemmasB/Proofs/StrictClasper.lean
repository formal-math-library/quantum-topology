/-
Strict graph claspers over star charts and over box charts.
-/
import Canon.Bridge.Proofs.Clasper.Model.Forth
import Canon.Bridge.Proofs.Clasper.TreeCompare

/-!
# Strict graph claspers

A graph clasper over star charts gives one over box charts with the same pieces
(`Clasper.IsAtlas.toOtherClasper`). The two claspers are strict together.

## Main results

* `SharedLemmasB.isStrict_toOtherClasper_iff`: the comparison.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Clasper

/-- The graph clasper over box charts that an atlas of a graph clasper `G` over star charts gives is
strict exactly when `G` is. -/
theorem isStrict_toOtherClasper_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (S : ForthModel) :
    (h.toOtherClasper S).IsStrict ↔ G.IsStrict := by
  have hk : ∀ v, (h.toOtherClasper S).kind v = kindOf (constituentEquiv _ _ _ v) := fun _ => rfl
  refine (G.isStrict_iff_other (h.toOtherClasper S) h (e := constituentEquiv _ _ _)
    (fun v => ?_) (fun v => ?_) fun v w _ => h.adjacent_toOtherClasper_iff S v w).symm
  · rw [hk]
    rcases constituentEquiv _ _ _ v with l | d | n <;> simp [kindOf]
  · rw [hk]
    rcases constituentEquiv _ _ _ v with l | d | n <;> simp [kindOf]

end SharedLemmasB
