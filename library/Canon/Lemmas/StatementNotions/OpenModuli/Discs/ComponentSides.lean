/-
The free boundary of a simply connected component.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Linked

/-!
# The free boundary of a component

If a component of a surface is simply connected and has open boundaries, every part of its free
boundary runs from one of them to the next one.

## Main result

* `StatementNotions.OpenModuli.SurfaceFamily.exists_side_eq_mk`
-/

open ChainFactorization Set Filter Function Topology TopologicalSpace Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {b : ExtendedSimplex n} {e e' : Fin α.numOpen ⊕ Fin β.numOpen}

/-- **The free boundary of a simply connected component** runs from its open boundaries. -/
theorem exists_side_eq_mk {x : (𝓡∂ 2).boundary X.carrier} {z : halfAnnulus}
    (hS : SimplyConnectedSpace (connectedComponent x.1))
    (h : (X.collarStrip b e).toFun z ∈ connectedComponent x.1) :
    ∃ k, X.next.SameCycle e k ∧ X.side k k.isRight = ConnectedComponents.mk x := by
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have hb : ∀ k u, ∃ w, (X.collarStrip b k).toFun w = X.ends b k (edgePoint u) := fun k u => by
    rcases k with k | k
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨w, hw⟩ := hb e (3 / 2)
  obtain ⟨k, hk⟩ := (isEnds ho).exists_mem_connectedComponentIn_of_components (c := 3 / 2)
    (by norm_num) (by norm_num) hS ⟨e, hw ▸ connectedComponent_eq h ▸
      X.collarStrip_mem_connectedComponent b e z w⟩ x.2
  have h1 : (1 : ℝ) < |-(3 / 2)| := by norm_num
  have h2 := (isEnds ho).edge_mem_boundary k h1 (by norm_num)
  obtain ⟨w', hw'⟩ := hb k (-(3 / 2))
  refine ⟨k, sameCycle_next_of_mem (b := b) (z := z) (w := w') ?_ ?_, ?_⟩
  · rwa [← connectedComponent_eq h]
  · rw [← connectedComponent_eq h, hw']
    exact (connectedComponent_eq (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn h2) hk)).le mem_connectedComponent
  · rw [mem_connectedComponentIn_iff (x := ⟨_, h2⟩), mk_ends_edgePoint h1 (by norm_num) rfl,
      if_neg (by norm_num)] at hk
    exact hk

end SurfaceFamily

end StatementNotions.OpenModuli
