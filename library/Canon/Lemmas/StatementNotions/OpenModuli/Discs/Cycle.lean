/-
The cycle of the open boundaries of a disc.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ComponentSides
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Least

/-!
# The open boundaries of a disc

The open boundaries of a simply connected surface form one cycle along the free boundary. If there
are at most two of them, this determines their order. If there are at most three, all arcs are
constant or parallel to an open boundary, so that there is only one filling system.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.sameCycle_next`
* `StatementNotions.OpenModuli.SurfaceFamily.leastArcs_eq_univ`
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X Y : SurfaceFamily α β n}
  [SimplyConnectedSpace X.carrier]

/-- All open boundaries of a disc follow each other along the free boundary. -/
theorem sameCycle_next (e e' : Fin α.numOpen ⊕ Fin β.numOpen) : X.next.SameCycle e e' := by
  refine sameCycle_next_of_mem (b := (ExtendedSimplex.chart n).symm 0) (z := middlePoint 0)
    (w := middlePoint 0) ?_ ?_ <;> rw [PreconnectedSpace.connectedComponent_eq_univ]
  exacts [(Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace, mem_univ _]

/-- Every part of the free boundary of a disc with open boundaries begins at one of them. -/
theorem exists_side_eq [Nonempty (Fin α.numOpen ⊕ Fin β.numOpen)]
    (c : ConnectedComponents ((𝓡∂ 2).boundary X.carrier)) : ∃ e, X.side e e.isRight = c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨k, -, hk⟩ := exists_side_eq_mk (x := x) (b := (ExtendedSimplex.chart n).symm 0)
    (e := Classical.arbitrary _) (z := middlePoint 0)
    (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace)
    (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _)
  exact ⟨k, hk⟩

/-- The open boundaries of a disc form one cycle. -/
theorem isCycleOn_next : X.next.IsCycleOn
    (Finset.univ : Finset (Fin α.numOpen ⊕ Fin β.numOpen)) :=
  ⟨by simp, fun e _ e' _ => sameCycle_next e e'⟩

/-- Discs with at most three open boundaries have only one filling system. -/
theorem leastArcs_eq_univ [Nonempty (Fin α.numOpen ⊕ Fin β.numOpen)]
    (h : α.numOpen + β.numOpen ≤ 3) : X.leastArcs = univ := by
  refine eq_univ_of_forall fun c => ?_
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨e, he⟩ := exists_side_eq (X := X) (.mk ⟨γ.1 0, γ.2.1⟩)
  obtain ⟨e', he'⟩ := exists_side_eq (X := X) (.mk ⟨γ.1 1, γ.2.2⟩)
  have hc : (Finset.univ : Finset (Fin α.numOpen ⊕ Fin β.numOpen)).card ≤ 3 := by simpa using h
  obtain ⟨k, hk, rfl⟩ := (isCycleOn_next (X := X)).exists_pow_eq (Finset.mem_univ e)
    (Finset.mem_univ e')
  obtain rfl | rfl | hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact .inl ⟨⟨γ.1 0, γ.2.1⟩, ArcClass.mk_eq_mk_of_parts rfl (he.symm.trans he')⟩
  · exact mk_mem_leastArcs (he.symm.trans (side_next e).symm) (he'.symm.trans
      (congrArg _ (Sum.bnot_isLeft _).symm))
  · have h3 := (isCycleOn_next (X := X)).pow_card_apply (Finset.mem_univ e)
    rw [show Finset.card _ = 3 by omega, pow_succ', Equiv.Perm.mul_apply, ← hk2] at h3
    refine mk_mem_leastArcs he.symm (he'.symm.trans ?_)
    rw [← side_next, h3, Sum.bnot_isRight]

/-- Two discs with the same two open boundaries have them in the same order. -/
theorem next_eq_next [SimplyConnectedSpace Y.carrier] (h : α.numOpen + β.numOpen ≤ 2) :
    X.next = Y.next := by
  refine Equiv.ext fun e => ?_
  obtain ⟨k, hk, h1⟩ := (isCycleOn_next (X := X)).exists_pow_eq (Finset.mem_univ e)
    (Finset.mem_univ (Y.next e))
  have hc : k < 2 := hk.trans_le (by simpa using h)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rcases (Set.univ : Set (Fin α.numOpen ⊕ Fin β.numOpen)).subsingleton_or_nontrivial with h2 | h2
    · exact h2 (mem_univ _) (mem_univ _)
    · exact absurd h1.symm
        ((isCycleOn_next (X := Y)).apply_ne (by simpa using h2) (Finset.mem_univ e))
  · exact h1

end StatementNotions.OpenModuli.SurfaceFamily
