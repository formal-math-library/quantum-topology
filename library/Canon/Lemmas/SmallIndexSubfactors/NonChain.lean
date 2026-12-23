import Canon.Lemmas.SmallIndexSubfactors.ChainTemperleyLieb

/-!
# Lattices whose principal graph stops being a chain

A standard λ-lattice that is not Temperley–Lieb–Jones has a first depth at which its principal
graph stops being a chain, and its dual lattice stops at the same one.

## Main results

* `SmallIndexSubfactors.exists_chain_stop`: the last depth of the initial chain.
* `SmallIndexSubfactors.exists_chain_stop_dual`: the same for a lattice and its dual.
-/

open Subfactor.Gap (WGraph)

namespace SmallIndexSubfactors

/-- A weighted graded graph that is not a chain at every depth is a chain up to some depth
`n + 1` and not one level further. -/
theorem exists_chain_stop {V : Type*} {G : WGraph V} {d : ℝ} (hg : G.IsGraded d)
    (h : ¬ ∀ n, G.IsChain n) : ∃ n, G.IsChain (n + 1) ∧ ¬ G.IsChain (n + 2) := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have key : ∀ n, G.IsChain (n + 1) := fun n => by
    induction n with
    | zero => exact hg.isChain_one
    | succ n ih => exact hc n ih
  refine h fun n => ?_
  obtain ⟨c, hc⟩ := key n
  exact ⟨c, hc.mono (Nat.le_succ n)⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A standard λ-lattice that is not Temperley–Lieb–Jones and its dual stop being chains at the
same depth. -/
theorem exists_chain_stop_dual (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ n c c', L.wgraph.IsChainOf (n + 1) c ∧ L.dual.wgraph.IsChainOf (n + 1) c' ∧
      ¬ L.wgraph.IsChain (n + 2) ∧ ¬ L.dual.wgraph.IsChain (n + 2) := by
  have hg := L.isGraded_wgraph hst
  have hg' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨n, ⟨c, hc⟩, hn'⟩ :=
    exists_chain_stop hg fun h => hT (isTemperleyLiebJones_of_forall_isChain L hst h)
  obtain ⟨c', hc'⟩ := L.dimLink_wgraph_dual.isChain hg hg' ⟨c, hc⟩
  exact ⟨n, c, c', hc, hc', hn',
    fun h => hn' ((L.dimLink_wgraph_dual.isChain_succ_iff hg hg' hc hc').2 h)⟩

end SmallIndexSubfactors
