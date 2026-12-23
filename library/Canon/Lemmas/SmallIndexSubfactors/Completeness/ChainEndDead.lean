import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive
import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# Chains do not end

A graph with eigenvalue `d ≥ 2` is not a finite chain: the weights along a chain would have to
vanish one step after its end, and they grow.

## Main definitions

* `SmallIndexSubfactors.chainEndDead`: no vertex one depth above the first `r` edges.

## Main results

* `SmallIndexSubfactors.false_of_chain_end`: no depth above a chain is empty.
* `SmallIndexSubfactors.false_of_chainEndDead`: the test fires on impossible states only.
-/

open Subfactor Subfactor.Gap GapArithmetic SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

/-- The test that the first graph has no vertex one depth above its first `r ≥ 1` edges. -/
def chainEndDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r && Nat.blt r s.length && ((s.map LevelUnits.leftRows).getD r []).isEmpty

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}

/-- With eigenvalue at least `2` the depth above a chain of at least one edge is not empty. -/
theorem false_of_chain_end (hG : G.IsGraded d) (hd : 2 ≤ d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 2) c) (h : ∀ v, G.depth v ≠ n + 2) : False := by
  have hup := hG.up_chain_top hc
  have hempty : G.level (n + 2) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun v hv => h v (hG.mem_level.1 hv)
  rw [WGraph.up, (hc.1 (n + 1) (by omega)).1, hempty, Finset.sum_empty, zero_add,
    hG.wt_chain_eq_cheb hc n (by omega), hG.wt_chain_eq_cheb hc (n + 1) (by omega)] at hup
  have := cheb_pos_and_le_succ hd n
  nlinarith

/-- **Soundness.** A truncation behind chain edges does not pass the test. -/
theorem false_of_chainEndDead (hG : G.IsGraded d) (hd : 2 ≤ d) {D : DepthMatching G G'}
    {m r : ℕ} {c : ℕ → V} (hc : G.IsChainOf (m + r + 1) c) {lv : ℕ → List V}
    {lv' : ℕ → List V'} {s : List LevelUnits} (hs : IsTruncationFrom D m lv lv' s)
    (hdead : chainEndDead r s = true) : False := by
  simp only [chainEndDead, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.isEmpty_iff] at hdead
  obtain ⟨⟨hr, hlen⟩, hrow⟩ := hdead
  obtain ⟨n, hn⟩ : ∃ n, m + r + 1 = n + 2 := ⟨m + r - 1, by omega⟩
  refine false_of_chain_end hG hd (hn ▸ hc) fun v hv => ?_
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
    (hs.describes r hlen).rows_eq.1, List.map_eq_nil_iff] at hrow
  have := ((hs.isLevelList_left (r + 1) hlen).2 v).2 (by omega)
  rw [hrow] at this
  exact List.not_mem_nil this

end SmallIndexSubfactors
