import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StableSteps
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Popa

/-!
# States that break principal graph stability

Past the branch point of a standard λ-lattice of modulus above `2`, both principal graphs stay
stable above a depth at which both are stable. A state with a stable step followed by one that is
not stable is therefore impossible, at every translate and at every such modulus.

## Main results

* `SmallIndexSubfactors.stableBreakDead`: the test.
* `SmallIndexSubfactors.false_of_stableBreakDead`: its soundness.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap Enumeration

/-- The test that a state has, past depth `r`, a step stable in both graphs and after it a step
that is not. -/
def stableBreakDead (r : ℕ) (s : List LevelUnits) : Bool :=
  (stableSteps r s).any fun j => Nat.blt (j + 1) s.length && !(stableSteps r s).contains (j + 1)

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- A stable depth gives stable rows. -/
theorem isStableStep_of_isStableDepth (hG : G.IsGraded d) {n : ℕ} {prev next : List V}
    (hp : IsLevelList G n prev) (hn : IsLevelList G (n + 1) next) (h : IsStableDepth G n) :
    isStableStep prev.length (next.map (levelRow G prev)) = true := by
  classical
  simp only [isStableStep, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range,
    Nat.ble_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.map_map]
  refine ⟨fun w hw => ?_, fun i hi => ?_⟩
  · have hwd := (hn.2 w).1 hw
    obtain ⟨u, hu, huw⟩ := hG.exists_parent w (by omega)
    have hud : G.depth u = n := by omega
    rw [levelRow, ← List.sum_toFinset _ hp.1, Finset.sum_eq_single_of_mem u
      (List.mem_toFinset.2 ((hp.2 u).2 hud)) fun v hv hne => by_contra fun hvw => hne
        (((h v u w w ((hp.2 v).1 (List.mem_toFinset.1 hv)) hud hwd hwd hvw huw).1).2 rfl)]
    exact (h u u w w hud hud hwd hwd huw huw).2
  · have hv : G.depth prev[i] = n := (hp.2 _).1 (List.getElem_mem hi)
    have hrow : (next.map fun w => (levelRow G prev w).getD i 0) =
        next.map fun w => G.adj prev[i] w := List.map_congr_left fun w _ => by
      rw [levelRow, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    rw [Function.comp_def, hrow, ← List.sum_toFinset _ hn.1]
    by_cases h0 : ∃ w ∈ next.toFinset, G.adj prev[i] w ≠ 0
    · obtain ⟨w, hw, hvw⟩ := h0
      have hwd := (hn.2 w).1 (List.mem_toFinset.1 hw)
      rw [Finset.sum_eq_single_of_mem w hw fun w' hw' hne => by_contra fun hvw' => hne
        (((h _ _ w' w hv hv ((hn.2 w').1 (List.mem_toFinset.1 hw')) hwd hvw' hvw).1).1 rfl)]
      exact (h _ _ w w hv hv hwd hwd hvw hvw).2.le
    · push Not at h0
      exact (Finset.sum_eq_zero h0).trans_le zero_le_one

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {s : List LevelUnits}

/-- **States that break stability are impossible** at any modulus above `2` and any translate,
behind a chain that stops at depth `m + r`. -/
theorem false_of_stableBreakDead (hst : L.IsStandard) (hd : 2 < L.modulus) (hr : 1 ≤ r)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hn : ¬ L.wgraph.IsChain (m + r + 2)) (hs : IsTruncationFrom D m lv lv' s)
    (hdead : stableBreakDead r s = true) : False := by
  simp only [stableBreakDead, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hdead
  obtain ⟨j, hj, hlt, hnot⟩ := hdead
  obtain ⟨hrj, hjlt, hl, hl'⟩ := isStableDepth_of_mem_stableSteps hs hj
  obtain ⟨p, -, -, -, hall, -, -⟩ :=
    popa_stability hst hd (n := m + r + 1) (by omega) (by omega) ⟨c, hc⟩ hn hl hl'
  obtain ⟨hu, -, hu', -⟩ := hall (m + (j + 1)) (by omega)
  have hG := L.isGraded_wgraph hst
  have hG' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨hrows, hrows'⟩ := (hs.describes (j + 1) hlt).rows_eq
  obtain ⟨hprev, hprev'⟩ := (hs.describes j hjlt).rows_eq
  refine hnot ?_
  simp only [stableSteps, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
    Nat.add_sub_cancel, List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hjlt, hrows,
    hrows', hprev, hprev', List.length_map]
  exact ⟨hlt, ⟨by omega, isStableStep_of_isStableDepth hG (hs.isLevelList_left _ hlt.le)
      (hs.isLevelList_left _ hlt) hu⟩,
    isStableStep_of_isStableDepth hG' (hs.isLevelList_right _ hlt.le)
      (hs.isLevelList_right _ hlt) hu'⟩

end SmallIndexSubfactors
