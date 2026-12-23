/-
One run of the search decides every length of the initial chain of one parity.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Table
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Canon.Lemmas.Subfactor.Gap.ChainSucc

/-!
# Runs of the translated search

A table of states that closes from the state of a chain of `r` edges, whose leaves are states
that are still chains at the branch, finished vines, or states excluded otherwise, decides all
pairs of graphs whose first branch is at a depth `n ≥ r` of the parity of `r`.

* `SmallIndexSubfactors.Vines.allowed_of_table`: the soundness of such a table.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors.Vines

/-- The test that the graph is still a chain one depth above its first `r` edges. -/
def stillChain (r : ℕ) (T : List (List (List ℕ))) : Bool :=
  Nat.ble (r + 1) T.length && decide (T.getD r [] = [[1]])

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'}

/-- The test `stillChain` does not pass at the first branch. -/
theorem false_of_stillChain {d : ℝ} (hG : G.IsGraded d) {m r : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (m + r + 1) c) (hstop : ¬ G.IsChain (m + r + 2))
    {T : List (List (List ℕ))} (h : stillChain r T = true) (lv : ℕ → List V)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) : False := by
  simp only [stillChain, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨hr, hT⟩ := h
  refine hstop ((hG.isChain_succ_iff hc).2 ?_)
  rw [hrows r (by omega), levelList_eq_chain hc (Nat.lt_succ_self _) (hlv r (by omega))] at hT
  obtain ⟨w, hw, hrow⟩ := List.map_eq_singleton_iff.1 hT
  have hlev : G.level (m + r + 1) = {w} := by
    ext v
    have hv := (hlv (r + 1) (by omega)).2 v
    rw [hw, List.mem_singleton, ← Nat.add_assoc] at hv
    rw [hG.mem_level, Finset.mem_singleton]
    exact hv.symm
  simp only [levelRow, List.map_singleton, List.cons.injEq, and_true] at hrow
  rw [hlev, Finset.sum_singleton, hrow, one_pow]

/-- The leaves of a run: still a chain at the branch, a vine of either graph with allowed lengths,
or excluded by the further test `dead`. -/
def runLeaf (r : ℕ) (ok : ℕ → Bool) (dead : List LevelUnits → Bool) (s : List LevelUnits) :
    Bool :=
  stillChain r (s.map LevelUnits.leftRows) || isVineLeaf r ok (s.map LevelUnits.leftRows) ||
    isVineLeaf r ok (s.map LevelUnits.rightRows) || dead s

/-- **A table decides every chain length of its parity at index five.** If a table from the
state of `r` chain edges closes, a pair of graphs with eigenvalue `√5` whose first branch is at
depth `m + r`, `m` even, has that depth allowed, provided the states accepted by `dead` are
impossible. -/
theorem allowed_of_table (hG : G.IsGraded (√5)) (hG' : G'.IsGraded (√5)) {k : ℕ}
    (hk : √5 ^ 2 < (k : ℝ) + 1) {D : DepthMatching G G'} {F : StateFilters} {m r : ℕ}
    (hm : Even m) (hF : F.SoundFrom D m) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c')
    (hstop : ¬ G.IsChain (m + r + 2)) {ok : ℕ → Bool} {dead : List LevelUnits → Bool}
    (hdead : ∀ lv lv' s, IsTruncationFrom D m lv lv' s → dead s = true → ok (m + r) = true)
    {T : List (List LevelUnits)}
    (hrun : closesWith k F (runLeaf r ok dead) (chainState r :: T) = true) :
    ok (m + r) = true := by
  obtain ⟨lv₀, lv₀', h₀, -⟩ := exists_isTruncationFrom_chainState D hm hc hc'
  obtain ⟨lv, lv', s, hs, hl⟩ :=
    exists_leaf_of_closesWith hG hG' hk hk hF hrun List.mem_cons_self h₀
  have hrows : ∀ i, i < s.length →
      (s.map LevelUnits.leftRows).getD i [] = (lv (i + 1)).map (levelRow G (lv i)) ∧
        (s.map LevelUnits.rightRows).getD i [] = (lv' (i + 1)).map (levelRow G' (lv' i)) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getD_eq_getElem _ _
      (by rwa [List.length_map]), List.getElem_map, List.getElem_map]
    exact (hs.describes i hi).rows_eq
  simp only [runLeaf, Bool.or_eq_true] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact (false_of_stillChain hG hc hstop hl lv
      (fun i hi => hs.isLevelList_left i (by simpa using hi))
      fun i hi => (hrows i (by simpa using hi)).1).elim
  · exact allowed_of_isVineLeaf hG hm hc hl lv
      (fun i hi => hs.isLevelList_left i (by simpa using hi))
      fun i hi => (hrows i (by simpa using hi)).1
  · exact allowed_of_isVineLeaf hG' hm hc' hl lv'
      (fun i hi => hs.isLevelList_right i (by simpa using hi))
      fun i hi => (hrows i (by simpa using hi)).2
  · exact hdead lv lv' s hs hl

/-- A length `n ≥ r` is an even number plus `r` or `r + 1`, so two runs cover all lengths. -/
theorem exists_even_add {n r : ℕ} (h : r ≤ n) :
    ∃ m, Even m ∧ (n = m + r ∨ n = m + (r + 1)) := by
  rcases Nat.even_or_odd (n - r) with he | ⟨j, hj⟩
  · exact ⟨n - r, he, Or.inl (by omega)⟩
  · exact ⟨2 * j, even_two_mul j, Or.inr (by omega)⟩

end SmallIndexSubfactors.Vines
