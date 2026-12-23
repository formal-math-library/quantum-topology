/-
The search from 5 chain edges read off from the search from 3.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Five
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Three
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Canon.Lemmas.Subfactor.Gap.ChainSucc

/-!
# Five chain edges from three

A pair of chains with five edges from an even depth `m` is a pair of chains with three edges from
depth `m + 2`, and the filters of the search are sound at either depth. So the states at which
the search from three edges stops, behind two further edges, cover the search from five edges.
Those that are not states at which the search from five edges stops have a depth that fails the
filters.

## Main definitions

* `FarTopology.Subf.depthPasses`: the filters on one depth of a state, given the depths below.

## Main results

* `FarTopology.Subf.depthPasses_of_isTruncationFrom`: every depth of a truncation passes sound
  filters.
* `FarTopology.Subf.exists_isTruncationFrom_chainState_two_append`: a truncation from depth
  `m + 2` behind chains is one from depth `m`.
* `FarTopology.Subf.exists_mem_residualFive_of_three`: the states from five edges.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The depth `j + 1` of a state passes the tests on it, given the depths below. -/
noncomputable def depthPasses (F : StateFilters) (s : List LevelUnits) (j : ℕ) : Bool :=
  match s[j]? with
  | none => true
  | some (.odd u) => F.paired (s.take j) u
  | some (.even l r) => F.orbitLeft (s.take j) l && F.orbitRight (s.take j) r

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'} {m : ℕ}
  {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}

/-- **Every depth of a truncation passes sound filters.** -/
theorem depthPasses_of_isTruncationFrom {F : StateFilters} (hF : F.SoundFrom D m)
    (h : IsTruncationFrom D m lv lv' s) (j : ℕ) : depthPasses F s j = true := by
  classical
  rcases Nat.lt_or_ge j s.length with hj | hj
  swap
  · simp [depthPasses, List.getElem?_eq_none hj]
  obtain ⟨t, rest, hs, rfl⟩ : ∃ t rest, s = t ++ s[j] :: rest ∧ t.length = j :=
    ⟨s.take j, s.drop (j + 1), by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop],
      List.length_take_of_le hj.le⟩
  have hget : s[t.length]? = some s[t.length] := List.getElem?_eq_getElem hj
  have htake : s.take t.length = t := by rw [hs]; exact List.take_left
  have ht : IsTruncationFrom D m lv lv' t := by
    refine ⟨h.even, h.length_left, h.length_right, fun i hi => h.isLevelList_left i (by omega),
      fun i hi => h.isLevelList_right i (by omega), fun i hi => ?_⟩
    have hti : t[i] = s[i]'(hi.trans hj) := by
      rw [List.getElem_of_eq htake.symm hi, List.getElem_take]
    rw [hti]
    exact h.describes i (hi.trans hj)
  have hd := h.describes t.length hj
  have hnodup := (h.isLevelList_left (t.length + 1) hj).1
  have hnodup' := (h.isLevelList_right (t.length + 1) hj).1
  simp only [depthPasses, hget, htake]
  cases hu : s[t.length] with
  | odd u =>
    rw [hu] at hd
    obtain ⟨ho, ws, hw, -, rfl⟩ := hd
    exact hF.paired lv lv' t ht ho ws (List.Nodup.of_map _ (hw ▸ hnodup)) _ (List.Perm.refl _)
  | even l r =>
    rw [hu] at hd
    obtain ⟨he, os, os', hw, hw', rfl, rfl⟩ := hd
    exact Bool.and_eq_true_iff.2
      ⟨hF.orbitLeft lv lv' t ht he os (List.Nodup.of_map _ (hw ▸ hnodup)) _ (List.Perm.refl _),
        hF.orbitRight lv lv' t ht he os' (List.Nodup.of_map _ (hw' ▸ hnodup')) _
          (List.Perm.refl _)⟩

/-- **A truncation from depth `m + 2` behind chains is one from depth `m`.** -/
theorem exists_isTruncationFrom_chainState_two_append (hm : Even m) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + 2 + 1) c) (hc' : G'.IsChainOf (m + 2 + 1) c')
    (h : IsTruncationFrom D (m + 2) lv lv' s) :
    ∃ kv kv', IsTruncationFrom D m kv kv' (chainState 2 ++ s) := by
  obtain ⟨kv, kv', hk, heq⟩ := exists_isTruncationFrom_chainState D hm (r := 2) hc hc'
  have hlen : (chainState 2).length = 2 := length_chainState 2
  have h0 : lv 0 = kv 2 := by
    rw [(heq 2 le_rfl).1]
    exact levelList_eq_chain hc (by omega) (h.isLevelList_left 0 (Nat.zero_le _))
  have h0' : lv' 0 = kv' 2 := by
    rw [(heq 2 le_rfl).2]
    exact levelList_eq_chain hc' (by omega) (h.isLevelList_right 0 (Nat.zero_le _))
  set jv := fun j => if j < 2 then kv j else lv (j - 2) with hjv
  set jv' := fun j => if j < 2 then kv' j else lv' (j - 2) with hjv'
  have hlow : ∀ i, i ≤ 2 → jv i = kv i ∧ jv' i = kv' i := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact ⟨if_pos hi, if_pos hi⟩
    · simp [hjv, hjv', h0, h0']
  have hhigh : ∀ i, jv (i + 2) = lv i ∧ jv' (i + 2) = lv' i := fun i => by simp [hjv, hjv']
  refine ⟨jv, jv', hm, by rw [(hlow 0 (by omega)).1]; exact hk.length_left,
    by rw [(hlow 0 (by omega)).2]; exact hk.length_right, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩ <;> rw [List.length_append, hlen] at hi <;>
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · rw [(hlow i hi2.le).1]
    exact hk.isLevelList_left i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [(hhigh j).1, show m + (j + 2) = m + 2 + j by omega]
    exact h.isLevelList_left j (by omega)
  · rw [(hlow i hi2.le).2]
    exact hk.isLevelList_right i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [(hhigh j).2, show m + (j + 2) = m + 2 + j by omega]
    exact h.isLevelList_right j (by omega)
  · rw [(hlow i hi2.le).1, (hlow i hi2.le).2, (hlow (i + 1) hi2).1, (hlow (i + 1) hi2).2,
      List.getElem_append_left (by omega)]
    exact hk.describes i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [(hhigh j).1, (hhigh j).2, show j + 2 + 1 = j + 1 + 2 by omega, (hhigh (j + 1)).1,
      (hhigh (j + 1)).2, List.getElem_append_right (by omega)]
    simp only [hlen, Nat.add_sub_cancel, show m + (j + 2) = m + 2 + j by omega]
    exact h.describes j (by omega)

/-- The states at which the search from three edges stops, without the chain. -/
def suffixesThree : List (List LevelUnits) :=
  fiveQuarterWeedsThree ++ fiveQuarterTailsThree ++ fiveQuarterFinishedThree

/-- The positions in `suffixesThree` of the states that do not occur from five edges. -/
def positionsNotFive : List ℕ :=
  [59, 63, 67, 101, 102, 104, 107, 124, 125, 127, 129, 144, 154, 159, 160]

/-- The other states are those at which the search from five edges stops. -/
theorem filter_suffixesThree_eq :
    (suffixesThree.zipIdx.filter fun x => !positionsNotFive.contains x.2).map Prod.fst =
      fiveQuarterWeedsFive ++ fiveQuarterTailsFive ++ fiveQuarterFinishedFive := by
  decide +kernel

/-- Behind five edges each of the states of `positionsNotFive` has a depth that fails. -/
theorem failsDepth_positionsNotFive :
    (positionsNotFive.all fun i =>
      let s := chainState 5 ++ suffixesThree.getD i []
      (List.range s.length).any fun j => !depthPasses (searchFilters 5251 1000) s j) = true := by
  decide +kernel

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The states from five edges.** Behind chains up to depth `m + 5`, a truncation from `m + 2`
recorded by a state at which the search from three edges stops gives one from `m` recorded by a
state at which the search from five edges stops. -/
theorem exists_mem_residualFive_of_three (hst : L.IsStandard)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) (hm : Even m) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 5 + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 5 + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}
    (ht : t ∈ fiveQuarterResidualThree)
    (h : IsTruncationFrom (depthMatching L hst) (m + 2) lv lv' t) :
    ∃ t' ∈ fiveQuarterResidualFive, ∃ kv kv',
      IsTruncationFrom (depthMatching L hst) m kv kv' t' := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨kv, kv', hk⟩ := exists_isTruncationFrom_chainState_two_append hm
    (hc.mono (by omega)) (hc'.mono (by omega)) h
  rw [← List.append_assoc, show chainState 2 ++ chainState 3 = chainState 5 from rfl] at hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show u ∈ suffixesThree from hu)
  by_cases hdrop : i ∈ positionsNotFive
  · obtain ⟨j, -, hj⟩ :=
      List.any_eq_true.1 (List.all_eq_true.1 failsDepth_positionsNotFive i hdrop)
    rw [List.getD_eq_getElem _ _ hi, depthPasses_of_isTruncationFrom
      (soundFrom_searchFilters hst (by push_cast; linarith) m) hk j] at hj
    simp at hj
  · refine ⟨_, List.mem_map_of_mem ?_, kv, kv', hk⟩
    rw [← filter_suffixesThree_eq]
    exact List.mem_map.2 ⟨(suffixesThree[i], i), List.mem_filter.2
      ⟨List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), by simpa using hdrop⟩, rfl⟩

end FarTopology.Subf
