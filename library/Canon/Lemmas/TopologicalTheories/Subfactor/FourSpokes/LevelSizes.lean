import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters

/-!
# Extending a recorded truncation when the sizes of the depths are known

The filters `levelSizeFilters b` keep the states that have `b i` vertices at depth `i + 1` in
both graphs for every `i < b.length`; they are sound for graphs with these sizes. So `n` steps of
the search above a recorded truncation give a recorded truncation.

## Main definitions

* `FarTopology.Subf.levelSizeFilters`: the filters.
* `FarTopology.Subf.descendants`: the states `n` steps above a state.

## Main results

* `FarTopology.Subf.soundFrom_levelSizeFilters`: the filters are sound.
* `FarTopology.Subf.exists_descendant`: one of the descendants records a truncation.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The tests that both graphs have the sizes `b` at the depths from `1` on that it lists. -/
noncomputable def levelSizeFilters (b : List ℕ) : StateFilters where
  paired _ _ := true
  orbitLeft _ _ := true
  orbitRight _ _ := true
  whole s := (List.range s.length).all fun i => Nat.ble b.length i ||
    ((s.getD i (.even [] [])).leftRows.length == b.getD i 0 &&
      (s.getD i (.even [] [])).rightRows.length == b.getD i 0)

/-- The states `n` steps of the search above `s`. -/
noncomputable def descendants (k : ℕ) (F : StateFilters) :
    ℕ → List LevelUnits → List (List LevelUnits)
  | 0, s => [s]
  | n + 1, s => (children k F s).flatMap (descendants k F n)

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- The size of an enumerated depth. -/
theorem length_eq_card_level (hG : G.IsGraded d) {n : ℕ} {l : List V} (hl : IsLevelList G n l) :
    l.length = (G.level n).card := by
  classical
  rw [← List.toFinset_card_of_nodup hl.1]
  exact congrArg Finset.card (Finset.ext fun v => by rw [List.mem_toFinset, hG.mem_level, hl.2])

/-- **The filters are sound** for graphs with these sizes of the depths. -/
theorem soundFrom_levelSizeFilters (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (D : DepthMatching G G') {m : ℕ} {b : List ℕ}
    (hb : ∀ i < b.length, (G.level (m + i + 1)).card = b.getD i 0 ∧
      (G'.level (m + i + 1)).card = b.getD i 0) :
    (levelSizeFilters b).SoundFrom D m where
  paired _ _ _ _ _ _ _ _ _ := rfl
  orbitLeft _ _ _ _ _ _ _ _ _ := rfl
  orbitRight _ _ _ _ _ _ _ _ _ := rfl
  whole lv lv' s h := by
    simp only [levelSizeFilters, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.ble_eq,
      Bool.and_eq_true, beq_iff_eq]
    intro i hi
    refine (le_or_gt b.length i).imp_right fun hlt => ?_
    obtain ⟨hl, hr⟩ := (h.describes i hi).rows_eq
    rw [List.getD_eq_getElem _ _ hi, hl, hr, List.length_map, List.length_map,
      length_eq_card_level hG (h.isLevelList_left (i + 1) hi),
      length_eq_card_level hG' (h.isLevelList_right (i + 1) hi), ← Nat.add_assoc]
    exact hb i hlt

/-- **A recorded truncation extends by any number of steps** through sound filters. -/
theorem exists_descendant (hG : G.IsGraded d) (hG' : G'.IsGraded d') {k : ℕ}
    (hk : d ^ 2 < k + 1) (hk' : d' ^ 2 < k + 1) {D : DepthMatching G G'} {F : StateFilters}
    {m : ℕ} (hF : F.SoundFrom D m) :
    ∀ (n : ℕ) {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits},
      IsTruncationFrom D m lv lv' s →
        ∃ t ∈ descendants k F n s, ∃ kv kv', IsTruncationFrom D m kv kv' t
  | 0, lv, lv', s, h => ⟨s, List.mem_singleton_self s, lv, lv', h⟩
  | n + 1, _, _, _, h => by
    obtain ⟨c, hc, kv, kv', hk₁, -⟩ := exists_child_from hG hG' hk hk' hF h
    obtain ⟨t, ht, ht'⟩ := exists_descendant hG hG' hk hk' hF n hk₁
    exact ⟨t, List.mem_flatMap.2 ⟨c, hc, ht⟩, ht'⟩

end FarTopology.Subf
