import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# Runs from consecutive chain lengths cover every branch depth

If a pair of graded graphs branches at a depth `n ≥ a` and tables close for the runs from
`a, …, R + 1` chain edges, those with `r < R` used at offset `0` and those from `R` and `R + 1`
at every even offset, then the pair has a truncation that is a leaf of one of the runs.

## Main results

* `SmallIndexSubfactors.exists_leaf_of_tables`: the cover.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- **The cover by tables.** Let the filters be sound for a matching at every even offset and let
the two graphs be chains up to the branch depth `n ≥ a` of the first. When the tables from
`a, …, R + 1` chain edges close, some run `r` is used at an even offset `m` with `n = m + r`,
`m = 0` unless `R ≤ r`, and ends in a truncation that is accepted by `leaf r`. -/
theorem exists_leaf_of_tables (hG : G.IsGraded d) (hG' : G'.IsGraded d') {k : ℕ}
    (hk : d ^ 2 < k + 1) (hk' : d' ^ 2 < k + 1) (D : DepthMatching G G') {F : StateFilters}
    (hF : ∀ m, Even m → F.SoundFrom D m) {n : ℕ} {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (n + 1) c) (hc' : G'.IsChainOf (n + 1) c') (hn : ¬ G.IsChain (n + 2))
    {a R : ℕ} (ha : a ≤ n) (hR : a ≤ R) {leaf : ℕ → List LevelUnits → Bool}
    (hrun : ∀ r ∈ List.range' a (R + 2 - a), ∃ T, closesWith k F
      (fun s => stillChain r (s.map LevelUnits.leftRows) || leaf r s) (chainState r :: T) = true) :
    ∃ m r lv lv' s, n = m + r ∧ Even m ∧ a ≤ r ∧ (m = 0 ∨ R ≤ r) ∧
      IsTruncationFrom D m lv lv' s ∧ leaf r s = true := by
  -- the run that covers a branch at depth `n`
  obtain ⟨m, r, rfl, hm, har, hr, hmr⟩ : ∃ m r, n = m + r ∧ Even m ∧ a ≤ r ∧ r ≤ R + 1 ∧
      (m = 0 ∨ R ≤ r) := by
    rcases Nat.lt_or_ge n R with hn' | hn'
    · exact ⟨0, n, (Nat.zero_add n).symm, ⟨0, rfl⟩, ha, by omega, Or.inl rfl⟩
    · obtain ⟨m, hm, h | h⟩ := exists_even_add hn'
      · exact ⟨m, R, h, hm, hR, by omega, Or.inr le_rfl⟩
      · exact ⟨m, R + 1, h, hm, by omega, le_rfl, Or.inr (by omega)⟩
  obtain ⟨lv₀, lv₀', h₀, -⟩ := exists_isTruncationFrom_chainState D hm hc hc'
  obtain ⟨T, hT⟩ := hrun r (List.mem_range'_1.2 ⟨har, by omega⟩)
  obtain ⟨lv, lv', s, hs, hl⟩ :=
    exists_leaf_of_closesWith hG hG' hk hk' (hF m hm) hT List.mem_cons_self h₀
  rw [Bool.or_eq_true] at hl
  rcases hl with hl | hl
  · refine (false_of_stillChain hG hc hn hl lv
      (fun i hi => hs.isLevelList_left i (by simpa using hi)) fun i hi => ?_).elim
    rw [List.length_map] at hi
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    exact (hs.describes i hi).rows_eq.1
  · exact ⟨m, r, lv, lv', s, rfl, hm, har, hmr, hs, hl⟩

end SmallIndexSubfactors
