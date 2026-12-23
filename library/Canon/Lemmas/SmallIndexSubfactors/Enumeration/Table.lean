/-
A search that keeps one state of each kind up to relabelling.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Relabel

/-!
# The search by a table of representatives

A table lists states so that each of them is a leaf or has all its children among the leaves and,
up to relabelling, the later entries. A truncation recorded by an entry then leads to one that
records a leaf.

## Main results

* `SmallIndexSubfactors.Enumeration.closesWith`: the test on a table.
* `SmallIndexSubfactors.Enumeration.closesWith_of_forall`: the test entry by entry.
* `SmallIndexSubfactors.Enumeration.exists_leaf_of_closesWith`: its soundness.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- An entry `s` is a leaf, or each child of it is a leaf or, up to relabelling, one of the
entries `later`. -/
noncomputable def entryCloses (k : ℕ) (F : StateFilters) (leaf : List LevelUnits → Bool)
    (later : List (List LevelUnits)) (s : List LevelUnits) : Bool :=
  leaf s || (children k F s).all fun c => leaf c || later.any (sameUpTo c)

/-- Every entry of the table closes with the entries after it. -/
noncomputable def closesWith (k : ℕ) (F : StateFilters) (leaf : List LevelUnits → Bool) :
    List (List LevelUnits) → Bool
  | [] => true
  | s :: rest => entryCloses k F leaf rest s && closesWith k F leaf rest

/-- A table closes when each of its entries closes with the entries after it. -/
theorem closesWith_of_forall {k : ℕ} {F : StateFilters} {leaf : List LevelUnits → Bool} :
    ∀ {T : List (List LevelUnits)},
      (∀ i, i < T.length → entryCloses k F leaf (T.drop (i + 1)) (T.getD i []) = true) →
      closesWith k F leaf T = true
  | [], _ => rfl
  | s :: rest, h => by
    rw [closesWith, Bool.and_eq_true]
    exact ⟨by simpa using h 0 (by simp), closesWith_of_forall fun i hi => by
      simpa using h (i + 1) (by simpa using hi)⟩

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ} {k : ℕ}

/-- **The search by a table.** If a table closes, a truncation recorded by one of its entries
gives a truncation at the same offset recorded by a leaf. -/
theorem exists_leaf_of_closesWith (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (hk : d ^ 2 < k + 1) (hk' : d' ^ 2 < k + 1) {D : DepthMatching G G'} {F : StateFilters}
    {m : ℕ} (hF : F.SoundFrom D m) {leaf : List LevelUnits → Bool} :
    ∀ {T : List (List LevelUnits)}, closesWith k F leaf T = true →
      ∀ {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}, s ∈ T →
        IsTruncationFrom D m lv lv' s →
        ∃ lv₁ lv₁' s₁, IsTruncationFrom D m lv₁ lv₁' s₁ ∧ leaf s₁ = true
  | [], _, _, _, _, hs, _ => absurd hs List.not_mem_nil
  | a :: rest, hT, lv, lv', s, hs, h => by
    simp only [closesWith, Bool.and_eq_true] at hT
    obtain ⟨ha, hrest⟩ := hT
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only [entryCloses, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at ha
      rcases ha with ha | ha
      · exact ⟨lv, lv', s, h, ha⟩
      · obtain ⟨c, hc, kv, kv', hk₁, -⟩ := exists_child_from hG hG' hk hk' hF h
        rcases ha c hc with hl | ⟨t, ht, hct⟩
        · exact ⟨kv, kv', c, hk₁, hl⟩
        · obtain ⟨jv, jv', hj⟩ := hk₁.exists_of_sameUpTo hct
          exact exists_leaf_of_closesWith hG hG' hk hk' hF hrest ht hj
    · exact exists_leaf_of_closesWith hG hG' hk hk' hF hrest hs h

end SmallIndexSubfactors.Enumeration
