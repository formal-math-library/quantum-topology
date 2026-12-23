import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.FastClosing

/-!
# An entry closes by the pruned children, under further filters

When the filters of the search on all parts of a new depth are joined with others, the pruned
children still list all children, and those that fail the further test on whole states need not be
looked up.

## Main definitions

* `FarTopology.Subfactor.closesPruned`: the test on an entry.

## Main results

* `FarTopology.Subfactor.closesWith_of_closesPruned`: the search closes if all entries pass it.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subfactor

/-- Every pruned child of the entry `i` of `T` is a later entry or one of `res` up to relabelling,
or fails the test of `F` on whole states. -/
noncomputable def closesPruned (k p q : ℕ) (F : StateFilters) (T res : List (List LevelUnits))
    (i : ℕ) : Bool :=
  (Subf.fastChildren k p q (T.getD i [])).all fun c =>
    Subf.listedIn (T.drop (i + 1)) c || (Subf.listedIn res c || !F.whole c)

/-- The children under the filters of the search on all parts, joined with `F`, are pruned
children that pass `F` on whole states. -/
theorem mem_fastChildren_of_inter {k p q : ℕ} {F : StateFilters} {s c : List LevelUnits}
    (hc : c ∈ children k ((Subf.closedFilters p q).inter F) s) :
    c ∈ Subf.fastChildren k p q s ∧ F.whole c = true := by
  have hW : ∀ c, ((Subf.closedFilters p q).inter F).whole c = true → wholeAssocTest c = true :=
    fun _ h => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
  refine ⟨?_, (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc).2).2⟩
  rw [Subf.fastChildren]
  split
  next h =>
    exact Subf.mem_fastPaired h
      (fun _ hu => (Bool.and_eq_true_iff.1 hu).1)
      hW hc
  next h =>
    exact Subf.mem_fastOrbit_of_filters (fun _ hu => (Bool.and_eq_true_iff.1 hu).1)
      (fun _ hu => (Bool.and_eq_true_iff.1 hu).1) hW (by omega) hc

/-- **The search closes** if all entries of the table pass the test. -/
theorem closesWith_of_closesPruned {k p q : ℕ} {F : StateFilters}
    {T res : List (List LevelUnits)}
    (h : ∀ i, i < T.length → closesPruned k p q F T res i = true) :
    closesWith k ((Subf.closedFilters p q).inter F)
      (fun s => res.any fun t => sameSizes s t && sameUpTo s t) T = true := by
  refine closesWith_of_forall fun i hi => ?_
  have hi' := h i hi
  simp only [closesPruned, List.all_eq_true, Bool.or_eq_true] at hi'
  simp only [entryCloses, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
  refine Or.inr fun c hc => ?_
  obtain ⟨hmem, hF⟩ := mem_fastChildren_of_inter hc
  rcases hi' c hmem with ht | ht | ht
  · simp only [Subf.listedIn, List.any_eq_true, Bool.and_eq_true] at ht
    obtain ⟨t, ht, -, -, hsame⟩ := ht
    exact Or.inr ⟨t, ht, hsame⟩
  · simp only [Subf.listedIn, List.any_eq_true, Bool.and_eq_true] at ht
    obtain ⟨t, ht, -, hsame⟩ := ht
    exact Or.inl ⟨t, ht, Bool.and_eq_true_iff.2 hsame⟩
  · simp [hF] at ht

end FarTopology.Subfactor
