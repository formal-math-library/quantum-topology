/-
An entry of a table closes by the pruned children.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.OrbitComplete
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.PairedComplete

/-!
# An entry closes by the pruned children

The children are looked up in a block of later entries and in the states at which the search
stops, sorted out by a number made of the degrees at each depth, before they are tested.

## Main definitions

* `FarTopology.Subf.listedIn`: a state of a list up to relabelling, of the same degrees.
* `FarTopology.Subf.closesInBlock`: the test on an entry.

## Main results

* `FarTopology.Subf.entryCloses_of_closesInBlock`: it implies that the entry closes.
* `FarTopology.Subf.entryCloses_of_fast`: the same for the test against all later entries.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- A number made of the degrees of a depth and of those of the depth below towards it. -/
noncomputable def degreeCode (R : List (List ℕ)) : ℕ :=
  (R.map fun r => 1 + 64 * r.sum + 4096 * (r.sum * r.sum)).sum +
    16777216 * ((R.foldr (List.zipWith Nat.add) (List.replicate (R.headD []).length 0)).map
      fun a => a * a).sum

/-- A number made of the degrees and the numbers of units at all depths, each graph by itself. -/
noncomputable def stateCode (s : List LevelUnits) : ℕ :=
  s.foldl (fun a u => (((a * 1099511627776 + degreeCode u.leftRows) * 1099511627776 +
    degreeCode u.rightRows) * 256 + u.leftUnits.length) * 256 + u.rightUnits.length) 1

/-- A state of the list up to relabelling, looked for among those of the same degrees. -/
noncomputable def listedIn (B : List (List LevelUnits)) (c : List LevelUnits) : Bool :=
  B.any fun t => Nat.beq (stateCode c) (stateCode t) && (sameSizes c t && sameUpTo c t)

/-- Every pruned child of the entry `i` of `T` is one of the `n` entries from `lo` on or one of
`res`, or passes `dead`. -/
noncomputable def closesInBlock (k p q : ℕ) (dead : List LevelUnits → Bool)
    (T res : List (List LevelUnits)) (lo n i : ℕ) : Bool :=
  (fastChildren k p q (T.getD i [])).all fun c =>
    listedIn ((T.drop lo).take n) c || (listedIn res c || dead c)

/-- Every child is among the pruned children. -/
theorem mem_fastChildren {k p q : ℕ} {s c : List LevelUnits}
    (hc : c ∈ children k (closedFilters p q) s) : c ∈ fastChildren k p q s := by
  rw [fastChildren]
  split
  next h =>
    exact mem_fastPaired h
      (fun _ hu => hu)
      (fun _ hc => (Bool.and_eq_true_iff.1 hc).1) hc
  next h => exact mem_fastOrbit (by omega) hc

/-- **The test on an entry.** An entry whose pruned children are all found among later entries or
pass `leaf` closes. -/
theorem entryCloses_of_closesInBlock {k p q : ℕ} {dead leaf : List LevelUnits → Bool}
    {T res : List (List LevelUnits)} {lo n i : ℕ} (hlo : i < lo)
    (hdead : ∀ c, dead c = true → leaf c = true)
    (hres : ∀ c, (res.any fun t => sameSizes c t && sameUpTo c t) = true → leaf c = true)
    (h : closesInBlock k p q dead T res lo n i = true) :
    entryCloses k (closedFilters p q) leaf (T.drop (i + 1)) (T.getD i []) = true := by
  simp only [closesInBlock, List.all_eq_true, Bool.or_eq_true] at h
  simp only [entryCloses, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
  refine Or.inr fun c hc => ?_
  rcases h c (mem_fastChildren hc) with hb | hr | hd
  · simp only [listedIn, List.any_eq_true, Bool.and_eq_true] at hb
    obtain ⟨t, ht, -, -, hsame⟩ := hb
    refine Or.inr ⟨t, ?_, hsame⟩
    obtain ⟨j, hj⟩ : ∃ j, lo = i + 1 + j := ⟨lo - (i + 1), by omega⟩
    have := List.mem_of_mem_take ht
    rw [hj, ← List.drop_drop] at this
    exact List.mem_of_mem_drop this
  · simp only [listedIn, List.any_eq_true, Bool.and_eq_true] at hr
    obtain ⟨t, ht, -, hsame⟩ := hr
    exact Or.inl (hres c (List.any_eq_true.2 ⟨t, ht, Bool.and_eq_true_iff.2 hsame⟩))
  · exact Or.inl (hdead c hd)

/-- **The test against all later entries.** An entry whose pruned children are leaves or later
entries closes. -/
theorem entryCloses_of_fast {k p q : ℕ} {leaf : List LevelUnits → Bool}
    {later : List (List LevelUnits)} {s : List LevelUnits}
    (h : (leaf s || (fastChildren k p q s).all fun c =>
      leaf c || later.any fun t => sameSizes c t && sameUpTo c t) = true) :
    entryCloses k (closedFilters p q) leaf later s = true := by
  simp only [entryCloses, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at h ⊢
  exact h.imp_right fun h c hc =>
    (h c (mem_fastChildren hc)).imp_right fun ⟨t, ht, h'⟩ => ⟨t, ht, h'.2⟩

end FarTopology.Subf
