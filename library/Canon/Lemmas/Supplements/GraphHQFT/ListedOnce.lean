/-
Entries that a list holds once.
-/
import Mathlib.Data.List.NodupEquivFin

/-!
# Entries that stand in a list once

## Main results

* `Supplements.existsUnique_getElem?_iff`: an entry has one place in a list if it is in the list
  and not repeated.
* `Supplements.existsUnique_iff`: every box stands on a page once if none is missing and none is
  repeated.
-/

namespace Supplements

/-- An entry stands in a list once if it is in the list and not repeated. -/
theorem existsUnique_getElem?_iff {α : Type*} (l : List α) (a : α) :
    (∃! i : ℕ, l[i]? = some a) ↔ a ∈ l ∧ ¬ l.Duplicate a := by
  refine ⟨fun ⟨i, hi, hu⟩ => ⟨List.mem_of_getElem? hi, fun h => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨n, m, hnm, hn, hm⟩ := List.duplicate_iff_exists_distinct_get.1 h
    exact hnm.ne (Fin.ext ((hu n (by simp [hn])).trans (hu m (by simp [hm])).symm))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨i, List.getElem?_eq_getElem hi, fun j hj => by_contra fun hne => h' ?_⟩
    obtain ⟨hj', hj⟩ := List.getElem?_eq_some_iff.1 hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.duplicate_iff_exists_distinct_get.2 ⟨⟨j, hj'⟩, ⟨i, hi⟩, h, hj.symm, rfl⟩
    · exact List.duplicate_iff_exists_distinct_get.2 ⟨⟨i, hi⟩, ⟨j, hj'⟩, h, rfl, hj.symm⟩

/-- Every box stands on a page once if none is missing and none is repeated. -/
theorem existsUnique_iff {α κ : Type*} {page : List (κ ⊕ α)} :
    (∀ c, ∃! i : ℕ, (page.map Sum.getLeft?)[i]? = some (some c)) ↔
      (page.filterMap Sum.getLeft?).Nodup ∧ ∀ c, .inl c ∈ page := by
  have h (c : κ) : (page.map Sum.getLeft?).Duplicate (some c) ↔
      (page.filterMap Sum.getLeft?).Duplicate c := by
    induction page with
    | nil => simp
    | cons a r h => cases a <;> simp [List.duplicate_cons_iff, List.filterMap_cons, h]
  simp only [existsUnique_getElem?_iff, h, List.nodup_iff_forall_not_duplicate, forall_and]
  rw [and_comm]
  simp

/-- A page with a given list of boxes, each of which stands in the list once. -/
theorem nodup_and_mem {α κ : Type*} {page : List (κ ⊕ α)} {boxes : List (Option κ)}
    (h : page.map Sum.getLeft? = boxes) (h' : ∀ c, ∃! i : ℕ, boxes[i]? = some (some c)) :
    (page.filterMap Sum.getLeft?).Nodup ∧ ∀ c, .inl c ∈ page :=
  existsUnique_iff.1 (h.symm ▸ h')

end Supplements
