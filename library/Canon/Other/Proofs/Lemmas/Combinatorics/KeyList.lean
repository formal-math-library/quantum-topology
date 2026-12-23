import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort

/-!
# Indices listed by increasing keys

The finitely many indices of a tuple of distinct keys, listed so that the keys increase.

## Main results

* `Canon.keyList_eq_iff`: the only such list.
* `Canon.restList_eq_restList`: the list without one index depends only on the other keys' order.
-/

namespace Canon

universe u

variable {r : ℕ} {K : Type u} [LinearOrder K]

/-- The indices, by increasing key. -/
def keyList (k : Fin r → K) : List (Fin r) := List.ofFn (Tuple.sort k)

theorem mem_keyList (k : Fin r → K) (i : Fin r) : i ∈ keyList k :=
  List.mem_ofFn.2 ⟨(Tuple.sort k).symm i, (Tuple.sort k).apply_symm_apply i⟩

theorem nodup_keyList (k : Fin r → K) : (keyList k).Nodup :=
  List.nodup_ofFn.2 (Tuple.sort k).injective

theorem keyList_perm (k k' : Fin r → K) : (keyList k).Perm (keyList k') :=
  (List.perm_ext_iff_of_nodup (nodup_keyList k) (nodup_keyList k')).2 fun i => by
    simp [mem_keyList]

variable {k k' : Fin r → K}

theorem pairwise_keyList (hk : Function.Injective k) :
    (keyList k).Pairwise fun i j => k i < k j :=
  List.pairwise_ofFn.2 fun _ _ h =>
    (Tuple.monotone_sort k).strictMono_of_injective (hk.comp (Tuple.sort k).injective) h

/-- The list is the only one of all indices in which the keys increase. -/
theorem keyList_eq_iff (hk : Function.Injective k) {l : List (Fin r)} :
    keyList k = l ↔ l.Pairwise (fun i j => k i < k j) ∧ ∀ i, i ∈ l := by
  refine ⟨fun h => h ▸ ⟨pairwise_keyList hk, mem_keyList k⟩, fun h => ?_⟩
  have : Std.Irrefl fun i j => k i < k j := ⟨fun i => lt_irrefl (k i)⟩
  exact List.Perm.eq_of_pairwise (le := fun i j => k i < k j)
    (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _)) (pairwise_keyList hk) h.1
    ((List.perm_ext_iff_of_nodup (nodup_keyList k) h.1.nodup).2 fun i =>
      iff_of_true (mem_keyList k i) (h.2 i))

/-- Keys with the same comparisons give the same list. -/
theorem keyList_eq_keyList (hk : Function.Injective k) (hk' : Function.Injective k')
    (h : ∀ i j, k i < k j → k' i < k' j) : keyList k' = keyList k :=
  (keyList_eq_iff hk').2 ⟨(pairwise_keyList hk).imp (h _ _), mem_keyList k⟩

/-- An index is listed before another exactly when its key is smaller. -/
theorem idxOf_lt_idxOf_iff (hk : Function.Injective k) (i j : Fin r) :
    (keyList k).idxOf i < (keyList k).idxOf j ↔ k i < k j := by
  have key : ∀ a b, k a < k b → (keyList k).idxOf a < (keyList k).idxOf b := fun a b h => by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · have := List.pairwise_iff_getElem.1 (pairwise_keyList hk) _ _
        (List.idxOf_lt_length_iff.2 (mem_keyList k b))
        (List.idxOf_lt_length_iff.2 (mem_keyList k a)) hc
      rw [List.getElem_idxOf, List.getElem_idxOf] at this
      exact lt_asymm h this
    · exact h.ne (congrArg k ((List.idxOf_inj (mem_keyList k b)).1 hc).symm)
  refine ⟨fun h => ?_, key i j⟩
  rcases lt_trichotomy (k i) (k j) with h' | h' | h'
  · exact h'
  · exact absurd h (by rw [hk h']; exact lt_irrefl _)
  · exact absurd h (key j i h').not_gt

/-- The list without one index. -/
def restList (k : Fin r → K) (j : Fin r) : List (Fin r) := (keyList k).filter (· ≠ j)

theorem mem_restList {j i : Fin r} : i ∈ restList k j ↔ i ≠ j := by
  simp [restList, mem_keyList]

theorem nodup_cons_restList (k : Fin r → K) (j : Fin r) : (j :: restList k j).Nodup :=
  List.nodup_cons.2 ⟨fun h => mem_restList.1 h rfl, (nodup_keyList k).filter _⟩

theorem cons_restList_perm (k : Fin r → K) (j : Fin r) : (j :: restList k j).Perm (keyList k) :=
  (List.perm_ext_iff_of_nodup (nodup_cons_restList k j) (nodup_keyList k)).2 fun i => by
    simp [mem_keyList, mem_restList, em]

/-- The list without `j` depends only on how the other keys compare. -/
theorem restList_eq_restList (hk : Function.Injective k) (hk' : Function.Injective k') {j : Fin r}
    (h : ∀ a b, a ≠ j → b ≠ j → k a < k b → k' a < k' b) : restList k' j = restList k j := by
  have : Std.Irrefl fun a b => k' a < k' b := ⟨fun a => lt_irrefl (k' a)⟩
  refine List.Perm.eq_of_pairwise (le := fun a b => k' a < k' b)
    (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    ((pairwise_keyList hk').filter _) ?_ ((keyList_perm k' k).filter _)
  exact ((pairwise_keyList hk).filter (fun x => decide (x ≠ j))).imp_of_mem fun ha hb hab =>
    h _ _ (mem_restList.1 ha) (mem_restList.1 hb) hab

end Canon
