import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# A translated truncation with its chain in front

A state recorded from an even depth `m` of two chains becomes a state recorded from the base
when the chain state of `m` edges is put in front of it.

## Main results

* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exists_chainState_append`.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- The enumeration of a depth of a chain is unique. -/
theorem levelList_unique {W : Type*} {H : WGraph W} {m : ℕ} {b : ℕ → W} {p q : List W}
    (hb : H.IsChainOf (m + 1) b) (hp : IsLevelList H m p) (hq : IsLevelList H m q) : p = q := by
  have hone : ∀ l, IsLevelList H m l → l = [b m] := fun l hl =>
    List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hl.1 (List.nodup_singleton _)).2 fun v =>
      ⟨fun hv => List.mem_singleton.2 ((hb.1 m (Nat.lt_succ_self m)).2 v ((hl.2 v).1 hv)),
        fun hv => (hl.2 v).2 (List.mem_singleton.1 hv ▸ (hb.1 m (Nat.lt_succ_self m)).1)⟩)
  rw [hone p hp, hone q hq]

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'}
  {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}

/-- A translated truncation of two chains is, with the chain state in front, a truncation from
the base. -/
theorem IsTruncationFrom.exists_chainState_append {m : ℕ} (h : IsTruncationFrom D m lv lv' s)
    {c : ℕ → V} {c' : ℕ → V'} (hc : G.IsChainOf (m + 1) c) (hc' : G'.IsChainOf (m + 1) c') :
    ∃ l l', IsTruncationFrom D 0 l l' (chainState m ++ s) := by
  obtain ⟨a, a', ha, -⟩ := exists_isTruncationFrom_chainState D ⟨0, rfl⟩ (r := m)
    (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add])
  have hm := length_chainState m
  have h0 : a m = lv 0 := levelList_unique hc
    (by simpa [hm] using ha.isLevelList_left m hm.ge)
    (by simpa using h.isLevelList_left 0 (Nat.zero_le _))
  have h0' : a' m = lv' 0 := levelList_unique hc'
    (by simpa [hm] using ha.isLevelList_right m hm.ge)
    (by simpa using h.isLevelList_right 0 (Nat.zero_le _))
  let l := fun i => if i ≤ m then a i else lv (i - m)
  let l' := fun i => if i ≤ m then a' i else lv' (i - m)
  have hl : ∀ j, l (m + j) = lv j ∧ l' (m + j) = lv' j := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [l, l', h0, h0']
    · simp [l, l', show ¬ m + j ≤ m by omega]
  refine ⟨l, l', ⟨⟨0, rfl⟩, by simpa [l] using ha.length_left, by simpa [l'] using ha.length_right,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [List.length_append, hm] at hi
    by_cases him : i ≤ m
    · simpa [l, him] using ha.isLevelList_left i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le him)
      rw [(hl j).1, Nat.zero_add]
      exact h.isLevelList_left j (by omega)
  · rw [List.length_append, hm] at hi
    by_cases him : i ≤ m
    · simpa [l', him] using ha.isLevelList_right i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le him)
      rw [(hl j).2, Nat.zero_add]
      exact h.isLevelList_right j (by omega)
  · rw [List.length_append, hm] at hi
    by_cases him : i < m
    · rw [List.getElem_append_left (by rwa [hm])]
      have := ha.describes i (by rwa [hm])
      simpa [l, l', him.le, Nat.succ_le_of_lt him] using this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt him)
      rw [List.getElem_append_right (by rw [hm]; omega), Nat.zero_add, (hl j).1, (hl j).2,
        Nat.add_assoc, (hl (j + 1)).1, (hl (j + 1)).2]
      simp only [hm, Nat.add_sub_cancel_left]
      exact h.describes j (by omega)

end SmallIndexSubfactors.Enumeration
