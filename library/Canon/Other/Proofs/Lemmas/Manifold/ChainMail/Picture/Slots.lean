import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Sorting a row one place at a time

The rows met on the way from a row to a permutation of it, when at each step the entry wanted next
is carried to the left past the entries that stand before it.

## Main definitions

* `Canon.ChainMail.restRow`, `Canon.ChainMail.slot`: the part still to sort and the places of the
  entries after a number of steps;
* `Canon.ChainMail.IsPassed`: the entries passed in a step.

## Main results

* `Canon.ChainMail.slot_succ`: how one step moves the places.
-/

namespace Canon.ChainMail

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The entries not yet in place after `k` steps, in their first order. -/
def restRow (k : ℕ) : List β := L.filter fun x => decide (x ∉ L'.take k)

/-- The row after `k` steps. -/
def sortedRow (k : ℕ) : List β := L'.take k ++ restRow L L' k

/-- The place of an entry after `k` steps. -/
def slot (k : ℕ) (x : β) : ℕ := (sortedRow L L' k).idxOf x

/-- The entries that the entry wanted in step `k` passes. -/
def IsPassed (k : ℕ) (y : β) : Prop :=
  ∃ h : k < L'.length, k ≤ slot L L' k y ∧ slot L L' k y < slot L L' k L'[k]

variable {L L'}

@[simp]
theorem restRow_zero : restRow L L' 0 = L := by simp [restRow]

@[simp]
theorem sortedRow_zero : sortedRow L L' 0 = L := by simp [sortedRow]

theorem sortedRow_perm (hp : L.Perm L') (hn : L'.Nodup) (k : ℕ) :
    (sortedRow L L' k).Perm L' := by
  have hd : ((L'.drop k).filter fun x => decide (x ∉ L'.take k)) = L'.drop k := by
    refine List.filter_eq_self.2 fun x hx => decide_eq_true fun hx' => ?_
    have h : (L'.take k ++ L'.drop k).Nodup := by rwa [List.take_append_drop]
    exact List.disjoint_of_nodup_append h hx' hx
  have ht : ((L'.take k).filter fun x => decide (x ∉ L'.take k)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [hx]
  have := (hp.trans (.of_eq (List.take_append_drop k L').symm)).filter
    fun x => decide (x ∉ L'.take k)
  rw [List.filter_append, ht, hd, List.nil_append] at this
  exact (this.append_left _).trans (.of_eq (List.take_append_drop k L'))

theorem sortedRow_nodup (hp : L.Perm L') (hn : L'.Nodup) (k : ℕ) : (sortedRow L L' k).Nodup :=
  (sortedRow_perm hp hn k).nodup_iff.2 hn

theorem sortedRow_of_length_le (hp : L.Perm L') {k : ℕ} (hk : L'.length ≤ k) :
    sortedRow L L' k = L' := by
  rw [sortedRow, List.take_of_length_le hk, restRow,
    List.filter_eq_nil_iff.2 fun x hx => ?_, List.append_nil]
  simp [List.take_of_length_le hk, hp.mem_iff.1 hx]

theorem mem_sortedRow (hp : L.Perm L') (hn : L'.Nodup) {x : β} (hx : x ∈ L) (k : ℕ) :
    x ∈ sortedRow L L' k := (sortedRow_perm hp hn k).mem_iff.2 (hp.mem_iff.1 hx)

theorem slot_lt (hp : L.Perm L') (hn : L'.Nodup) {x : β} (hx : x ∈ L) (k : ℕ) :
    slot L L' k x < L.length := by
  rw [hp.length_eq, ← (sortedRow_perm hp hn k).length_eq]
  exact List.idxOf_lt_length_iff.2 (mem_sortedRow hp hn hx k)

theorem slot_inj (hp : L.Perm L') (hn : L'.Nodup) {x y : β} (hx : x ∈ L) (k : ℕ)
    (h : slot L L' k x = slot L L' k y) : x = y :=
  (List.idxOf_inj (mem_sortedRow hp hn hx k)).1 h

/-- A step splits the row at the entry wanted next. -/
theorem sortedRow_step (hp : L.Perm L') (hn : L'.Nodup) {k : ℕ} (hk : k < L'.length) :
    ∃ A B, restRow L L' k = A ++ L'[k] :: B ∧ restRow L L' (k + 1) = A ++ B ∧
      L'[k] ∉ A := by
  have hx : L'[k] ∈ restRow L L' k := by
    refine List.mem_filter.2 ⟨hp.mem_iff.2 (List.getElem_mem hk), decide_eq_true fun h => ?_⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    rw [List.getElem_take, hn.getElem_inj_iff] at e
    rw [List.length_take] at hi
    omega
  obtain ⟨A, B, e⟩ := List.append_of_mem hx
  have hd : (restRow L L' k).Nodup := (hp.nodup_iff.2 hn).filter _
  rw [e, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hd
  refine ⟨A, B, e, ?_, hd.1.1⟩
  have : restRow L L' (k + 1) = (restRow L L' k).filter (fun x => decide (x ≠ L'[k])) := by
    rw [restRow, restRow, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, ← Bool.decide_and, decide_eq_decide]
    tauto
  rw [this, e, List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_self.2 fun x hx => ?_, List.filter_eq_self.2 fun x hx => ?_]
  · exact decide_eq_true fun h => hd.1.2 (h ▸ hx)
  · exact decide_eq_true fun h => hd.1.1 (h ▸ hx)

/-- One step puts the entry wanted next in its place and moves those it passes by one. -/
theorem slot_succ (hp : L.Perm L') (hn : L'.Nodup) {k : ℕ} (hk : k < L'.length) {y : β}
    (hy : y ∈ L) :
    (y = L'[k] → k ≤ slot L L' k y ∧ slot L L' (k + 1) y = k ∧ ¬IsPassed L L' k y) ∧
      (IsPassed L L' k y → slot L L' (k + 1) y = slot L L' k y + 1) ∧
      (y ≠ L'[k] → ¬IsPassed L L' k y → slot L L' (k + 1) y = slot L L' k y ∧
        (slot L L' k y < k ∨ slot L L' k L'[k] < slot L L' k y)) := by
  obtain ⟨A, B, e, e', hA⟩ := sortedRow_step hp hn hk
  have hP : (L'.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hd := sortedRow_nodup hp hn k
  have r : sortedRow L L' k = L'.take k ++ (A ++ L'[k] :: B) := by rw [sortedRow, e]
  have r' : sortedRow L L' (k + 1) = L'.take k ++ (L'[k] :: (A ++ B)) := by
    rw [sortedRow, e', List.take_succ_eq_append_getElem hk, List.append_assoc,
      List.singleton_append]
  have hxP : L'[k] ∉ L'.take k := fun h => by
    rw [r] at hd
    exact List.disjoint_of_nodup_append hd h (by simp)
  have sx : slot L L' k L'[k] = k + A.length := by
    rw [slot, r, List.idxOf_append_of_notMem hxP, List.idxOf_append_of_notMem hA,
      List.idxOf_cons_self, hP, Nat.add_zero]
  have sx' : slot L L' (k + 1) L'[k] = k := by
    rw [slot, r', List.idxOf_append_of_notMem hxP, List.idxOf_cons_self, hP, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨by omega, sx', fun ⟨_, _, h⟩ => Nat.lt_irrefl _ h⟩
  · rintro ⟨_, h1, h2⟩
    have hne : y ≠ L'[k] := fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2
    have hyP : y ∉ L'.take k := fun h => by
      have := List.idxOf_lt_length_iff.2 h
      rw [slot, r, List.idxOf_append_of_mem h] at h1
      omega
    have hyA : y ∈ A := by
      by_contra hA'
      rw [slot, r, List.idxOf_append_of_notMem hyP, List.idxOf_append_of_notMem hA', sx] at h2
      omega
    rw [slot, slot, r, r', List.idxOf_append_of_notMem hyP, List.idxOf_append_of_notMem hyP,
      List.idxOf_cons_ne _ hne.symm, List.idxOf_append_of_mem hyA, List.idxOf_append_of_mem hyA]
    omega
  · intro hne hno
    by_cases hyP : y ∈ L'.take k
    · have := List.idxOf_lt_length_iff.2 hyP
      rw [slot, slot, r, r', List.idxOf_append_of_mem hyP, List.idxOf_append_of_mem hyP]
      exact ⟨rfl, .inl (by omega)⟩
    by_cases hyA : y ∈ A
    · refine absurd ⟨hk, ?_⟩ hno
      have := List.idxOf_lt_length_iff.2 hyA
      rw [sx, slot, r, List.idxOf_append_of_notMem hyP, List.idxOf_append_of_mem hyA]
      omega
    rw [slot, slot, r, r', List.idxOf_append_of_notMem hyP, List.idxOf_append_of_notMem hyP,
      List.idxOf_cons_ne _ hne.symm, List.idxOf_append_of_notMem hyA,
      List.idxOf_append_of_notMem hyA, List.idxOf_cons_ne _ hne.symm]
    constructor <;> omega

theorem slot_zero (x : β) : slot L L' 0 x = L.idxOf x := by simp [slot]

theorem slot_of_length_le (hp : L.Perm L') {k : ℕ} (hk : L'.length ≤ k) (x : β) :
    slot L L' k x = L'.idxOf x := by rw [slot, sortedRow_of_length_le hp hk]

end Canon.ChainMail
