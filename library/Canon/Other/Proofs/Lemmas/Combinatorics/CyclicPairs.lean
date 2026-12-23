import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeWhile

/-!
# Neighbours in a cyclic list

The neighbouring pairs of a list `l` read cyclically are `l.zip (l.rotate 1)`. They do not depend
on where the reading starts, split over a concatenation, and determine each other's members when
the list has no repetitions.
-/

namespace Canon

variable {α β : Type*}

/-- The cyclic pairs of a list read from another place. -/
theorem perm_zip_rotate_one {l l' : List α} (h : l ~r l') :
    (l.zip (l.rotate 1)).Perm (l'.zip (l'.rotate 1)) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, List.zip,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  exact (List.rotate_perm _ _).symm

private theorem zip_append_singleton (x z : α) : ∀ l : List α,
    (x :: l).zip (l ++ [z]) =
      (x :: l).zip l ++ [((x :: l).getLast (List.cons_ne_nil x l), z)]
  | [] => rfl
  | y :: l => by
    rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons, zip_append_singleton y z l,
      List.getLast_cons (List.cons_ne_nil y l), List.cons_append]

private theorem zip_cons_append (a : α) : ∀ (p : List α) (b : α) (r : List α),
    (a :: (p ++ b :: r)).zip (p ++ b :: r) =
      (a :: p).zip p ++ ((a :: p).getLast (List.cons_ne_nil a p), b) :: (b :: r).zip r
  | [], b, r => rfl
  | c :: p, b, r => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append c p b r,
      List.getLast_cons (List.cons_ne_nil c p), List.zip_cons_cons, List.cons_append]

/-- The cyclic pairs of a concatenation: those inside the parts and the two joins. -/
theorem zip_rotate_one_append {p q : List α} (hp : p ≠ []) (hq : q ≠ []) :
    (p ++ q).zip ((p ++ q).rotate 1) =
      p.zip p.tail ++ (p.getLast hp, q.head hq) :: q.zip q.tail ++
        [(q.getLast hq, p.head hp)] := by
  obtain ⟨a, p, rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨b, q, rfl⟩ := List.exists_cons_of_ne_nil hq
  change (a :: (p ++ b :: q)).zip ((a :: (p ++ b :: q)).rotate 1) = _
  rw [List.rotate_cons_succ, List.rotate_zero, zip_append_singleton, zip_cons_append]
  simp

theorem mem_zip_rotate_one_append {p q : List α} (hp : p ≠ []) (hq : q ≠ []) {x : α × α} :
    x ∈ (p ++ q).zip ((p ++ q).rotate 1) ↔
      x ∈ p.zip p.tail ∨ x ∈ q.zip q.tail ∨ x = (p.getLast hp, q.head hq) ∨
        x = (q.getLast hq, p.head hp) := by
  rw [zip_rotate_one_append hp hq]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem mem_of_mem_zip_rotate_one {l : List α} {a b : α} (h : (a, b) ∈ l.zip (l.rotate 1)) :
    a ∈ l ∧ b ∈ l :=
  ⟨(List.of_mem_zip h).1, List.mem_rotate.1 (List.of_mem_zip h).2⟩

theorem exists_mem_zip_rotate_one {l : List α} {a : α} (h : a ∈ l) :
    ∃ b, (a, b) ∈ l.zip (l.rotate 1) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨(l.rotate 1)[k]'(by simpa), List.mem_iff_getElem.2 ⟨k, by simpa, by simp⟩⟩

theorem exists_mem_zip_rotate_one' {l : List α} {b : α} (h : b ∈ l) :
    ∃ a, (a, b) ∈ l.zip (l.rotate 1) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_rotate.2 h : b ∈ l.rotate 1)
  exact ⟨l[k]'(by simpa using hk), List.mem_iff_getElem.2 ⟨k, by simpa using hk, by simp⟩⟩

theorem zip_rotate_one_right_unique {l : List α} (hl : l.Nodup) {a b c : α}
    (hb : (a, b) ∈ l.zip (l.rotate 1)) (hc : (a, c) ∈ l.zip (l.rotate 1)) : b = c := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨m, hm, e'⟩ := List.mem_iff_getElem.1 hc
  rw [List.getElem_zip, Prod.mk.injEq] at e e'
  obtain rfl : k = m := hl.getElem_inj_iff.1 (e.1.trans e'.1.symm)
  exact e.2.symm.trans e'.2

theorem zip_rotate_one_left_unique {l : List α} (hl : l.Nodup) {a b c : α}
    (hb : (b, a) ∈ l.zip (l.rotate 1)) (hc : (c, a) ∈ l.zip (l.rotate 1)) : b = c := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨m, hm, e'⟩ := List.mem_iff_getElem.1 hc
  rw [List.getElem_zip, Prod.mk.injEq] at e e'
  obtain rfl : k = m :=
    (List.nodup_rotate.2 hl).getElem_inj_iff.1 (e.2.trans e'.2.symm)
  exact e.1.symm.trans e'.1

/-- The cyclic pairs of a reversed list are those of the list, turned round. -/
theorem mem_zip_rotate_one_of_reverse {l : List α} {a b : α}
    (h : (a, b) ∈ l.reverse.zip (l.reverse.rotate 1)) : (b, a) ∈ l.zip (l.rotate 1) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_zip, List.length_reverse, List.length_rotate, Nat.min_self] at hk
  simp only [List.getElem_zip, List.getElem_reverse, List.getElem_rotate, List.length_reverse,
    Prod.mk.injEq] at e
  have hm : (k + 1) % l.length = if k + 1 = l.length then 0 else k + 1 := by
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hn : (l.length - 1 - (k + 1) % l.length + 1) % l.length = l.length - 1 - k := by
    rw [hm]
    split_ifs with h'
    · rw [Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  refine List.mem_iff_getElem.2 ⟨l.length - 1 - (k + 1) % l.length, by simp; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq, hn]
  exact ⟨e.2, e.1⟩

/-- A value taken, but not everywhere, is taken on a run with other values at both its ends. -/
theorem exists_isRotated_run [DecidableEq β] (σ : α → β) {l : List α} {a c : α} (ha : a ∈ l)
    (hc : c ∈ l) (hne : σ c ≠ σ a) :
    ∃ p q, l ~r p ++ q ∧ p ≠ [] ∧ ∃ hq : q ≠ [], (∀ x ∈ p, σ x = σ a) ∧
      σ (q.head hq) ≠ σ a ∧ σ (q.getLast hq) ≠ σ a := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
  set P : α → Bool := fun x => decide (σ x = σ a) with hP
  set m := l₂ ++ l₁ with hm
  set x := m.takeWhile fun y => !P y with hx
  set r := m.dropWhile fun y => !P y with hr
  have ham : a ∈ m := by
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with h | rfl | h
    · simp [hm, h]
    · exact absurd rfl hne
    · simp [hm, h]
  have hr0 : r ≠ [] := fun e => by
    have := List.mem_takeWhile_imp (p := fun y => !P y) (x := a) (l := m) (by
      have e' := List.takeWhile_append_dropWhile (p := fun y => !P y) (l := m)
      rw [← hr, e, List.append_nil] at e'
      rwa [e'])
    simp [hP] at this
  have hr1 : σ (r.head hr0) = σ a := by
    have := List.head_dropWhile_not (fun y => !P y) hr0
    simpa [hP, hr] using this
  refine ⟨r.takeWhile P, r.dropWhile P ++ c :: x, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · have h1 : (l₁ ++ c :: l₂) ~r (c :: m) := by
      simpa [hm] using List.isRotated_append (l := l₁) (l' := c :: l₂)
    have h2 : (c :: m) ~r (r ++ c :: x) := by
      have := List.isRotated_append (l := c :: x) (l' := r)
      rwa [List.cons_append, hx, hr, List.takeWhile_append_dropWhile, ← hx, ← hr] at this
    refine h1.trans (h2.trans ?_)
    rw [← List.append_assoc, List.takeWhile_append_dropWhile]
  · obtain ⟨y, r', e⟩ := List.exists_cons_of_ne_nil hr0
    simp [e, hP, show σ y = σ a by simpa [e] using hr1]
  · exact fun y hy => by simpa [hP] using List.mem_takeWhile_imp hy
  · rcases Decidable.em (r.dropWhile P = []) with e | e
    · simpa [e] using hne
    · rw [List.head_append_of_ne_nil e]
      simpa [hP] using List.head_dropWhile_not P e
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c x)]
    rcases Decidable.em (x = []) with e | e
    · simpa [e] using hne
    · rw [List.getLast_cons e]
      simpa [hP] using List.mem_takeWhile_imp (List.getLast_mem e)

end Canon
