import Mathlib.Data.Finset.Sort

/-!
# Lists without repetition as linear orders

A list without repetition orders its letters: `a` comes before `b` when `[a, b]` is a sublist.

## Main results

* `List.pair_sublist_trans`, `List.pair_sublist_total`: this order is transitive and total.
* `List.eq_of_pair_sublist`: it determines the list among those with the same letters.
* `List.exists_pair_sublist_iff`: every strict linear order of finitely many letters is the order
  of a list.
* `List.pair_sublist_flatMap`: substitution of lists gives the lexicographic order.
-/

namespace List

variable {α β : Type*} {l l' : List α} {a b c x : α}

/-- The second of two letters comes after the first in `x :: l` when it does so in `l`, or when
the first is `x` and the second is in `l`. -/
lemma pair_sublist_cons : [a, b].Sublist (x :: l) ↔ [a, b].Sublist l ∨ a = x ∧ b ∈ l := by
  rw [sublist_cons_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨rfl, rfl⟩ := cons.inj hr
    exact ⟨rfl, singleton_sublist.1 h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨[b], rfl, singleton_sublist.2 h⟩

/-- The first letter of a sublist of length two is in the list. -/
lemma left_mem_of_pair_sublist (h : [a, b].Sublist l) : a ∈ l :=
  h.subset mem_cons_self

/-- The second letter of a sublist of length two is in the list. -/
lemma right_mem_of_pair_sublist (h : [a, b].Sublist l) : b ∈ l :=
  h.subset (mem_cons_of_mem _ mem_cons_self)

/-- In a list without repetition the order of the letters is transitive. -/
lemma pair_sublist_trans (hl : l.Nodup) (h : [a, b].Sublist l) (h' : [b, c].Sublist l) :
    [a, c].Sublist l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := nodup_cons.1 hl
    rw [pair_sublist_cons] at h h' ⊢
    have hb : b ∈ l := h.elim right_mem_of_pair_sublist (·.2)
    have h' : [b, c].Sublist l := h'.resolve_right fun e => hx (e.1 ▸ hb)
    exact h.imp (fun h => ih hl h h') fun h => ⟨h.1, right_mem_of_pair_sublist h'⟩

/-- Of two different letters of a list one comes before the other. -/
lemma pair_sublist_total (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    [a, b].Sublist l ∨ [b, a].Sublist l := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [pair_sublist_cons]
    rcases mem_cons.1 ha with rfl | ha' <;> rcases mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (Or.inr ⟨rfl, hb'⟩)
    · exact Or.inr (Or.inr ⟨rfl, ha'⟩)
    · exact (ih ha' hb').imp Or.inl Or.inl

/-- Two letters come in this order in a concatenation when they do so in one of its parts, or when
the first is in the first part and the second in the second. -/
lemma pair_sublist_append :
    [a, b].Sublist (l ++ l') ↔ [a, b].Sublist l ∨ [a, b].Sublist l' ∨ a ∈ l ∧ b ∈ l' := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [cons_append, pair_sublist_cons, ih, pair_sublist_cons, mem_append, mem_cons]
    have : [a, b].Sublist l' → b ∈ l' := right_mem_of_pair_sublist
    tauto

/-- Substitution of lists for the letters of a list orders the letters lexicographically. -/
lemma pair_sublist_flatMap {s : List β} {f : β → List α} :
    [a, b].Sublist (s.flatMap f) ↔
      (∃ j ∈ s, [a, b].Sublist (f j)) ∨ ∃ j j', [j, j'].Sublist s ∧ a ∈ f j ∧ b ∈ f j' := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [flatMap_cons, pair_sublist_append, ih]
    simp only [pair_sublist_cons, mem_flatMap, mem_cons]
    constructor
    · rintro (h | (⟨j, hj, h⟩ | ⟨j, j', h, ha, hb⟩) | ⟨ha, j, hj, hb⟩)
      · exact Or.inl ⟨x, Or.inl rfl, h⟩
      · exact Or.inl ⟨j, Or.inr hj, h⟩
      · exact Or.inr ⟨j, j', Or.inl h, ha, hb⟩
      · exact Or.inr ⟨x, j, Or.inr ⟨rfl, hj⟩, ha, hb⟩
    · rintro (⟨j, rfl | hj, h⟩ | ⟨j, j', h | ⟨rfl, hj⟩, ha, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl ⟨j, hj, h⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨j, j', h, ha, hb⟩))
      · exact Or.inr (Or.inr ⟨ha, j', hj, hb⟩)

/-- Lists without repetition that have the same letters in the same order are equal. -/
lemma eq_of_pair_sublist (hl : l.Nodup) (hl' : l'.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ l')
    (h : ∀ a b, [a, b].Sublist l → [a, b].Sublist l') : l = l' :=
  Perm.eq_of_pairwise (le := fun a b => [a, b].Sublist l')
    (fun a _ _ _ h h' => absurd (pair_sublist_trans hl' h h') (nodup_iff_sublist.1 hl' a))
    (pairwise_iff_forall_sublist.2 fun h' => h _ _ h')
    (pairwise_iff_forall_sublist.2 fun h' => h') ((perm_ext_iff_of_nodup hl hl').2 hm)

/-- Every strict linear order of the elements of a finite type that have a property is the order
of a list of these elements. -/
lemma exists_pair_sublist_iff [Finite α] {P : α → Prop} {r : α → α → Prop}
    (hr : ∀ a b, r a b → P a ∧ P b) (hirr : ∀ a, ¬ r a a) (htr : ∀ a b c, r a b → r b c → r a c)
    (htot : ∀ a b, P a → P b → a ≠ b → r a b ∨ r b a) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ P a) ∧ ∀ a b, [a, b].Sublist l ↔ r a b := by
  classical
  have := Fintype.ofFinite {a // P a}
  let q : {a // P a} → {a // P a} → Prop := fun a b => r a.1 b.1
  have : IsStrictTotalOrder _ q :=
    { irrefl := fun a => hirr a.1
      trans := fun a b c => htr a.1 b.1 c.1
      trichotomous := fun a b h h' => Subtype.ext (by
        by_contra hne
        exact (htot a.1 b.1 a.2 b.2 hne).elim h h') }
  let _ : LinearOrder {a // P a} := linearOrderOfSTO q
  have hp : ((Finset.univ.sort (α := {a // P a})).map Subtype.val).Pairwise r :=
    pairwise_map.2 (Finset.sortedLT_sort _).pairwise
  have hm : ∀ a, a ∈ (Finset.univ.sort (α := {a // P a})).map Subtype.val ↔ P a := by simp
  refine ⟨_, (Finset.sort_nodup _ _).map Subtype.val_injective, hm, fun a b =>
    ⟨fun h => pairwise_iff_forall_sublist.1 hp h, fun h => ?_⟩⟩
  refine (pair_sublist_total ((hm a).2 (hr a b h).1) ((hm b).2 (hr a b h).2) ?_).resolve_right
    fun h' => hirr a (htr a b a h (pairwise_iff_forall_sublist.1 hp h'))
  rintro rfl
  exact hirr a h

end List
