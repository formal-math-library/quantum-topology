import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel

/-!
# Words of subdiagrams

Deleting the chords outside a finite set from a word of chord ends, and how travelling ends and
isolated chords behave under it.
-/

noncomputable section

namespace Canon.FiniteType

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {M N : Type*} [AddCommGroup M]
  [AddCommGroup N]

/-- The word with the ends of the chords outside `J` deleted. -/
def subList (J : Finset α) (l : List α) : List {a // a ∈ J} :=
  l.filterMap fun a => if h : a ∈ J then some ⟨a, h⟩ else none

@[simp] theorem subList_nil (J : Finset α) : subList J [] = [] := rfl

theorem subList_cons_of_mem {J : Finset α} {a : α} (h : a ∈ J) (l : List α) :
    subList J (a :: l) = ⟨a, h⟩ :: subList J l := by
  simp [subList, h]

theorem subList_cons_of_notMem {J : Finset α} {a : α} (h : a ∉ J) (l : List α) :
    subList J (a :: l) = subList J l := by
  simp [subList, h]

theorem subList_append (J : Finset α) (u v : List α) :
    subList J (u ++ v) = subList J u ++ subList J v :=
  List.filterMap_append

theorem map_subtype_subList (J : Finset α) (l : List α) :
    (subList J l).map Subtype.val = l.filter (· ∈ J) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x ∈ J <;> simp [subList_cons_of_mem, subList_cons_of_notMem, hx, ih]

theorem count_subList (J : Finset α) (l : List α) (a : {a // a ∈ J}) :
    @List.count _ instBEqOfDecidableEq a (subList J l) = l.count (a : α) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x ∈ J
    · simp only [subList_cons_of_mem hx, List.count_cons, ih, beq_iff_eq, Subtype.ext_iff]
    · have : x ≠ (a : α) := fun h => hx (h ▸ a.2)
      simp [subList_cons_of_notMem hx, ih, this]

theorem isRotated_subList (J : Finset α) {l l' : List α} (h : l ~r l') :
    subList J l ~r subList J l' := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing l with
  | zero => simpa using List.IsRotated.refl _
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.rotate_cons_succ]
      refine List.IsRotated.trans ?_ ih
      rw [show x :: l = [x] ++ l from rfl, subList_append, subList_append]
      exact List.isRotated_append

/-- A travelling end seen in a subdiagram: it moves only if both chords are kept. -/
theorem travel_subList (J : Finset α) (a m : α) (l : List α)
    (g : List {a // a ∈ J} → M) :
    travel a m l (fun r => g (subList J r)) =
      if h : a ∈ J ∧ m ∈ J then travel ⟨a, h.1⟩ ⟨m, h.2⟩ (subList J l) g else 0 := by
  induction l generalizing g with
  | nil => split_ifs <;> simp [travel]
  | cons x l ih =>
    by_cases hxa : x = a
    · subst hxa
      by_cases hx : x ∈ J
      · simp only [travel, subList_cons_of_mem hx, ih fun r => g (⟨x, hx⟩ :: r), if_true]
        by_cases hm : m ∈ J
        · simp [subList_cons_of_mem hm, subList_cons_of_mem hx, hx, hm]
        · simp [subList_cons_of_notMem hm, subList_cons_of_mem hx, hm]
      · have e : subList J (x :: m :: l) = subList J (m :: x :: l) := by
          by_cases hm : m ∈ J <;> simp [subList_cons_of_mem, subList_cons_of_notMem, hm, hx]
        simp only [travel, if_true, e, sub_self, zero_add]
        simp only [subList_cons_of_notMem hx, ih]
    · by_cases hx : x ∈ J
      · simp only [travel, if_neg hxa, zero_add, subList_cons_of_mem hx,
          ih fun r => g (⟨x, hx⟩ :: r)]
        split_ifs <;> simp_all [Subtype.ext_iff]
      · simp only [travel, if_neg hxa, zero_add, subList_cons_of_notMem hx, ih]

end Canon.FiniteType
