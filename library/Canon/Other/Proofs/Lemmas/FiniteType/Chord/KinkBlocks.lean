import Canon.Other.Proofs.Lemmas.FiniteType.Chord.BlockMove
import Mathlib.Data.List.Perm.Basic

/-!
# Words with chords shrunk to kinks

A kink is a chord between neighbouring ends. Chords with both ends on one component may be
replaced by kinks at the end of that component; modulo the four-term relations the class of the
result depends neither on the order of the kinks nor on where a circle was cut.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
  {M : Type*} [AddCommGroup M] {R : Type*} [CommRing R] {n : ℕ}

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

/-- The kinks of the chords in a list. -/
def kinks (k : List α) : List α := k.flatMap fun a => [a, a]

omit [DecidableEq α] [Fintype α] in
/-- The kinks of a nonempty list. -/
@[simp] theorem kinks_cons (a : α) (k : List α) : kinks (a :: k) = a :: a :: kinks k := rfl

omit [Fintype α] in
/-- A kink holds both ends of its chord. -/
@[simp] theorem count_kinks (k : List α) (a : α) : (kinks k).count a = 2 * k.count a := by
  induction k with
  | nil => rfl
  | cons x k ih =>
    by_cases hx : x = a <;> simp_all [kinks, List.flatMap_cons] ; omega


omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- Kinks, renamed. -/
theorem map_kinks (f : α → β) (k : List α) : (kinks k).map f = kinks (k.map f) := by
  induction k with
  | nil => rfl
  | cons x k ih => simp [ih]

omit [DecidableEq α] [Fintype α] in
/-- The chords of the kinks are the given ones. -/
theorem mem_kinks {k : List α} {a : α} : a ∈ kinks k ↔ a ∈ k := by
  simp [kinks]

omit [DecidableEq α] [Fintype α] in
/-- Permuted kinks hold the same ends. -/
theorem perm_kinks {k k' : List α} (h : k.Perm k') : (kinks k).Perm (kinks k') :=
  h.flatMap_right _

omit [Fintype α] in
/-- Counting in a word changed on one component. -/
theorem sum_count_update (W : X.Component → List α) (c : X.Component) (u : List α) (b : α) :
    ∑ d, (Function.update W c u d).count b =
      u.count b + ∑ d ∈ Finset.univ.erase c, (W d).count b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun d hd => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])

omit [Fintype α] in
/-- Reordering one component keeps the counts. -/
theorem count_update_perm {W : X.Component → List α} {c : X.Component} {u u' : List α}
    (h : u.Perm u') (hW : ∀ b, ∑ d, (Function.update W c u d).count b = 2) (b : α) :
    ∑ d, (Function.update W c u' d).count b = 2 := by
  rw [← hW b, sum_count_update, sum_count_update, h.count_eq]

/-- The order of neighbouring kinks does not matter. -/
theorem classOf_kinks_perm (hcard : Fintype.card α = n) (W : X.Component → List α)
    (c : X.Component) {k k' : List α} (hk : k.Perm k') (P Q : List α)
    (hW : ∀ b, ∑ d, (Function.update W c (P ++ kinks k ++ Q) d).count b = 2) :
    classOf R n (Function.update W c (P ++ kinks k ++ Q)) =
      classOf R n (Function.update W c (P ++ kinks k' ++ Q)) := by
  induction hk generalizing P with
  | nil => rfl
  | @cons a k k' _ ih =>
    simpa using ih (P ++ [a, a]) (by simpa using hW)
  | swap a b k =>
    simp only [kinks_cons] at hW ⊢
    have hle : ∀ x, (P ++ b :: b :: a :: a :: kinks k ++ Q).count x ≤ 2 := fun x => by
      have := hW x
      rw [sum_count_update] at this
      omega
    have hab : a ≠ b := by
      rintro rfl
      have := hle a
      simp [List.count_append] at this
      omega
    have hQ : ∀ x ∈ [a, a] ++ (kinks k ++ Q), x ∉ [b, b] := fun x hx hx' => by
      obtain rfl : x = b := by simpa using hx'
      have h1 := hle x
      simp [List.count_append, hab] at h1
      simp [Ne.symm hab, mem_kinks] at hx
      rcases hx with h | h <;> (have := List.count_pos_iff.2 h; omega)
    have hB : ∀ x ∈ [b, b], [b, b].count x = 2 := fun x hx => by
      obtain rfl : x = b := by simpa using hx
      simp
    have h1 := classOf_block_to_end (R := R) W c P [b, b] ([a, a] ++ (kinks k ++ Q)) hcard hB hQ
      (by simpa using hW)
    have h2 := classOf_block_to_end (R := R) W c (P ++ [a, a]) [b, b] (kinks k ++ Q) hcard hB
      (fun x hx => hQ x (List.mem_append_right _ hx))
      (count_update_perm (by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact List.Perm.append_left P (List.perm_append_comm (l₁ := [b, b]) (l₂ := [a, a])
          |>.append_right (kinks k ++ Q))) hW)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
    exact h1.trans h2.symm
  | @trans k k' k'' h h' ih ih' =>
    exact (ih P hW).trans (ih' P (count_update_perm
      (((perm_kinks h).append_left P).append_right Q) hW))

/-- A circle may be cut at another place before closed kinks at its end. -/
theorem classOf_rotate_before_kinks (hcard : Fintype.card α = n) (W : X.Component → List α)
    (c : Fin X.numCircles) (k u v : List α)
    (hW : ∀ b, ∑ d, (Function.update W (.inl c) (u ++ v ++ kinks k) d).count b = 2) :
    classOf R n (Function.update W (.inl c) (u ++ v ++ kinks k)) =
      classOf R n (Function.update W (.inl c) (v ++ u ++ kinks k)) := by
  have hle : ∀ x, (u ++ v ++ kinks k).count x ≤ 2 := fun x => by
    have := hW x
    rw [sum_count_update] at this
    omega
  have hk : ∀ b ∈ kinks k, (kinks k).count b = 2 := fun b hb => by
    have := List.count_pos_iff.2 (mem_kinks.1 hb)
    have := hle b
    simp [List.count_append] at this ⊢
    omega
  refine (classOf_congr_order (w' := Function.update W (.inl c) (v ++ kinks k ++ u))
    fun d => ?_).trans (classOf_block_to_end W (.inl c) v (kinks k) u hcard hk
      (fun b hb hbk => ?_) (count_update_perm ?_ hW))
  · by_cases hd : d = .inl c
    · subst hd
      rw [Function.update_self, Function.update_self, List.append_assoc]
      exact List.isRotated_append
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
  · have h1 := hk b hbk
    have h2 := List.count_pos_iff.2 hb
    have h3 := hle b
    rw [List.count_append, List.count_append] at h3
    omega
  · rw [List.append_assoc]
    exact List.perm_append_comm

/-- Words in the same order followed by kinks in any order give one class. -/
theorem classOf_kinks_congr (hcard : Fintype.card α = n) {u u' k k' : X.Component → List α}
    (hu : ∀ d, X.SameOrder d (u d) (u' d)) (hk : ∀ d, (k d).Perm (k' d))
    (hW : ∀ b, ∑ d, (u d ++ kinks (k d)).count b = 2) :
    classOf R n (fun d => u d ++ kinks (k d)) =
      classOf R n (fun d => u' d ++ kinks (k' d)) := by
  suffices h : ∀ s : Finset X.Component, classOf R n (fun d => u d ++ kinks (k d)) =
      classOf R n (fun d => if d ∈ s then u' d ++ kinks (k' d) else u d ++ kinks (k d)) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    set W : X.Component → List α :=
      fun d => if d ∈ s then u' d ++ kinks (k' d) else u d ++ kinks (k d)
    have hW' : ∀ b, ∑ d, (W d).count b = 2 := fun b => by
      rw [← hW b]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d ∈ s
      · simp only [W, if_pos hd]
        exact (((hu d).perm.append (perm_kinks (hk d))).count_eq b).symm
      · simp only [W, if_neg hd]
    have hWc : W = Function.update W c (u c ++ kinks (k c)) := by
      rw [eq_comm, Function.update_eq_self_iff]
      simp [W, hc]
    have hnew : (fun d => if d ∈ insert c s then u' d ++ kinks (k' d) else u d ++ kinks (k d)) =
        Function.update W c (u' c ++ kinks (k' c)) := by
      funext d
      by_cases hd : d = c
      · subst hd; simp
      · simp [W, hd]
    rw [ih, hnew, hWc, Function.update_idem]
    have hv : ∀ b, ∑ d, (Function.update W c (u c ++ kinks (k c)) d).count b = 2 := by
      rw [← hWc]; exact hW'
    refine (?_ : classOf R n (Function.update W c (u c ++ kinks (k c))) = classOf R n
        (Function.update W c (u' c ++ kinks (k c)))).trans ?_
    · rcases c with c | c
      · obtain ⟨i, hi⟩ : u (.inl c) ~r u' (.inl c) := hu (.inl c)
        set p := i % (u (.inl c)).length
        have e : u (.inl c) = (u (.inl c)).take p ++ (u (.inl c)).drop p :=
          (List.take_append_drop p _).symm
        have e' : u' (.inl c) = (u (.inl c)).drop p ++ (u (.inl c)).take p := by
          rw [← hi, List.rotate_eq_drop_append_take_mod]
        rw [e']
        have hrot := classOf_rotate_before_kinks (R := R) hcard W c (k (.inl c))
          ((u (.inl c)).take p) ((u (.inl c)).drop p) (by rw [← e]; exact hv)
        rw [← e] at hrot
        exact hrot
      · rw [(hu (.inr c) : u (.inr c) = u' (.inr c))]
    · have := classOf_kinks_perm (R := R) hcard W c (hk c) (u' c) []
        (by simpa using count_update_perm ((hu c).perm.append_right _) hv)
      simpa using this

omit [Fintype α] in
/-- Travelling ignores chords left out. -/
theorem travel_filter {a m : α} (J : Finset α) (ha : a ∉ J) (hm : m ∉ J) (l : List α)
    (g : List α → M) :
    travel a m l (fun r => g (r.filter (· ∉ J))) = travel a m (l.filter (· ∉ J)) g := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x ∈ J
    · have hxa : x ≠ a := fun h => ha (h ▸ hx)
      simp only [travel, if_neg hxa, zero_add, List.filter_cons, hx, not_true_eq_false,
        decide_false, Bool.false_eq_true, if_false]
      exact ih g
    · simp only [travel, List.filter_cons, hx, hm, not_false_eq_true, decide_true, if_true]
      rw [ih fun r => g (x :: r)]

omit [Fintype α] in
/-- A travelling end only sees the values on the word with that end put in somewhere. -/
theorem travel_congr {a m : α} {l : List α} {g g' : List α → M}
    (h : ∀ i ≤ l.length, g (l.insertIdx i m) = g' (l.insertIdx i m)) :
    travel a m l g = travel a m l g' := by
  rw [travel_eq_sum, travel_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ i.2, h _ i.2.le]

omit [Fintype α] in
/-- Moves of a travelling end across values that do not see the move add up to zero. -/
theorem travel_eq_zero_of_swap {a m : α} {l : List α} {g : List α → M}
    (h : ∀ u v, l = u ++ a :: v → g (u ++ a :: m :: v) = g (u ++ m :: a :: v)) :
    travel a m l g = 0 := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [travel, ih fun u v e => h (x :: u) v (by simp [e]), add_zero]
    split_ifs with hx
    · subst hx
      exact sub_eq_zero.2 (h [] l rfl)
    · rfl

omit [Fintype α] in
/-- Travelling commutes with sums. -/
theorem travel_finset_sum {γ : Type*} (s : Finset γ) (a m : α) (l : List α)
    (g : γ → List α → M) :
    travel a m l (fun r => ∑ x ∈ s, g x r) = ∑ x ∈ s, travel a m l (g x) := by
  simp only [travel_eq_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

omit [DecidableEq α] [Fintype α] in
/-- Filtering respects rotation. -/
theorem isRotated_filter (p : α → Bool) {u v : List α} (h : u ~r v) :
    u.filter p ~r v.filter p := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (k % u.length) u]
  rw [List.filter_append, List.filter_append]
  exact List.isRotated_append

end ChordWord

end Canon.FiniteType
