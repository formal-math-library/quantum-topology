/-
Selecting the steps of a walk that cross one level of a cyclic height.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Steps across one level

A list of steps, each down by one (`true`) or up by one (`false`), is a walk in `ℤ/N` from a
given height.  The steps across the level between `m` and `m + 1` form a sublist, compatible with
concatenation and with traversing the walk backwards.
-/

namespace TuraevViro.LevelSelect

variable {α : Type*} (dir : α → Bool)

/-- The change of height of a step, negated: `1` for `true` and `-1` for `false`. -/
def stepValue (s : Bool) : ℤ :=
  if s then 1 else -1

/-- The total descent of a walk. -/
def descent (l : List α) : ℤ :=
  (l.map fun a => stepValue (dir a)).sum

@[simp] theorem descent_nil : descent dir ([] : List α) = 0 := rfl

@[simp] theorem descent_cons (a : α) (l : List α) :
    descent dir (a :: l) = stepValue (dir a) + descent dir l := by simp [descent]

/-- Descents add under concatenation. -/
theorem descent_append (l l' : List α) :
    descent dir (l ++ l') = descent dir l + descent dir l' := by simp [descent]

/-- A walk descends at most by its length. -/
theorem abs_descent_le (l : List α) : |descent dir l| ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [descent_cons, List.length_cons, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    have : |stepValue (dir a)| = 1 := by unfold stepValue; split_ifs <;> simp
    omega

variable {N : ℕ}

/-- A step from the height `h` crosses the level between `m` and `m + 1`. -/
def Crosses (m h : ZMod N) (s : Bool) : Prop :=
  h = m + if s then 1 else 0

instance (m h : ZMod N) (s : Bool) : Decidable (Crosses m h s) :=
  inferInstanceAs (Decidable (h = _))

/-- The steps of the walk from `h` across the level between `m` and `m + 1`. -/
def select (m : ZMod N) : ZMod N → List α → List α
  | _, [] => []
  | h, a :: l =>
    if Crosses m h (dir a) then a :: select m (h - (stepValue (dir a) : ℤ)) l
    else select m (h - (stepValue (dir a) : ℤ)) l

/-- The steps selected in a concatenation. -/
theorem select_append (m h : ZMod N) (l l' : List α) :
    select dir m h (l ++ l') = select dir m h l ++ select dir m (h - (descent dir l : ℤ)) l' := by
  induction l generalizing h with
  | nil => simp [select]
  | cons a l ih =>
    simp only [List.cons_append, select, ih, descent_cons, Int.cast_add]
    rw [sub_sub]
    split_ifs <;> rfl

/-- Selection commutes with maps that keep the directions. -/
theorem select_map {β : Type*} (dir' : β → Bool) (g : α → β) (hg : ∀ a, dir' (g a) = dir a)
    (m h : ZMod N) (l : List α) : select dir' m h (l.map g) = (select dir m h l).map g := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, select, hg, ih]; split_ifs <;> rfl

variable (flip : α → α)

/-- The descent of the walk traversed backwards. -/
theorem descent_reverse (hflip : ∀ a, dir (flip a) = !dir a) (l : List α) :
    descent dir (l.reverse.map flip) = -descent dir l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, descent_append, ih, descent_cons]
    cases h : dir a <;> simp [hflip, h, stepValue]

/-- The walk traversed backwards crosses the level at the same steps. -/
theorem select_reverse (hflip : ∀ a, dir (flip a) = !dir a) (m h : ZMod N) (l : List α) :
    select dir m h (l.reverse.map flip) =
      (select dir m (h + (descent dir l : ℤ)) l).reverse.map flip := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, select_append, ih]
    rw [descent_reverse dir flip hflip]
    simp only [descent_cons, List.map_cons, List.map_nil, select, hflip]
    have key : Crosses m (h - ((-descent dir l : ℤ) : ZMod N)) (!dir a) ↔
        Crosses m (h + ((stepValue (dir a) + descent dir l : ℤ) : ZMod N)) (dir a) := by
      cases dir a <;> simp [Crosses, stepValue] <;> constructor <;> intro h' <;>
        first
          | linear_combination h'
    have hh : h + ((stepValue (dir a) + descent dir l : ℤ) : ZMod N) - (stepValue (dir a) : ℤ) =
        h + (descent dir l : ℤ) := by push_cast; ring
    rw [hh]
    by_cases hc : Crosses m (h + ((stepValue (dir a) + descent dir l : ℤ) : ZMod N)) (dir a)
    · rw [if_pos (key.2 hc), if_pos hc]; simp
    · rw [if_neg fun h' => hc (key.1 h'), if_neg hc]; simp

/-- If some step crosses the level, the walk starts near it. -/
theorem exists_eq_add_of_select_ne_nil {m h : ZMod N} {l : List α}
    (hl : select dir m h l ≠ []) :
    ∃ i : ℤ, |i| ≤ l.length ∧ h = m + (i : ZMod N) := by
  induction l generalizing h with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases hc : Crosses m h (dir a)
    · refine ⟨if dir a then 1 else 0, ?_, ?_⟩
      · cases dir a <;> (simp; try omega)
      · rw [hc]; cases dir a <;> simp
    · rw [select, if_neg hc] at hl
      obtain ⟨i, hi, he⟩ := ih hl
      refine ⟨i + stepValue (dir a), ?_, ?_⟩
      · refine (abs_add_le _ _).trans ?_
        have : |stepValue (dir a)| = 1 := by unfold stepValue; split_ifs <;> simp
        simp only [List.length_cons, Nat.cast_succ]
        omega
      · push_cast
        linear_combination he

/-- The crossings of a level by a walk that stays within one period are odd in number exactly when
its ends are on opposite sides of the level. -/
theorem odd_length_select_iff (m : ZMod N) (m₀ : ℤ) (hm : (m₀ : ZMod N) = m) (l : List α) (h : ℤ)
    (hN : |h - m₀| + l.length + 1 < N) :
    Odd (select dir m (h : ZMod N) l).length ↔ ¬(m₀ < h ↔ m₀ < h - descent dir l) := by
  induction l generalizing h with
  | nil => simp [select]
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_succ] at hN
    have hv : |stepValue (dir a)| = 1 := by unfold stepValue; split_ifs <;> simp
    have ih := ih (h - stepValue (dir a)) (by
      have := abs_sub (h - m₀) (stepValue (dir a))
      rw [show h - m₀ - stepValue (dir a) = h - stepValue (dir a) - m₀ by ring] at this
      omega)
    rw [Int.cast_sub] at ih
    have habs := abs_cases (h - m₀)
    have hc : Crosses m (h : ZMod N) (dir a) ↔ h = m₀ + if dir a then 1 else 0 := by
      have h0 : m + (if dir a then 1 else 0 : ZMod N) =
          ((m₀ + if dir a then 1 else 0 : ℤ) : ZMod N) := by
        cases dir a <;> simp [hm]
      rw [Crosses, h0, ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine ⟨fun hd => ?_, fun he => by rw [he, sub_self]; exact dvd_zero _⟩
      have := Int.eq_zero_of_abs_lt_dvd hd (by
        rw [abs_sub_comm]
        cases dir a <;> simp at hv ⊢ <;> rw [abs_lt] <;>
          constructor <;> (have := abs_lt.1 (show |h - m₀| < N by omega); omega))
      omega
    have hd : descent dir (a :: l) = stepValue (dir a) + descent dir l := descent_cons dir a l
    rw [select, hd]
    have hcase : (dir a = true ∧ stepValue (dir a) = 1) ∨
        (dir a = false ∧ stepValue (dir a) = -1) := by
      cases dir a <;> simp [stepValue]
    rcases hcase with ⟨ha, hv'⟩ | ⟨ha, hv'⟩ <;> rw [hv'] at ih ⊢ <;>
      by_cases h1 : Crosses m (h : ZMod N) (dir a) <;>
      simp only [if_pos, if_neg, h1, not_false_iff, List.length_cons,
        Nat.odd_add_one, ih] <;>
      rw [hc] at h1 <;> simp only [ha, if_true, Bool.false_eq_true, if_false] at h1 <;>
      constructor <;> intro h' <;> omega

/-- Every step crosses a given level from exactly one starting height. -/
theorem sum_select [NeZero N] {R : Type*} [AddCommMonoid R] (val : α → R) (m c : ZMod N)
    (l : List α) :
    ∑ n : ZMod N, ((select dir m (n + c) l).map val).sum = (l.map val).sum := by
  induction l generalizing c with
  | nil => simp [select]
  | cons a l ih =>
    have : ∀ n : ZMod N, ((select dir m (n + c) (a :: l)).map val).sum =
        (if n = m + (if dir a then 1 else 0) - c then val a else 0) +
          ((select dir m (n + (c - (stepValue (dir a) : ℤ))) l).map val).sum := fun n => by
      have hc : Crosses m (n + c) (dir a) ↔ n = m + (if dir a then 1 else 0) - c := by
        rw [Crosses, eq_sub_iff_add_eq]
      rw [← add_sub_assoc]
      simp only [select, hc]
      split_ifs <;> simp
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ih,
      List.map_cons, List.sum_cons]

/-- The number of selected steps before the step `i`. -/
def selectPos (m h : ZMod N) (l : List α) (i : ℕ) : ℕ :=
  (select dir m h (l.take i)).length

/-- A selected step stands at its position in the selection. -/
theorem getElem?_selectPos {m h : ZMod N} {l : List α} {i : ℕ} (hi : i < l.length)
    (hc : Crosses m (h - (descent dir (l.take i) : ℤ)) (dir l[i])) :
    (select dir m h l)[selectPos dir m h l i]? = some l[i] := by
  have hl : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  nth_rewrite 1 [hl]
  rw [select_append, selectPos, List.getElem?_append_right le_rfl, Nat.sub_self, select, if_pos hc]
  rfl

/-- A step of the walk traversed backwards crosses the level exactly when the step does. -/
theorem crosses_reverse (hflip : ∀ a, dir (flip a) = !dir a) {m h : ZMod N} {l : List α} {i : ℕ}
    (hi : i < l.length) :
    Crosses m (h - (descent dir ((l.reverse.map flip).take (l.length - 1 - i)) : ℤ))
        (dir (flip l[i])) ↔
      Crosses m (h + (descent dir l : ℤ) - (descent dir (l.take i) : ℤ)) (dir l[i]) := by
  have hl : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have htake : (l.reverse.map flip).take (l.length - 1 - i) =
      (l.drop (i + 1)).reverse.map flip := by
    rw [← List.map_take, List.take_reverse, show l.length - (l.length - 1 - i) = i + 1 by omega]
  have hsum : descent dir l =
      descent dir (l.take i) + (stepValue (dir l[i]) + descent dir (l.drop (i + 1))) := by
    conv_lhs => rw [hl]
    rw [descent_append, descent_cons]
  rw [htake, descent_reverse dir flip hflip, hsum, hflip]
  cases dir l[i] <;> simp [Crosses, stepValue] <;> constructor <;> intro h' <;>
    linear_combination h'

/-- The position of a selected step in the selection traversed backwards. -/
theorem selectPos_reverse (hflip : ∀ a, dir (flip a) = !dir a) {m h : ZMod N} {l : List α} {i : ℕ}
    (hi : i < l.length)
    (hc : Crosses m (h + (descent dir l : ℤ) - (descent dir (l.take i) : ℤ)) (dir l[i])) :
    selectPos dir m h (l.reverse.map flip) (l.length - 1 - i) + 1 +
      selectPos dir m (h + (descent dir l : ℤ)) l i =
        (select dir m (h + (descent dir l : ℤ)) l).length := by
  have hl : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have htake : (l.reverse.map flip).take (l.length - 1 - i) =
      (l.drop (i + 1)).reverse.map flip := by
    rw [← List.map_take, List.take_reverse, show l.length - (l.length - 1 - i) = i + 1 by omega]
  have hsum : descent dir l =
      descent dir (l.take i) + (stepValue (dir l[i]) + descent dir (l.drop (i + 1))) := by
    conv_lhs => rw [hl]
    rw [descent_append, descent_cons]
  conv_rhs => arg 1; arg 4; rw [hl]
  rw [selectPos, htake, select_reverse dir flip hflip, List.length_map, List.length_reverse,
    select_append, select, if_pos hc, List.length_append, List.length_cons, selectPos]
  have : h + (descent dir (l.drop (i + 1)) : ℤ) =
      h + (descent dir l : ℤ) - (descent dir (l.take i) : ℤ) - (stepValue (dir l[i]) : ℤ) := by
    rw [hsum]; push_cast; ring
  rw [this]
  omega

/-- Every position of the selection is that of a selected step. -/
theorem exists_selectPos_eq {m h : ZMod N} {l : List α} {q : ℕ}
    (hq : q < (select dir m h l).length) :
    ∃ i, ∃ hi : i < l.length, Crosses m (h - (descent dir (l.take i) : ℤ)) (dir l[i]) ∧
      selectPos dir m h l i = q := by
  induction l generalizing h q with
  | nil => simp [select] at hq
  | cons a l ih =>
    simp only [select] at hq
    by_cases hc : Crosses m h (dir a)
    · rw [if_pos hc] at hq
      cases q with
      | zero => exact ⟨0, by simp, by simpa using hc, by simp [selectPos, select]⟩
      | succ q =>
        obtain ⟨i, hi, h1, h2⟩ := ih (h := h - (stepValue (dir a) : ℤ)) (q := q) (by simpa using hq)
        refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
        · simpa [sub_sub] using h1
        · simp [selectPos, select, hc] at h2 ⊢
          exact h2
    · rw [if_neg hc] at hq
      obtain ⟨i, hi, h1, h2⟩ := ih hq
      refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
      · simpa [sub_sub] using h1
      · simpa [selectPos, select, hc] using h2

end TuraevViro.LevelSelect
