/-
Marks on the strings of a row of a planar tangle: the crossings of one distinguished string.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Count

/-!
# Marked rows

A planar tangle in generic position meets a horizontal line between two of its slices in a row of
strings.  To follow one distinguished string through the tangle, each string of a row gets a mark:
it is free, or it is a piece of the distinguished string going down or going up, together with a
rational time.  The time is meant to grow strictly along the distinguished string, so that it can
never close up, and the rationals leave room for a new time between any two.

This file has the marks, the relation between a row and a later row with the same strings, and
the counting and splitting lemmas for rows.

## Main definitions

* `PlanarAlgebraB.Erase.Mark`: free, going down at a time, or going up at a time.
* `PlanarAlgebraB.Erase.Mark.Adv`: the same string one row further down.
* `PlanarAlgebraB.Erase.RowAdv`: the same strings one row further down.
* `PlanarAlgebraB.Erase.nfree`, `PlanarAlgebraB.Erase.nmarked`: the numbers of free and of marked
  strings of a row.
-/

namespace PlanarAlgebraB.Erase

/-- A mark on a string of a row: the string is free, or it is a piece of the distinguished string
going down or going up, with the time at which the distinguished string passes there. -/
inductive Mark
  | free
  | dn (t : ℚ)
  | up (t : ℚ)
  deriving DecidableEq

namespace Mark

/-- Whether a string is free, that is, not a piece of the distinguished string. -/
def isFree : Mark → Bool
  | free => true
  | _ => false

/-- The time of a mark; a free string gets the time zero. -/
def time : Mark → ℚ
  | free => 0
  | dn t => t
  | up t => t

/-- `Adv m m'`: the marks of one string on two rows, the second row below the first and met
later by the distinguished string.  A free string stays free; a piece going down is met later
below, a piece going up is met later above. -/
inductive Adv : Mark → Mark → Prop
  | free : Adv free free
  | dn {t t' : ℚ} : t < t' → Adv (dn t) (dn t')
  | up {t t' : ℚ} : t' < t → Adv (up t) (up t')

/-- Two steps down a string make one. -/
theorem Adv.trans {a b c : Mark} (h : Adv a b) (h' : Adv b c) : Adv a c := by
  cases h with
  | free => exact h'
  | dn h => cases h' with | dn h' => exact .dn (lt_trans h h')
  | up h => cases h' with | up h' => exact .up (lt_trans h' h)

/-- Between two rows there is room for a third. -/
theorem Adv.dense {a c : Mark} (h : Adv a c) : ∃ b, Adv a b ∧ Adv b c := by
  cases h with
  | free => exact ⟨Mark.free, .free, .free⟩
  | dn h =>
    obtain ⟨q, h1, h2⟩ := exists_between h
    exact ⟨Mark.dn q, .dn h1, .dn h2⟩
  | up h =>
    obtain ⟨q, h1, h2⟩ := exists_between h
    exact ⟨Mark.up q, .up h2, .up h1⟩

end Mark

/-- The number of free strings of a row. -/
def nfree (ρ : List Mark) : ℕ :=
  ρ.countP Mark.isFree

/-- The number of strings of a row that are pieces of the distinguished string. -/
def nmarked (ρ : List Mark) : ℕ :=
  ρ.countP fun m => !m.isFree

/-- `RowAdv ρ ρ'`: the rows `ρ` and `ρ'` have the same strings, `ρ'` lying below `ρ` and being
met later by the distinguished string. -/
def RowAdv (ρ ρ' : List Mark) : Prop :=
  List.Forall₂ Mark.Adv ρ ρ'

/-- The empty row has no free string. -/
@[simp] theorem nfree_nil : nfree [] = 0 := rfl

/-- The empty row has no marked string. -/
@[simp] theorem nmarked_nil : nmarked [] = 0 := rfl

/-- The free strings of two rows put side by side. -/
@[simp] theorem nfree_append (ρ ρ' : List Mark) : nfree (ρ ++ ρ') = nfree ρ + nfree ρ' :=
  List.countP_append

/-- The marked strings of two rows put side by side. -/
@[simp] theorem nmarked_append (ρ ρ' : List Mark) :
    nmarked (ρ ++ ρ') = nmarked ρ + nmarked ρ' :=
  List.countP_append

/-- A free string in front of a row is one more free string. -/
@[simp] theorem nfree_cons_free (ρ : List Mark) : nfree (Mark.free :: ρ) = nfree ρ + 1 := by
  simp [nfree, List.countP_cons, Mark.isFree]

/-- A piece going down in front of a row is no free string. -/
@[simp] theorem nfree_cons_dn (t : ℚ) (ρ : List Mark) : nfree (Mark.dn t :: ρ) = nfree ρ := by
  simp [nfree, Mark.isFree]

/-- A piece going up in front of a row is no free string. -/
@[simp] theorem nfree_cons_up (t : ℚ) (ρ : List Mark) : nfree (Mark.up t :: ρ) = nfree ρ := by
  simp [nfree, Mark.isFree]

/-- A free string in front of a row is no marked string. -/
@[simp] theorem nmarked_cons_free (ρ : List Mark) : nmarked (Mark.free :: ρ) = nmarked ρ := by
  simp [nmarked, Mark.isFree]

/-- A piece going down in front of a row is one more marked string. -/
@[simp] theorem nmarked_cons_dn (t : ℚ) (ρ : List Mark) :
    nmarked (Mark.dn t :: ρ) = nmarked ρ + 1 := by
  simp [nmarked, Mark.isFree]

/-- A piece going up in front of a row is one more marked string. -/
@[simp] theorem nmarked_cons_up (t : ℚ) (ρ : List Mark) :
    nmarked (Mark.up t :: ρ) = nmarked ρ + 1 := by
  simp [nmarked, Mark.isFree]

/-- All strings of a row of free strings are free. -/
@[simp] theorem nfree_replicate_free (k : ℕ) : nfree (List.replicate k Mark.free) = k := by
  simp [nfree, List.countP_replicate, Mark.isFree]

/-- A row of free strings has no marked string. -/
@[simp] theorem nmarked_replicate_free (k : ℕ) : nmarked (List.replicate k Mark.free) = 0 := by
  simp [nmarked, List.countP_replicate, Mark.isFree]

/-- Every string of a row is free or marked. -/
theorem nfree_add_nmarked (ρ : List Mark) : nfree ρ + nmarked ρ = ρ.length := by
  induction ρ with
  | nil => rfl
  | cons m ρ ih => cases m <;> simp <;> omega

/-- A row without marked strings consists of free strings. -/
theorem eq_replicate_of_nmarked_eq_zero {ρ : List Mark} (h : nmarked ρ = 0) :
    ρ = List.replicate ρ.length Mark.free := by
  induction ρ with
  | nil => rfl
  | cons m ρ ih =>
    cases m with
    | free => rw [nmarked_cons_free] at h; rw [List.length_cons, List.replicate_succ, ← ih h]
    | dn t => simp at h
    | up t => simp at h

/-- A row all of whose strings are free has no marked string. -/
theorem nmarked_eq_zero_of_forall {ρ : List Mark} (h : ∀ m ∈ ρ, m = Mark.free) :
    nmarked ρ = 0 := by
  induction ρ with
  | nil => rfl
  | cons m ρ ih =>
    rw [h m List.mem_cons_self, nmarked_cons_free]
    exact ih fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- In a row without marked strings every string is free. -/
theorem nfree_eq_length {ρ : List Mark} (h : nmarked ρ = 0) : nfree ρ = ρ.length := by
  have := nfree_add_nmarked ρ
  omega

/-- A row of `k` strings without marked strings is the row of `k` free strings. -/
theorem eq_replicate_of_nmarked {ρ : List Mark} {k : ℕ} (h : nmarked ρ = 0) (hl : ρ.length = k) :
    ρ = List.replicate k Mark.free := by
  rw [eq_replicate_of_nmarked_eq_zero h, hl]

namespace RowAdv

/-- A row and a later row of the same strings have the same length. -/
theorem length_eq {ρ ρ' : List Mark} (h : RowAdv ρ ρ') : ρ.length = ρ'.length :=
  List.Forall₂.length_eq h

/-- Two steps down make one. -/
theorem trans {ρ ρ' ρ'' : List Mark} (h : RowAdv ρ ρ') (h' : RowAdv ρ' ρ'') : RowAdv ρ ρ'' := by
  induction h generalizing ρ'' with
  | nil => cases h'; exact .nil
  | cons hab _ ih =>
    cases h' with
    | cons hbc h' => exact .cons (hab.trans hbc) (ih h')

/-- Between a row and a later row there is room for a third. -/
theorem dense {ρ ρ' : List Mark} (h : RowAdv ρ ρ') : ∃ ρ₁, RowAdv ρ ρ₁ ∧ RowAdv ρ₁ ρ' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hab _ ih =>
    obtain ⟨b, h1, h2⟩ := hab.dense
    obtain ⟨ρ₁, h3, h4⟩ := ih
    exact ⟨b :: ρ₁, .cons h1 h3, .cons h2 h4⟩

/-- The rows may be put side by side. -/
theorem append {A A' B B' : List Mark} (h : RowAdv A A') (h' : RowAdv B B') :
    RowAdv (A ++ B) (A' ++ B') :=
  List.rel_append h h'

/-- A later row of a row in two parts is in two parts. -/
theorem of_append_left {A B ρ : List Mark} (h : RowAdv (A ++ B) ρ) :
    ∃ A' B', ρ = A' ++ B' ∧ RowAdv A A' ∧ RowAdv B B' := by
  induction A generalizing ρ with
  | nil => exact ⟨[], ρ, rfl, .nil, h⟩
  | cons a A ih =>
    obtain ⟨b, ρ', hab, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨A', B', rfl, hA, hB⟩ := ih h'
    exact ⟨b :: A', B', rfl, .cons hab hA, hB⟩

/-- An earlier row of a row in two parts is in two parts. -/
theorem of_append_right {A' B' ρ : List Mark} (h : RowAdv ρ (A' ++ B')) :
    ∃ A B, ρ = A ++ B ∧ RowAdv A A' ∧ RowAdv B B' := by
  induction A' generalizing ρ with
  | nil => exact ⟨[], ρ, rfl, .nil, h⟩
  | cons a A' ih =>
    obtain ⟨b, ρ', hab, h', rfl⟩ := List.forall₂_cons_right_iff.1 h
    obtain ⟨A, B, rfl, hA, hB⟩ := ih h'
    exact ⟨b :: A, B, rfl, .cons hab hA, hB⟩

/-- A row and a later row have the same number of free strings. -/
theorem nfree_eq {ρ ρ' : List Mark} (h : RowAdv ρ ρ') : nfree ρ = nfree ρ' := by
  induction h with
  | nil => rfl
  | cons hab _ ih => cases hab <;> simp [ih]

/-- A row and a later row have the same number of marked strings. -/
theorem nmarked_eq {ρ ρ' : List Mark} (h : RowAdv ρ ρ') : nmarked ρ = nmarked ρ' := by
  induction h with
  | nil => rfl
  | cons hab _ ih => cases hab <;> simp [ih]

/-- Free strings stay free. -/
theorem replicate_free (k : ℕ) :
    RowAdv (List.replicate k Mark.free) (List.replicate k Mark.free) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons .free ih

/-- Below free strings the strings are free. -/
theorem eq_replicate_left {k : ℕ} {ρ : List Mark} (h : RowAdv (List.replicate k Mark.free) ρ) :
    ρ = List.replicate k Mark.free := by
  have h0 : nmarked ρ = 0 := by rw [← h.nmarked_eq, nmarked_replicate_free]
  rw [eq_replicate_of_nmarked_eq_zero h0, ← h.length_eq, List.length_replicate]

/-- Above free strings the strings are free. -/
theorem eq_replicate_right {k : ℕ} {ρ : List Mark} (h : RowAdv ρ (List.replicate k Mark.free)) :
    ρ = List.replicate k Mark.free := by
  have h0 : nmarked ρ = 0 := by rw [h.nmarked_eq, nmarked_replicate_free]
  rw [eq_replicate_of_nmarked_eq_zero h0, h.length_eq, List.length_replicate]

/-- A piece going down in a row is met later in the row below. -/
theorem exists_dn_of_mem {ρ ρ' : List Mark} (h : RowAdv ρ ρ') {t : ℚ} (ht : Mark.dn t ∈ ρ) :
    ∃ t', Mark.dn t' ∈ ρ' ∧ t < t' := by
  induction h with
  | nil => simp at ht
  | cons hab _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · cases hab with
      | dn hlt => exact ⟨_, List.mem_cons_self, hlt⟩
    · obtain ⟨t', h1, h2⟩ := ih ht
      exact ⟨t', List.mem_cons_of_mem _ h1, h2⟩

/-- A piece going up in a row is met later in the row above. -/
theorem exists_up_of_mem {ρ ρ' : List Mark} (h : RowAdv ρ ρ') {t : ℚ} (ht : Mark.up t ∈ ρ') :
    ∃ t', Mark.up t' ∈ ρ ∧ t < t' := by
  induction h with
  | nil => simp at ht
  | cons hab _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · cases hab with
      | up hlt => exact ⟨_, List.mem_cons_self, hlt⟩
    · obtain ⟨t', h1, h2⟩ := ih ht
      exact ⟨t', List.mem_cons_of_mem _ h1, h2⟩

end RowAdv

/-- The shape of a list cut at a given length inside its first part: if `X ++ Y = A ++ Z` and
`A` is longer than `X` by `d`, then `A` is `X` followed by the first `d` entries of `Y`. -/
theorem exists_of_append_eq_append {α : Type*} {X Y A Z : List α} {d : ℕ}
    (h : X ++ Y = A ++ Z) (hl : A.length = X.length + d) :
    ∃ D, D.length = d ∧ A = X ++ D ∧ Y = D ++ Z := by
  rcases List.append_eq_append_iff.1 h with ⟨D, rfl, rfl⟩ | ⟨D, rfl, rfl⟩
  · exact ⟨D, by simpa using hl, rfl, rfl⟩
  · rw [List.length_append] at hl
    have hD : D = [] := List.length_eq_zero_iff.1 (by omega)
    subst hD
    exact ⟨[], by simp; omega, by simp, by simp⟩

/-- A list with at least `m` entries is its first `m` entries followed by the others. -/
theorem exists_append_of_le_length {α : Type*} {l : List α} {m : ℕ} (h : m ≤ l.length) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.length = m :=
  ⟨l.take m, l.drop m, (List.take_append_drop m l).symm, by rw [List.length_take]; omega⟩

end PlanarAlgebraB.Erase
