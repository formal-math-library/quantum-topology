/-
Cancellation of cusps along a loop.
-/
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Cancellation of cusps along a loop

Read around a closed loop, each cusp points to the left or to the right, so the cusps form a
cyclic word in two letters.  Two neighbouring cusps on the same side may be deleted.  The
absolute value of the alternating sum of the word, right and left counted as `1` and `-1`, is kept
by every deletion, and a word of even length with no two equal neighbours has exactly that many
letters.  Hence the number of letters that remain after all possible deletions does not depend on
their order.

* `Virtual.CuspWord.Cancels`: one deletion in a cyclic word.
* `Virtual.CuspWord.length_eq_of_reflTransGen`: the number of letters left by any maximal chain of
  deletions.
-/

namespace Virtual.CuspWord

/-- The two sides as the integers `1` and `-1`. -/
def sideValue (s : Bool) : ℤ := if s then 1 else -1

/-- The alternating sum of the sides along a word of cusps. -/
def altSum (l : List Bool) : ℤ := (l.map sideValue).alternatingSum

/-- The cyclic word `l'` is the cyclic word `l` without two equal neighbouring letters. -/
def Cancels (l l' : List Bool) : Prop :=
  ∃ (s : Bool) (u : List Bool), l ~r (s :: s :: u) ∧ l' ~r u

/-- The cyclic word has no two equal neighbouring letters that could be deleted. -/
def IsReduced (l : List Bool) : Prop := ∀ l', ¬ Cancels l l'

/-- The empty word has alternating sum `0`. -/
@[simp]
theorem altSum_nil : altSum [] = 0 := rfl

/-- Putting a letter in front negates the alternating sum and adds the value of the letter. -/
theorem altSum_cons (a : Bool) (l : List Bool) : altSum (a :: l) = sideValue a - altSum l := by
  simp [altSum, List.alternatingSum_cons]

/-- The alternating sum of a concatenation. -/
theorem altSum_append (l₁ l₂ : List Bool) :
    altSum (l₁ ++ l₂) = altSum l₁ + (-1 : ℤ) ^ l₁.length * altSum l₂ := by
  simp [altSum, List.alternatingSum_append]

/-- Rotating a word of even length changes its alternating sum at most by a sign. -/
theorem natAbs_altSum_of_isRotated {l l' : List Bool} (h : l ~r l') (he : Even l.length) :
    (altSum l').natAbs = (altSum l).natAbs := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  set k' := k % l.length
  conv_rhs => rw [← List.take_append_drop k' l]
  rw [← List.take_append_drop k' l, List.length_append, Nat.even_add] at he
  rw [altSum_append, altSum_append]
  rcases Nat.even_or_odd (l.take k').length with h1 | h1
  · rw [(he.1 h1).neg_one_pow, h1.neg_one_pow, one_mul, one_mul, add_comm]
  · have h2 : Odd (l.drop k').length :=
      Nat.not_even_iff_odd.1 fun h' => Nat.not_even_iff_odd.2 h1 (he.2 h')
    rw [h2.neg_one_pow, h1.neg_one_pow, ← Int.natAbs_neg]
    congr 1
    ring

/-- A deletion shortens a word by two letters. -/
theorem length_of_cancels {l l' : List Bool} (h : Cancels l l') : l.length = l'.length + 2 := by
  obtain ⟨s, u, h₁, h₂⟩ := h
  rw [h₁.perm.length_eq, h₂.perm.length_eq]
  simp

/-- A deletion keeps the parity of the length. -/
theorem even_of_cancels {l l' : List Bool} (h : Cancels l l') (he : Even l.length) :
    Even l'.length := by
  rw [length_of_cancels h] at he
  simpa [parity_simps] using he

/-- A deletion keeps the absolute value of the alternating sum. -/
theorem natAbs_altSum_of_cancels {l l' : List Bool} (h : Cancels l l') (he : Even l.length) :
    (altSum l').natAbs = (altSum l).natAbs := by
  have he' := even_of_cancels h he
  obtain ⟨s, u, h₁, h₂⟩ := h
  rw [← natAbs_altSum_of_isRotated h₁ he, ← natAbs_altSum_of_isRotated h₂ he', altSum_cons,
    altSum_cons]
  simp

/-- Equal neighbouring letters in a reduced word do not occur. -/
theorem isChain_of_isReduced {l : List Bool} (h : IsReduced l) : l.IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi heq
  have h₁ : l.rotate i = l.drop i ++ l.take i :=
    List.rotate_eq_drop_append_take (by omega)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), ← heq] at h₁
  exact h _ ⟨l[i], l.drop (i + 1 + 1) ++ l.take i, ⟨i, h₁⟩, List.IsRotated.refl _⟩

/-- The alternating sum of a word whose neighbours differ is its length, up to the first sign. -/
theorem altSum_of_isChain :
    ∀ (a : Bool) (t : List Bool), (a :: t).IsChain (· ≠ ·) →
      altSum (a :: t) = sideValue a * ((t.length : ℤ) + 1)
  | a, [], _ => by simp [altSum_cons]
  | a, b :: t, h => by
    rw [List.isChain_cons_cons] at h
    rw [altSum_cons, altSum_of_isChain b t h.2]
    have hb : sideValue b = -sideValue a := by
      obtain ⟨hab, -⟩ := h
      revert hab
      cases a <;> cases b <;> simp [sideValue]
    rw [hb, List.length_cons]
    push_cast
    ring

/-- A reduced word has as many letters as the absolute value of its alternating sum. -/
theorem length_eq_of_isReduced {l : List Bool} (h : IsReduced l) :
    l.length = (altSum l).natAbs := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [altSum_of_isChain a t (isChain_of_isReduced h), Int.natAbs_mul]
    have : (sideValue a).natAbs = 1 := by cases a <;> rfl
    rw [this, one_mul, List.length_cons]
    omega

/-- A chain of deletions keeps the parity of the length and the absolute value of the alternating
sum. -/
theorem natAbs_altSum_of_reflTransGen {l l' : List Bool}
    (h : Relation.ReflTransGen Cancels l l') (he : Even l.length) :
    Even l'.length ∧ (altSum l').natAbs = (altSum l).natAbs := by
  induction h with
  | refl => exact ⟨he, rfl⟩
  | tail _ hs ih =>
    exact ⟨even_of_cancels hs ih.1, (natAbs_altSum_of_cancels hs ih.1).trans ih.2⟩

/-- Whatever the order of the deletions, a word of even length ends with as many letters as the
absolute value of its alternating sum; this number is even. -/
theorem length_eq_of_reflTransGen {l l' : List Bool} (h : Relation.ReflTransGen Cancels l l')
    (hr : IsReduced l') (he : Even l.length) :
    l'.length = (altSum l).natAbs ∧ Even l'.length := by
  obtain ⟨h₁, h₂⟩ := natAbs_altSum_of_reflTransGen h he
  exact ⟨(length_eq_of_isReduced hr).trans h₂, h₁⟩

end Virtual.CuspWord
