/-
The recursion of Elias and Hogancamp over binary sequences, in any commutative ring.
-/
import Canon.TorusLinkHomology.HogancampMellit
import Mathlib.Data.List.Infix
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rules of Elias and Hogancamp over a commutative ring

A binary sequence is a list of booleans, `true` standing for the entry `1`. Elias and Hogancamp
order binary sequences by length, then by the number of zeroes, then by the number of inversions
(`HogancampMellit.inversions`, which also ends the recursion of Hogancamp and Mellit), and use
this order to show that three rules determine one function on binary sequences:
`g ∅ = 1`, `g (v·1) = c v * g v` and `g (v·0) = x * g (0·v) + g (1·v)`. This file does this for
an arbitrary commutative ring, an arbitrary factor `c v` and an arbitrary `x` such that `1 - x` has
an inverse `y`.

## Main results

* `EliasHogancamp.append_induction`: induction over binary sequences along the order.
* `EliasHogancamp.solution`: the solution of the rules, by recursion along the order.
* `EliasHogancamp.existsUnique_rules`: exactly one function satisfies the rules.
-/

namespace EliasHogancamp

open HogancampMellit (inversions inversions_append_false)

/-- A nonempty binary sequence whose last entry is one ends with a one. -/
theorem dropLast_append_true {v : List Bool} (h : v ≠ []) (hb : v.getLast h = true) :
    v.dropLast ++ [true] = v := by
  rw [← hb]
  exact List.dropLast_append_getLast h

/-- A nonempty binary sequence whose last entry is not one ends with a zero. -/
theorem dropLast_append_false {v : List Bool} (h : v ≠ []) (hb : ¬v.getLast h = true) :
    v.dropLast ++ [false] = v := by
  have hlast : v.getLast h = false := by simpa using hb
  rw [← hlast]
  exact List.dropLast_append_getLast h

/-- A sequence without a one does not change when a zero moves from its end to its front. -/
theorem cons_false_eq_append_false {v : List Bool} (hv : true ∉ v) :
    false :: v = v ++ [false] := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd List.mem_cons_self hv
    subst hb
    rw [List.cons_append, ← ih fun h => hv (List.mem_cons_of_mem _ h)]

/-- Dropping the last entry of a nonempty sequence lowers the triple (length, zeroes,
inversions), since it lowers the length. -/
theorem termination_dropLast {v : List Bool} (h : v ≠ []) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      (v.dropLast.length, v.dropLast.count false, inversions v.dropLast)
      (v.length, v.count false, inversions v) := by
  refine Prod.Lex.left _ _ ?_
  rw [List.length_dropLast]
  exact Nat.sub_lt (List.length_pos_iff.2 h) Nat.one_pos

/-- Moving a final zero to the front of a sequence that contains a one lowers the triple
(length, zeroes, inversions): length and zeroes stay, and one inversion is lost for each one. -/
theorem termination_false_cons {v : List Bool} (h : v ≠ []) (hb : ¬v.getLast h = true)
    (ht : true ∈ v) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((false :: v.dropLast).length, (false :: v.dropLast).count false,
        inversions (false :: v.dropLast))
      (v.length, v.count false, inversions v) := by
  have hv := dropLast_append_false h hb
  generalize v.dropLast = u at hv
  subst hv
  have hu : 0 < u.count true := List.count_pos_iff.2 (by simpa using ht)
  refine Prod.lex_def.2 (Or.inr ⟨by simp, Prod.lex_def.2 (Or.inr ⟨by simp, ?_⟩)⟩)
  simp only [inversions, inversions_append_false]
  omega

/-- Replacing a final zero by a one in front lowers the triple (length, zeroes, inversions):
the length stays and a zero is lost. -/
theorem termination_true_cons {v : List Bool} (h : v ≠ []) (hb : ¬v.getLast h = true) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((true :: v.dropLast).length, (true :: v.dropLast).count false,
        inversions (true :: v.dropLast))
      (v.length, v.count false, inversions v) := by
  have hv := dropLast_append_false h hb
  generalize v.dropLast = u at hv
  subst hv
  exact Prod.lex_def.2 (Or.inr ⟨by simp, Prod.Lex.left _ _ (by simp)⟩)

/-- **Induction along the order of Elias and Hogancamp.** A property of binary sequences holds
for all of them if it holds for the empty sequence, passes from `u` to `u·1`, passes from `0·u`
and `1·u` to `u·0` when `u` contains a one, and passes from `1·u` to `u·0` when `u` is a zero
sequence. -/
theorem append_induction {C : List Bool → Prop} (nil : C [])
    (append_true : ∀ u, C u → C (u ++ [true]))
    (append_false : ∀ u, true ∈ u → C (false :: u) → C (true :: u) → C (u ++ [false]))
    (zeros : ∀ u, true ∉ u → C (true :: u) → C (u ++ [false])) (v : List Bool) : C v :=
  if h : v = [] then h ▸ nil
  else if hb : v.getLast h = true then
    dropLast_append_true h hb ▸
      append_true v.dropLast (append_induction nil append_true append_false zeros v.dropLast)
  else if ht : true ∈ v.dropLast then
    dropLast_append_false h hb ▸ append_false v.dropLast ht
      (append_induction nil append_true append_false zeros (false :: v.dropLast))
      (append_induction nil append_true append_false zeros (true :: v.dropLast))
  else
    dropLast_append_false h hb ▸ zeros v.dropLast ht
      (append_induction nil append_true append_false zeros (true :: v.dropLast))
termination_by (v.length, v.count false, inversions v)
decreasing_by
  · exact termination_dropLast h
  · exact termination_false_cons h hb (List.mem_of_mem_dropLast ht)
  · exact termination_true_cons h hb
  · exact termination_true_cons h hb

variable {A : Type*} [CommRing A]

/-- The solution of the rules `g ∅ = 1`, `g (v·1) = c v * g v` and
`g (v·0) = x * g (0·v) + g (1·v)` in a commutative ring in which `y` is the inverse of `1 - x`,
by recursion along the order of Elias and Hogancamp. On a zero sequence the third rule has the
same value on both sides and is solved for it: `g (0ⁿ) = y * g (1·0ⁿ⁻¹)`. -/
def solution (c : List Bool → A) (x y : A) (v : List Bool) : A :=
  if h : v = [] then 1
  else if _hb : v.getLast h = true then c v.dropLast * solution c x y v.dropLast
  else if _ht : true ∈ v then
    x * solution c x y (false :: v.dropLast) + solution c x y (true :: v.dropLast)
  else y * solution c x y (true :: v.dropLast)
termination_by (v.length, v.count false, inversions v)
decreasing_by
  · exact termination_dropLast h
  · exact termination_false_cons h _hb _ht
  · exact termination_true_cons h _hb
  · exact termination_true_cons h _hb

/-- The solution is `1` on the empty sequence. -/
theorem solution_nil (c : List Bool → A) (x y : A) : solution c x y [] = 1 := by
  rw [solution]
  simp

/-- The solution obeys the rule for a final one. -/
theorem solution_append_true (c : List Bool → A) (x y : A) (v : List Bool) :
    solution c x y (v ++ [true]) = c v * solution c x y v := by
  rw [solution]
  simp

/-- The solution obeys the rule for a final zero after a sequence with a one. -/
theorem solution_append_false_of_mem (c : List Bool → A) (x y : A) {v : List Bool}
    (hv : true ∈ v) :
    solution c x y (v ++ [false]) =
      x * solution c x y (false :: v) + solution c x y (true :: v) := by
  rw [solution]
  simp [hv]

/-- On a zero sequence the solution is `y` times that of the sequence whose first entry is
replaced by a one. -/
theorem solution_append_false_of_not_mem (c : List Bool → A) (x y : A) {v : List Bool}
    (hv : true ∉ v) :
    solution c x y (v ++ [false]) = y * solution c x y (true :: v) := by
  rw [solution]
  simp [hv]

/-- The solution obeys the rule for a final zero, for every sequence, when `y` is the inverse of
`1 - x`. -/
theorem solution_append_false (c : List Bool → A) {x y : A} (hy : y * (1 - x) = 1)
    (v : List Bool) :
    solution c x y (v ++ [false]) =
      x * solution c x y (false :: v) + solution c x y (true :: v) := by
  by_cases hv : true ∈ v
  · exact solution_append_false_of_mem c x y hv
  · rw [cons_false_eq_append_false hv, solution_append_false_of_not_mem c x y hv]
    linear_combination solution c x y (true :: v) * hy

/-- Two functions on binary sequences that satisfy the rules are equal, when `1 - x` has an
inverse. -/
theorem eq_of_rules {c : List Bool → A} {x y : A} (hy : y * (1 - x) = 1) {g g' : List Bool → A}
    (h₁ : g [] = 1) (h₂ : ∀ v, g (v ++ [true]) = c v * g v)
    (h₃ : ∀ v, g (v ++ [false]) = x * g (false :: v) + g (true :: v))
    (h₁' : g' [] = 1) (h₂' : ∀ v, g' (v ++ [true]) = c v * g' v)
    (h₃' : ∀ v, g' (v ++ [false]) = x * g' (false :: v) + g' (true :: v)) : g = g' := by
  funext v
  induction v using append_induction with
  | nil => rw [h₁, h₁']
  | append_true u ih => rw [h₂, h₂', ih]
  | append_false u _ ih₀ ih₁ => rw [h₃, h₃', ih₀, ih₁]
  | zeros u hu ih =>
    have e := h₃ u
    have e' := h₃' u
    rw [cons_false_eq_append_false hu] at e e'
    calc g (u ++ [false]) = y * (1 - x) * g (u ++ [false]) := by rw [hy, one_mul]
      _ = y * g (true :: u) := by linear_combination y * e
      _ = y * g' (true :: u) := by rw [ih]
      _ = y * (1 - x) * g' (u ++ [false]) := by linear_combination -y * e'
      _ = g' (u ++ [false]) := by rw [hy, one_mul]

/-- **Existence and uniqueness.** In a commutative ring in which `1 - x` has the inverse `y`,
exactly one function `g` on binary sequences satisfies `g ∅ = 1`, `g (v·1) = c v * g v` and
`g (v·0) = x * g (0·v) + g (1·v)` for all `v`. -/
theorem existsUnique_rules (c : List Bool → A) (x y : A) (hy : y * (1 - x) = 1) :
    ∃! g : List Bool → A, g [] = 1 ∧ (∀ v : List Bool, g (v ++ [true]) = c v * g v) ∧
      ∀ v : List Bool, g (v ++ [false]) = x * g (false :: v) + g (true :: v) :=
  ⟨solution c x y,
    ⟨solution_nil c x y, solution_append_true c x y, solution_append_false c hy⟩,
    fun _ hg => eq_of_rules hy hg.1 hg.2.1 hg.2.2 (solution_nil c x y)
      (solution_append_true c x y) (solution_append_false c hy)⟩

end EliasHogancamp
