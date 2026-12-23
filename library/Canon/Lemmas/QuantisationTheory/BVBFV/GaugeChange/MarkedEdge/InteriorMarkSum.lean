/-
The sum over the places of a mark in a list.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Marking one item of a list

One item of a list at a time is replaced by its marked version, with the sign `c ^ k` at the place
`k`.  If exchanging two unmarked neighbours multiplies a function of lists by `c` and exchanging a
mark with an unmarked neighbour does not change it, then rearranging the list multiplies the sum
over the places of the mark by the same factor as the unmarked value.

## Main definitions

* `QuantisationTheory.BVBFV.markSum`: the sum.

## Main results

* `QuantisationTheory.BVBFV.markSum_eq_sum`: it is the sum over the places.
* `QuantisationTheory.BVBFV.exists_markSum_perm`: **rearranging.**

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

variable {J Y : Type*} (c : ℝ) (Φ : List Y → ℝ) (f g : J → Y)

/-- The signed sum over the places of the mark `g` among the items `f`, after a prefix. -/
def markSum : List Y → List J → ℝ
  | _, [] => 0
  | pre, x :: l => Φ (pre ++ g x :: l.map f) + c * markSum (pre ++ [f x]) l

/-- **The sum over the places.** -/
theorem markSum_eq_sum (pre : List Y) (l : List J) :
    markSum c Φ f g pre l =
      ∑ k : Fin l.length, c ^ k.1 * Φ (pre ++ (l.map f).set k (g (l.get k))) := by
  induction l generalizing pre with
  | nil => simp [markSum]
  | cons x l ih =>
    rw [markSum, ih, Finset.mul_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length)
      (fun k => c ^ k.1 * Φ (pre ++ ((x :: l).map f).set k (g ((x :: l).get k))))).symm
    simp [pow_succ, mul_assoc, mul_left_comm c]

variable {c Φ f g}

/-- Exchanging two items of the prefix. -/
theorem markSum_swap_prefix
    (hff : ∀ pre post x y, Φ (pre ++ f x :: f y :: post) = c * Φ (pre ++ f y :: f x :: post))
    (pre post : List Y) (x y : J) (l : List J) :
    markSum c Φ f g (pre ++ f x :: f y :: post) l =
      c * markSum c Φ f g (pre ++ f y :: f x :: post) l := by
  induction l generalizing post with
  | nil => simp [markSum]
  | cons z l ih =>
    simp only [markSum, List.append_assoc, List.cons_append]
    rw [hff, ih]
    ring

/-- **Rearranging the list** multiplies the sum by the same factor as the unmarked value. -/
theorem exists_markSum_perm (hc : c * c = 1)
    (hff : ∀ pre post x y, Φ (pre ++ f x :: f y :: post) = c * Φ (pre ++ f y :: f x :: post))
    (hgf : ∀ pre post x y, Φ (pre ++ g x :: f y :: post) = Φ (pre ++ f y :: g x :: post))
    {l l' : List J} (h : l.Perm l') :
    ∃ s : ℝ, (∀ pre, Φ (pre ++ l.map f) = s * Φ (pre ++ l'.map f)) ∧
      ∀ pre, markSum c Φ f g pre l = s * markSum c Φ f g pre l' := by
  induction h with
  | nil => exact ⟨1, fun _ => (one_mul _).symm, fun _ => (one_mul _).symm⟩
  | @cons x l l' _ ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨s, fun pre => ?_, fun pre => ?_⟩
    · simpa using h1 (pre ++ [f x])
    · simp only [markSum]
      rw [show pre ++ g x :: l.map f = (pre ++ [g x]) ++ l.map f by simp,
        show pre ++ g x :: l'.map f = (pre ++ [g x]) ++ l'.map f by simp, h1, h2]
      ring
  | swap x y l =>
    refine ⟨c, fun pre => hff pre _ y x, fun pre => ?_⟩
    simp only [markSum, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [hgf pre (l.map f) y x, ← hgf pre (l.map f) x y, markSum_swap_prefix hff pre [] y x l]
    linear_combination -Φ (pre ++ f x :: g y :: l.map f) * hc
  | trans _ _ ih ih' =>
    obtain ⟨s, h1, h2⟩ := ih
    obtain ⟨t, h3, h4⟩ := ih'
    exact ⟨s * t, fun pre => by rw [h1, h3, mul_assoc], fun pre => by rw [h2, h4, mul_assoc]⟩

end QuantisationTheory.BVBFV
