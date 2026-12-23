/-
The cusp word of a loop and the sum of the weights along it.
-/
import Canon.Lemmas.Virtual.Arrow.CycleSums
import Canon.Lemmas.Virtual.CuspWord
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.List.Iterate

/-!
# The cusp word of a loop and the weights

Along a loop, followed by the permutation `φ`, the step at a point `z` passes a cusp exactly if
its weight `g z` is not zero.  Whether the direction of travel agrees with the orientation is a
bit `p` that changes at the cusps alone, and a weight is the side of the cusp times the sign of
that bit.  So the alternating sum of the sides read along the loop is, up to sign, the sum of the
weights.

* `Virtual.Arrow.cuspWord`: the sides of the cusps met along a list of steps.
* `Virtual.Arrow.altSum_cuspWord_iterate`: the alternating sum along a stretch of a loop.
* `Virtual.Arrow.length_reduced_cuspWord`: the number of cusps left on a loop after cancellation
  is the absolute sum of the weights on its cycle.
-/

open Equiv Finset

namespace Virtual.Arrow

variable {H : Type*} {φ : Perm H} {g : H → ℤ} {p : H → Bool}

/-- The sides of the cusps met in a list of steps: the step at `z` has a cusp if `g z ≠ 0`, on the
side told by `g z` and the bit `p z`. -/
def cuspWord (g : H → ℤ) (p : H → Bool) (l : List H) : List Bool :=
  (l.filter fun z => decide (g z ≠ 0)).map fun z => decide (g z = CuspWord.sideValue (p z))

/-- Along a stretch of a loop the alternating sum of the sides is the sum of the weights, with the
sign of the first bit; the bit has changed as often as there are cusps. -/
theorem altSum_cuspWord_iterate (hflip : ∀ z, p (φ z) = if g z = 0 then p z else !p z)
    (hg : ∀ z, (g z).natAbs ≤ 1) (k : ℕ) (x : H) :
    CuspWord.altSum (cuspWord g p (List.iterate φ x k)) =
        CuspWord.sideValue (p x) * ∑ i ∈ range k, g ((φ ^ i) x) ∧
      ((p ((φ ^ k) x) = p x) ↔ Even (cuspWord g p (List.iterate φ x k)).length) := by
  induction k generalizing x with
  | zero => simp [cuspWord, List.iterate]
  | succ k ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (φ x)
    rw [List.iterate, sum_range_succ', pow_succ, Perm.mul_apply]
    simp only [pow_succ, Perm.mul_apply, pow_zero, Perm.one_apply]
    have hcons : cuspWord g p (x :: List.iterate φ (φ x) k) = if g x = 0 then
        cuspWord g p (List.iterate φ (φ x) k) else
        decide (g x = CuspWord.sideValue (p x)) :: cuspWord g p (List.iterate φ (φ x) k) := by
      by_cases h : g x = 0 <;> simp [cuspWord, h]
    rw [hcons]
    by_cases h : g x = 0
    · have hp : p (φ x) = p x := by rw [hflip, if_pos h]
      rw [if_pos h, ih₁, h, add_zero, hp]
      exact ⟨rfl, by rw [← hp]; exact ih₂⟩
    · have hp : p (φ x) = !p x := by rw [hflip, if_neg h]
      rw [if_neg h, CuspWord.altSum_cons, ih₁, hp, List.length_cons, Nat.even_add_one, ← ih₂, hp]
      constructor
      · have hx : g x = 1 ∨ g x = -1 := by
          have := hg x
          omega
        cases p x <;> rcases hx with e | e <;> rw [e] <;> simp [CuspWord.sideValue] <;> ring
      · cases p ((φ ^ k) (φ x)) <;> cases p x <;> simp

/-- The cycle through `x` is run through once in as many steps as its least period. -/
theorem cycleSet_eq_image_range [Fintype H] [DecidableEq H] (φ : Perm H) (x : H) :
    cycleSet φ x = (range (Function.minimalPeriod φ x)).image fun i => (φ ^ i) x := by
  ext y
  rw [mem_cycleSet, mem_image]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    have hpos : 0 < Function.minimalPeriod φ x :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts φ.injective x)
    refine ⟨k % Function.minimalPeriod φ x, mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by simp⟩

/-- The sum of the weights on a cycle, step by step. -/
theorem sum_cycleSet [Fintype H] [DecidableEq H] (φ : Perm H) (g : H → ℤ) (x : H) :
    ∑ z ∈ cycleSet φ x, g z = ∑ i ∈ range (Function.minimalPeriod φ x), g ((φ ^ i) x) := by
  rw [cycleSet_eq_image_range, sum_image]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  simp only [← Equiv.Perm.iterate_eq_pow] at h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- Once around a loop: the cusps that are left after any maximal cancellation are as many as the
absolute sum of the weights on the cycle, an even number. -/
theorem length_reduced_cuspWord [Fintype H] [DecidableEq H]
    (hflip : ∀ z, p (φ z) = if g z = 0 then p z else !p z) (hg : ∀ z, (g z).natAbs ≤ 1) (x : H)
    {l : List Bool}
    (hl : Relation.ReflTransGen CuspWord.Cancels
      (cuspWord g p (List.iterate φ x (Function.minimalPeriod φ x))) l)
    (hr : CuspWord.IsReduced l) :
    l.length = (∑ z ∈ cycleSet φ x, g z).natAbs ∧ Even l.length := by
  obtain ⟨h₁, h₂⟩ := altSum_cuspWord_iterate hflip hg (Function.minimalPeriod φ x) x
  have hx : (φ ^ Function.minimalPeriod φ x) x = x := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_minimalPeriod
  rw [hx] at h₂
  obtain ⟨h₃, h₄⟩ := CuspWord.length_eq_of_reflTransGen hl hr (h₂.1 rfl)
  refine ⟨?_, h₄⟩
  rw [h₃, h₁, sum_cycleSet, Int.natAbs_mul]
  have : (CuspWord.sideValue (p x)).natAbs = 1 := by cases p x <;> rfl
  rw [this, one_mul]

end Virtual.Arrow
