/-
Exchanging two successive levels of a rim.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Exchanging two successive levels of a rim

Starts and stops at a level move to the next one and those of the next one move back.  This is a
rim again when no vertex starts at one of the two levels and stops at the other.

## Main definitions

* `LowDimensionalTopology.Matching.shiftLevel`: the lifted level after the exchange.
* `LowDimensionalTopology.Matching.Rim.Apart`: no vertex has its ends at both levels.
* `LowDimensionalTopology.Matching.Rim.swapLevels`: the rim after the exchange.
-/

namespace LowDimensionalTopology.Matching

open Equiv

variable {n : ℕ}

/-- The lifted level after exchanging the levels `k` and `k + 1`. -/
def shiftLevel (k : ZMod n) (l : ℤ) : ℤ :=
  if (l : ZMod n) = k then l + 1 else if (l : ZMod n) = k + 1 then l - 1 else l

/-- The exchange swaps the two levels. -/
theorem shiftLevel_cast (k : ZMod n) (l : ℤ) :
    (shiftLevel k l : ZMod n) = Equiv.swap k (k + 1) (l : ZMod n) := by
  unfold shiftLevel
  split_ifs with h₁ h₂
  · rw [h₁, swap_apply_left]; push_cast [h₁]; rfl
  · rw [h₂, swap_apply_right]; push_cast [h₂]; ring
  · rw [swap_apply_of_ne_of_ne h₁ h₂]

/-- The exchange undoes itself. -/
theorem shiftLevel_shiftLevel (k : ZMod n) (hk : k + 1 ≠ k) (l : ℤ) :
    shiftLevel k (shiftLevel k l) = l := by
  by_cases h₁ : (l : ZMod n) = k
  · have e : shiftLevel k l = l + 1 := if_pos h₁
    have e₁ : ((l + 1 : ℤ) : ZMod n) = k + 1 := by rw [Int.cast_add, h₁, Int.cast_one]
    rw [e, shiftLevel, if_neg (e₁.trans_ne hk), if_pos e₁, add_sub_cancel_right]
  · by_cases h₂ : (l : ZMod n) = k + 1
    · have e : shiftLevel k l = l - 1 := by rw [shiftLevel, if_neg h₁, if_pos h₂]
      have e₁ : ((l - 1 : ℤ) : ZMod n) = k := by
        rw [Int.cast_sub, h₂, Int.cast_one, add_sub_cancel_right]
      rw [e, shiftLevel, if_pos e₁, sub_add_cancel]
    · have e : shiftLevel k l = l := by rw [shiftLevel, if_neg h₁, if_neg h₂]
      rw [e, e]

/-- Away from the two levels the exchange keeps the order. -/
theorem shiftLevel_le_iff {k j : ZMod n} (hj : j ≠ k) (hj' : j ≠ k + 1) {l : ℤ}
    (hl : (l : ZMod n) = j) (x : ℤ) :
    (shiftLevel k x ≤ l ↔ x ≤ l) ∧ (l ≤ shiftLevel k x ↔ l ≤ x) ∧
      (l = shiftLevel k x ↔ l = x) := by
  have a₁ : (x : ZMod n) = k → l ≠ x ∧ l ≠ x + 1 := fun a => by
    constructor <;> intro e <;> subst e
    · exact hj (hl.symm.trans a)
    · exact hj' (by rw [← hl, Int.cast_add, a, Int.cast_one])
  have a₂ : (x : ZMod n) = k + 1 → l ≠ x ∧ l ≠ x - 1 := fun a => by
    constructor <;> intro e <;> subst e
    · exact hj' (hl.symm.trans a)
    · exact hj (by rw [← hl, Int.cast_sub, a, Int.cast_one]; ring)
  unfold shiftLevel
  split_ifs with h₁ h₂
  · have := a₁ h₁; omega
  · have := a₂ h₂; omega
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

namespace Rim

variable (R : Rim n)

include R in
/-- A rim has at least two levels. -/
theorem add_one_ne [NeZero n] (k : ZMod n) : k + 1 ≠ k := by
  have : Fact (1 < n) := ⟨by
    have := R.loMate_ne ⟨0, NeZero.pos n⟩
    by_contra hlt
    exact this (Fin.ext (by omega))⟩
  simp

/-- No vertex starts at one of the levels `k`, `k + 1` and stops at the other. -/
def Apart (k : ZMod n) : Prop :=
  ∀ s, ¬ ((R.lo s : ZMod n) = k ∧ (R.hi s : ZMod n) = k + 1) ∧
    ¬ ((R.lo s : ZMod n) = k + 1 ∧ (R.hi s : ZMod n) = k)

/-- The rim with two successive levels exchanged. -/
def swapLevels (k : ZMod n) (h : R.Apart k) : Rim n where
  lo s := shiftLevel k (R.lo s)
  hi s := shiftLevel k (R.hi s)
  desc := R.desc
  loMate := R.loMate
  hiMate := R.hiMate
  lo_lt_hi s := by
    obtain ⟨h₁, h₂⟩ := h s
    have := R.lo_lt_hi s
    by_cases e : R.hi s = R.lo s + 1
    · have ec : (R.hi s : ZMod n) = (R.lo s : ZMod n) + 1 := by rw [e]; push_cast; rfl
      have a₁ : (R.lo s : ZMod n) ≠ k := fun a => h₁ ⟨a, by rw [ec, a]⟩
      have b₁ : (R.hi s : ZMod n) ≠ k + 1 := fun b => a₁ (by simpa [ec] using b)
      have a₂ : (R.lo s : ZMod n) = k + 1 → (R.hi s : ZMod n) ≠ k := fun a b => h₂ ⟨a, b⟩
      unfold shiftLevel
      rw [if_neg a₁]
      by_cases a : (R.lo s : ZMod n) = k + 1
      · rw [if_pos a, if_neg (a₂ a), if_neg b₁]; omega
      · rw [if_neg a]; split <;> omega
    · by_cases e₂ : R.hi s = R.lo s + 2
      · have ec : (R.hi s : ZMod n) = (R.lo s : ZMod n) + 2 := by rw [e₂]; push_cast; rfl
        unfold shiftLevel
        split_ifs with a b c d <;> first
          | omega
          | (exact absurd ⟨a, ‹_›⟩ h₁)
      · unfold shiftLevel; split_ifs <;> omega
  loMate_loMate := R.loMate_loMate
  loMate_ne := R.loMate_ne
  hiMate_hiMate := R.hiMate_hiMate
  hiMate_ne := R.hiMate_ne
  lo_loMate s := by rw [shiftLevel_cast, shiftLevel_cast, R.lo_loMate]
  hi_hiMate s := by rw [shiftLevel_cast, shiftLevel_cast, R.hi_hiMate]
  eq_or_eq_of_lo s t e := R.eq_or_eq_of_lo s t
    ((Equiv.swap k (k + 1)).injective (by rwa [shiftLevel_cast, shiftLevel_cast] at e))
  eq_or_eq_of_hi s t e := R.eq_or_eq_of_hi s t
    ((Equiv.swap k (k + 1)).injective (by rwa [shiftLevel_cast, shiftLevel_cast] at e))
  lo_ne_hi s t e := R.lo_ne_hi s t
    ((Equiv.swap k (k + 1)).injective (by rwa [shiftLevel_cast, shiftLevel_cast] at e))

variable {R} {k : ZMod n} (h : R.Apart k)

/-- The exchange keeps every vertex within one turn. -/
theorem hi_lt_swapLevels (hN : ∀ s, R.hi s < R.lo s + n) (s : Fin n) :
    (R.swapLevels k h).hi s < (R.swapLevels k h).lo s + n := by
  obtain ⟨h₁, h₂⟩ := h s
  have := hN s
  have := R.lo_lt_hi s
  show shiftLevel k (R.hi s) < shiftLevel k (R.lo s) + n
  by_cases e : R.hi s + 1 = R.lo s + n
  · have ec : (R.hi s : ZMod n) + 1 = R.lo s := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) e
      push_cast at this
      simpa using this
    have b₁ : (R.hi s : ZMod n) ≠ k := fun b => h₂ ⟨by rw [← ec, b], b⟩
    have a₁ : (R.lo s : ZMod n) ≠ k + 1 := fun a => b₁ (by simpa [← ec] using a)
    unfold shiftLevel
    rw [if_neg b₁, if_neg a₁]
    split_ifs with a b <;> omega
  · by_cases e₂ : R.hi s + 2 = R.lo s + n
    · unfold shiftLevel
      split_ifs with a b c d <;> first
        | omega
        | (exact absurd ⟨‹_›, a⟩ h₂)
    · unfold shiftLevel; split_ifs <;> omega

end Rim

end LowDimensionalTopology.Matching
