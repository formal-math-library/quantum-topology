/-
Numerals of the small model of one piece of a cut.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The numerals of a model of one piece of a cut

The special cells, components and defect over one piece are polynomial in the tetrahedra and the
complexity of the discs, so the small model is below a tower of height three in these; the numbers
of the discs enter the pieces of its map only, by a fixed power.

## Main results

* `LowDimensionalTopology.Tower.sideModel_numerals`.

This file contains auxiliary lemmas only.
-/

open Diagram

namespace LowDimensionalTopology.Tower

/-- A power of two times a power of a number from ten on is below the triple exponential. -/
theorem two_pow_mul_pow_le {a m Y : ℕ} (ha : a ≤ 600) (hm : m ≤ 66) (hY : 10 ≤ Y) :
    2 ^ a * Y ^ m ≤ iteratedExp 3 Y := by
  have hlin : ∀ z : ℕ, 14 ≤ z → 600 + 66 * z ≤ 2 ^ z := fun z hz => by
    induction z, hz using Nat.le_induction with
    | base => norm_num
    | succ z hz ih => rw [pow_succ]; omega
  have h14 : 14 ≤ 2 ^ Y :=
    le_trans (by norm_num : 14 ≤ 2 ^ 4) (Nat.pow_le_pow_right two_pos (by omega))
  have hYY : Y ≤ 2 ^ Y := Nat.lt_two_pow_self.le
  calc 2 ^ a * Y ^ m ≤ 2 ^ a * (2 ^ Y) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hYY m)
    _ = 2 ^ (a + Y * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ 2 ^ Y := Nat.pow_le_pow_right two_pos (le_trans (by
        have := Nat.mul_le_mul hYY hm
        omega) (hlin _ h14))
    _ = iteratedExp 3 Y := rfl

/-- The numerals of the small model of one piece of a cut: the counts at special cells are those
of the list alone, the numbers enter the flags, so only the pieces. -/
theorem sideModel_numerals {t b c w n S C o s K e : ℕ} (hS : S ≤ 2 ^ 21 * t ^ 2)
    (hC : C ≤ 2 ^ 21 * t ^ 2 + 1)
    (he : e ≤ (C + 2 ^ 21 * t ^ 2) * (c + 2 + 2 ^ 26 * t + 2))
    (ho : o ≤ 2 ^ 79 * t) (hn : n ≤ 64 * (t * w))
    (hs : s ≤ 10000 * (S + e + C + 1)) (hK : K ≤ (n + 2) ^ 60) :
    4 * (o + 6 * s) ≤ iteratedExp 3 (t + b + c + 10) ∧
      (n * s + 1) * (729 * K + 1) ≤ iteratedExp 3 (t + b + c + 10) * (w + 2) ^ 70 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = t + b + c + 10 := ⟨_, rfl⟩
  rw [← hY]
  have ht : t + 1 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hC' : C ≤ 2 ^ 22 * Y ^ 2 := by
    have : t ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY1
    omega
  have hd : e ≤ 2 ^ 50 * Y ^ 4 := by
    refine he.trans ?_
    have h₁ : (C + 2 ^ 21 * t ^ 2) * (c + 2 + 2 ^ 26 * t + 2) ≤
        2 ^ 23 * Y ^ 2 * (2 ^ 27 * Y ^ 2) := by
      have : t ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : Y ≤ Y ^ 2 := Nat.le_self_pow two_ne_zero Y
      exact Nat.mul_le_mul (by omega) (by omega)
    exact h₁.trans_eq (by ring)
  have hs' : s ≤ 2 ^ 70 * Y ^ 4 := by
    have : t ^ 2 ≤ Y ^ 4 := (Nat.pow_le_pow_left (by omega) 2).trans
      (Nat.pow_le_pow_right hY1 (by norm_num))
    have : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY1 (by norm_num)
    have : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY1
    omega
  have hbig : ∀ a m : ℕ, a ≤ 600 → m ≤ 66 → 2 ^ a * Y ^ m ≤ iteratedExp 3 Y := fun a m ha hm =>
    two_pow_mul_pow_le ha hm (by omega)
  constructor
  · refine le_trans ?_ (hbig 83 4 (by norm_num) (by norm_num))
    have : t ≤ Y ^ 4 := (Nat.le_succ t).trans (ht.trans (Nat.le_self_pow (by norm_num) Y))
    omega
  have hn' : n + 2 ≤ 2 ^ 7 * (Y * (w + 2)) := by
    have : t * w ≤ Y * (w + 2) := Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    have : 2 ≤ Y * (w + 2) := le_trans (by norm_num) (Nat.mul_le_mul hY1 (Nat.le_add_left 2 w))
    omega
  have hns : n * s + 1 ≤ 2 ^ 78 * (Y ^ 5 * (w + 2)) := by
    have h₁ : n * s ≤ 2 ^ 7 * (Y * (w + 2)) * (2 ^ 70 * Y ^ 4) := Nat.mul_le_mul (by omega) hs'
    rw [show 2 ^ 7 * (Y * (w + 2)) * (2 ^ 70 * Y ^ 4) = 2 ^ 77 * (Y ^ 5 * (w + 2)) by ring] at h₁
    have : 1 ≤ Y ^ 5 * (w + 2) := Nat.mul_pos (Nat.pow_pos hY1) (Nat.succ_pos _)
    clear hd hs hS hC hC' he hs' ho hK hn hbig
    omega
  have hK' : ∀ X : ℕ, n + 2 ≤ X → 729 * K + 1 ≤ 2 ^ 11 * X ^ 60 := fun X hX => by
    have h₁ : K ≤ X ^ 60 := hK.trans (Nat.pow_le_pow_left hX 60)
    have : 1 ≤ X ^ 60 := Nat.one_le_pow _ _ (by omega)
    clear hd hs hS hC hC' he hs' ho hK
    omega
  have hring : ∀ p q r : ℕ,
      p ^ 78 * (q ^ 5 * r) * (p ^ 11 * (p ^ 7 * (q * r)) ^ 60) = p ^ 509 * q ^ 65 * r ^ 61 :=
    fun p q r => by ring
  refine (Nat.mul_le_mul hns (hK' _ hn')).trans ((hring 2 Y (w + 2)).trans_le ?_)
  exact Nat.mul_le_mul (hbig 509 65 (by norm_num) (by norm_num))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

end LowDimensionalTopology.Tower
