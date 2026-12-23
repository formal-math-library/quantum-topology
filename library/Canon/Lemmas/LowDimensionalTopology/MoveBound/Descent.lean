/-
A descent along a weight that drops by a fixed proportion.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Geometric descent

A relation `R m a b` says that `a` leads to `b` within cost `m`.  If above a threshold the weight
can be lowered by the factor `1 - 1 / (q + 1)` or to the threshold within cost `C`, then from
weight `2 ^ L` the threshold is reached within cost `C * ((q + 1) * L + 1)`.

## Main results

* `LowDimensionalTopology.two_mul_pow_le`: `q` lowerings halve.
* `LowDimensionalTopology.exists_le_threshold`: the descent to the threshold.
-/

namespace LowDimensionalTopology

/-- The factor `1 - 1 / (q + 1)` taken `q + 1` times is at most a half. -/
theorem two_mul_pow_le (q : ℕ) : 2 * q ^ (q + 1) ≤ (q + 1) ^ (q + 1) := by
  have h : ∀ k, q ^ k * (q + k) ≤ q * (q + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc q ^ (k + 1) * (q + (k + 1)) ≤ q ^ k * (q + k) * (q + 1) := by
            rw [pow_succ]; nlinarith [Nat.zero_le (q ^ k * k)]
        _ ≤ q * (q + 1) ^ k * (q + 1) := Nat.mul_le_mul_right _ ih
        _ = q * (q + 1) ^ (k + 1) := by rw [pow_succ]; ring
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (2 * q ^ (q + 1)) ≤ q ^ (q + 1) * (q + (q + 1)) := by
          nlinarith [Nat.zero_le (q ^ (q + 1))]
      _ ≤ q * (q + 1) ^ (q + 1) := h (q + 1)

variable {α : Type*} {R : ℕ → α → α → Prop}
  (hrefl : ∀ a, R 0 a a) (hmono : ∀ {m m' a b}, m ≤ m' → R m a b → R m' a b)
  (htrans : ∀ {m m' a b c}, R m a b → R m' b c → R (m + m') a c)

include hrefl hmono htrans in
/-- Lowering the weight by the factor `1 - 1 / (q + 1)` reaches the threshold from weight `2 ^ L`
within `(q + 1) L` lowerings. -/
theorem exists_le_threshold {C q T : ℕ} {Good : α → Prop} {w : α → ℕ}
    (hstep : ∀ a, Good a → T < w a →
      ∃ b, R C a b ∧ Good b ∧ ((q + 1) * w b ≤ q * w a ∨ w b ≤ T)) :
    ∀ (L : ℕ) a, Good a → w a ≤ 2 ^ L →
      ∃ b, R (C * ((q + 1) * L + 1)) a b ∧ Good b ∧ w b ≤ T := by
  have hmany : ∀ (j : ℕ) a, Good a → ∃ b, R (C * j) a b ∧ Good b ∧
      (w b ≤ T ∨ (q + 1) ^ j * w b ≤ q ^ j * w a) := by
    intro j
    induction j with
    | zero => exact fun a ha => ⟨a, hmono (Nat.zero_le _) (hrefl a), ha, Or.inr (by simp)⟩
    | succ j ih =>
      intro a ha
      obtain ⟨b, hb, hGb, hw⟩ := ih a ha
      by_cases hT : w b ≤ T
      · exact ⟨b, hmono (Nat.mul_le_mul_left C j.le_succ) hb, hGb, Or.inl hT⟩
      obtain ⟨c, hc, hGc, hwc | hwc⟩ := hstep b hGb (not_le.1 hT)
      swap
      · exact ⟨c, hmono (by rw [Nat.mul_succ]) (htrans hb hc), hGc, Or.inl hwc⟩
      refine ⟨c, hmono (by rw [Nat.mul_succ]) (htrans hb hc), hGc, Or.inr ?_⟩
      calc (q + 1) ^ (j + 1) * w c = (q + 1) ^ j * ((q + 1) * w c) := by rw [pow_succ]; ring
        _ ≤ (q + 1) ^ j * (q * w b) := Nat.mul_le_mul_left _ hwc
        _ = q * ((q + 1) ^ j * w b) := by ring
        _ ≤ q * (q ^ j * w a) := Nat.mul_le_mul_left _ (hw.resolve_left hT)
        _ = q ^ (j + 1) * w a := by rw [pow_succ]; ring
  intro L
  induction L with
  | zero =>
    intro a ha hw
    by_cases hT : w a ≤ T
    · exact ⟨a, hmono (Nat.zero_le _) (hrefl a), ha, hT⟩
    obtain ⟨b, hb, hGb, hwb | hwb⟩ := hstep a ha (not_le.1 hT)
    swap
    · exact ⟨b, hmono (by simp) hb, hGb, hwb⟩
    refine ⟨b, hmono (by simp) hb, hGb, ?_⟩
    rw [pow_zero] at hw
    have h := (hwb.trans (Nat.mul_le_mul_left q hw)).trans_lt (by omega : q * 1 < (q + 1) * 1)
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  | succ L ih =>
    intro a ha hw
    obtain ⟨b, hb, hGb, hwb⟩ := hmany (q + 1) a ha
    rcases hwb with hT | hwb
    · refine ⟨b, hmono (Nat.mul_le_mul_left C ?_) hb, hGb, hT⟩
      nlinarith [Nat.zero_le ((q + 1) * L)]
    have hhalf : w b ≤ 2 ^ L := by
      have h2 := Nat.mul_le_mul (two_mul_pow_le q) (le_refl (w b))
      have hpow : 0 < (q + 1) ^ (q + 1) := Nat.pow_pos q.succ_pos
      refine Nat.le_of_mul_le_mul_left ?_ hpow
      have h3 : 2 * ((q + 1) ^ (q + 1) * w b) ≤ 2 * ((q + 1) ^ (q + 1) * 2 ^ L) :=
        calc 2 * ((q + 1) ^ (q + 1) * w b) ≤ 2 * (q ^ (q + 1) * w a) :=
              Nat.mul_le_mul_left 2 hwb
          _ ≤ 2 * (q ^ (q + 1) * 2 ^ (L + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hw)
          _ = 2 * q ^ (q + 1) * (2 * 2 ^ L) := by rw [pow_succ]; ring
          _ ≤ (q + 1) ^ (q + 1) * (2 * 2 ^ L) := Nat.mul_le_mul_right _ (two_mul_pow_le q)
          _ = 2 * ((q + 1) ^ (q + 1) * 2 ^ L) := by ring
      exact Nat.le_of_mul_le_mul_left h3 two_pos
    obtain ⟨c, hc, hGc, hTc⟩ := ih b hGb hhalf
    refine ⟨c, hmono ?_ (htrans hb hc), hGc, hTc⟩
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left C (by ring_nf; omega)

end LowDimensionalTopology
