import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# From commutators with the Cartan modes to exchange relations

If the modes `a r` commute with the modes of a current `x` up to a shift with coefficient
`t ^ r - t ^ (-r)`, then the exponential series `E` of `∑ a r / r u ^ r` and the current satisfy
the exchange relation `E (m + 1) x n - t E m x (n + 1) = x n E (m + 1) - t⁻¹ x (n + 1) E m`.
-/

open Finset

namespace QuantumAffine

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The coefficientwise exchange relation between an exponential series and a current. -/
theorem exchange_of_commutator {t : K} (ht : t ≠ 0) (a E : ℕ → A) (x : ℤ → A) (h0 : E 0 = 1)
    (hE : ∀ m, ((m + 1 : ℕ) : K) • E (m + 1) = ∑ r ∈ range (m + 1), a (r + 1) * E (m - r))
    (hx : ∀ (r : ℕ) (n : ℤ),
      a (r + 1) * x n - x n * a (r + 1) = (t ^ (r + 1) - t⁻¹ ^ (r + 1)) • x (n + (r + 1)))
    (m : ℕ) (n : ℤ) :
    E (m + 1) * x n - t • (E m * x (n + 1)) = x n * E (m + 1) - t⁻¹ • (x (n + 1) * E m) := by
  suffices h : ∀ j n, E j * x n =
      x n * E j + ∑ i ∈ range j, (t ^ (i + 1) - t⁻¹ * t ^ i) • (x (n + (i + 1)) * E (j - 1 - i)) by
    have h' := h m (n + 1)
    rw [h (m + 1) n, h', sum_range_succ', smul_add, smul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_zero, zero_add, pow_zero, pow_one,
      mul_one]
    rw [Finset.sum_congr rfl fun i _ => show
        (t ^ (i + 1 + 1) - t⁻¹ * t ^ (i + 1)) • (x (n + (((i + 1 : ℕ) : ℤ) + 1)) * E (m - (i + 1))) =
          t • ((t ^ (i + 1) - t⁻¹ * t ^ i) • (x (n + 1 + ((i : ℤ) + 1)) * E (m - 1 - i))) by
      rw [smul_smul, Nat.sub_sub, Nat.add_comm i 1,
        show n + (((1 + i : ℕ) : ℤ) + 1) = n + 1 + ((i : ℤ) + 1) by push_cast; ring]
      congr 1
      ring]
    module
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro n
  rcases j with - | j
  · simp [h0]
  have hj : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr j.succ_ne_zero
  refine smul_right_injective A hj ?_
  beta_reduce
  rw [← smul_mul_assoc, hE, sum_mul, smul_add, ← mul_smul_comm, hE, mul_sum]
  -- move every `a` to the left of the current and use the closed form below `j + 1`
  have hmove : ∀ r ∈ range (j + 1), a (r + 1) * E (j - r) * x n =
      x n * (a (r + 1) * E (j - r)) +
        (t ^ (r + 1) - t⁻¹ ^ (r + 1)) • (x (n + (r + 1)) * E (j - r)) +
        ∑ i ∈ range (j - r), (t ^ (i + 1) - t⁻¹ * t ^ i) •
          (x (n + (i + 1)) * (a (r + 1) * E (j - r - 1 - i))) +
        ∑ i ∈ range (j - r), ((t ^ (i + 1) - t⁻¹ * t ^ i) * (t ^ (r + 1) - t⁻¹ ^ (r + 1))) •
          (x (n + ((r + i + 1 : ℕ) + 1)) * E (j - r - 1 - i)) := by
    intro r hr
    have hax : ∀ (k : ℤ) (b : A), a (r + 1) * (x k * b) =
        x k * (a (r + 1) * b) + (t ^ (r + 1) - t⁻¹ ^ (r + 1)) • (x (k + (r + 1)) * b) := by
      intro k b
      rw [← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← add_mul, ← hx, add_sub_cancel]
    rw [mul_assoc, ih (j - r) (by omega) n, mul_add, hax, mul_sum, add_assoc (_ + _),
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, hax, smul_add, smul_smul,
      show n + ((i : ℤ) + 1) + ((r : ℤ) + 1) = n + (((r + i + 1 : ℕ) : ℤ) + 1) by
        push_cast; ring]
  rw [sum_congr rfl hmove, sum_add_distrib, sum_add_distrib, sum_add_distrib, add_assoc,
    add_assoc]
  congr 1
  rw [smul_sum]
  -- the middle sum is the exponential recursion one step down
  have hrec : ∑ r ∈ range (j + 1), ∑ i ∈ range (j - r), (t ^ (i + 1) - t⁻¹ * t ^ i) •
        (x (n + (i + 1)) * (a (r + 1) * E (j - r - 1 - i))) =
      ∑ i ∈ range (j + 1), ((t ^ (i + 1) - t⁻¹ * t ^ i) * ((j - i : ℕ) : K)) •
        (x (n + (i + 1)) * E (j - i)) := by
    rw [sum_comm' (t' := range (j + 1)) (s' := fun i => range (j - i))
      (fun r i => by simp only [mem_range]; omega)]
    refine sum_congr rfl fun i hi => ?_
    rw [← smul_sum, ← mul_sum, mul_smul]
    rcases Nat.eq_zero_or_pos (j - i) with h | h
    · simp [h]
    · obtain ⟨l, hl⟩ : ∃ l, j - i = l + 1 := ⟨j - i - 1, by omega⟩
      rw [hl, ← mul_smul_comm ((l + 1 : ℕ) : K), hE]
      congr 2
      refine sum_congr rfl fun r hr => ?_
      rw [show j - r - 1 - i = l - r by simp only [mem_range] at hr; omega]
  -- the last sum collapses by the convolution of the two geometric coefficient sequences
  have hconv : ∑ r ∈ range (j + 1), ∑ i ∈ range (j - r),
        ((t ^ (i + 1) - t⁻¹ * t ^ i) * (t ^ (r + 1) - t⁻¹ ^ (r + 1))) •
          (x (n + ((r + i + 1 : ℕ) + 1)) * E (j - r - 1 - i)) =
      ∑ s ∈ range j, (((s + 2 : ℕ) : K) * (t ^ (s + 2) - t⁻¹ * t ^ (s + 1)) -
          (t ^ (s + 2) - t⁻¹ ^ (s + 2))) •
        (x (n + ((s + 1 : ℕ) + 1)) * E (j - 1 - s)) := by
    have hcoef : ∀ s : ℕ, ∑ r ∈ range (s + 1),
        (t ^ (s - r + 1) - t⁻¹ * t ^ (s - r)) * (t ^ (r + 1) - t⁻¹ ^ (r + 1)) =
          ((s + 2 : ℕ) : K) * (t ^ (s + 2) - t⁻¹ * t ^ (s + 1)) -
            (t ^ (s + 2) - t⁻¹ ^ (s + 2)) := by
      intro s
      induction s with
      | zero =>
        simp only [zero_add, sum_range_one, Nat.sub_zero, pow_zero, pow_one, Nat.cast_ofNat]
        field_simp
        ring
      | succ s ihs =>
        rw [sum_range_succ, sum_congr rfl fun r hr => show
          (t ^ (s + 1 - r + 1) - t⁻¹ * t ^ (s + 1 - r)) * (t ^ (r + 1) - t⁻¹ ^ (r + 1)) =
            t * ((t ^ (s - r + 1) - t⁻¹ * t ^ (s - r)) * (t ^ (r + 1) - t⁻¹ ^ (r + 1))) by
          rw [show s + 1 - r = s - r + 1 by simp only [mem_range] at hr; omega]; ring,
          ← mul_sum, ihs, Nat.sub_self]
        push_cast
        simp only [inv_pow]
        field_simp
        ring
    rw [sum_comm' (t' := range j) (s' := fun i => range (j - i))
      (fun r i => by simp only [mem_range]; omega)]
    rw [sum_congr rfl fun i _ => show ∑ r ∈ range (j - i),
        ((t ^ (i + 1) - t⁻¹ * t ^ i) * (t ^ (r + 1) - t⁻¹ ^ (r + 1))) •
          (x (n + ((r + i + 1 : ℕ) + 1)) * E (j - r - 1 - i)) = ∑ s ∈ Ico i j,
        ((t ^ (i + 1) - t⁻¹ * t ^ i) * (t ^ (s - i + 1) - t⁻¹ ^ (s - i + 1))) •
          (x (n + ((s - i + i + 1 : ℕ) + 1)) * E (j - (s - i) - 1 - i)) by
      rw [sum_Ico_eq_sum_range]
      exact sum_congr rfl fun r _ => by rw [Nat.add_sub_cancel_left]]
    rw [sum_comm' (t' := range j) (s' := fun s => range (s + 1))
      (fun i s => by simp only [mem_range, mem_Ico]; omega)]
    refine sum_congr rfl fun s _ => ?_
    rw [← hcoef, ← sum_range_reflect, sum_smul]
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_range] at hr
    rw [show s - (s + 1 - 1 - r) + (s + 1 - 1 - r) + 1 = s + 1 by omega,
      show j - (s - (s + 1 - 1 - r)) - 1 - (s + 1 - 1 - r) = j - 1 - s by omega,
      show s + 1 - 1 - r = s - r by omega, show s - (s - r) = r by omega]
  rw [hrec, hconv, sum_range_succ', sum_range_succ', sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_add, Nat.sub_zero, pow_zero, pow_one,
    mul_one, smul_smul]
  rw [add_add_add_comm, ← add_assoc, ← add_assoc]
  simp only [← sum_add_distrib, ← add_smul]
  rw [add_assoc (∑ _ ∈ _, _), ← add_smul, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    simp only [mem_range] at hs
    rw [show j - 1 - s = j - (s + 1) by omega, ← add_smul]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · congr 1
    push_cast
    ring

end QuantumAffine
