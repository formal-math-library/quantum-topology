/-
The speed of a slab slowed down next to its zeros.
-/
import Canon.Lemmas.Sutured.SlabProfile

/-!
# Slowing the speed next to its zeros

The speed across a slab of width `r` has slope `5/2` at its four zeros, so the slope coordinate has
rates `5/(4 r)` there. Multiplied by the slowing, which is `4 r / 5` next to the zeros and one
where the barrier is small and beyond `±4`, it has rates exactly one there.

## Main definitions

* `Sutured.SlabProfile.slowing`

## Main results

* `Sutured.SlabProfile.slowed_linear`: the rates are `-1` at `-3` and `1`, one at `-1` and `3`.
* `Sutured.SlabProfile.exists_slowed_rate_of_abs_barrier_le`
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Sutured.SlabProfile

/-- `4 r / 5` next to the zeros of the speed, one away from them. -/
def slowing (r τ : ℝ) : ℝ :=
  1 - (1 - 4 * r / 5) * smoothTransition (2 - ((τ ^ 2 - 1) * (τ ^ 2 - 9)) ^ 2)

theorem contDiff_slowing (r : ℝ) : ContDiff ℝ ∞ (slowing r) :=
  contDiff_const.sub (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub ((((contDiff_id.pow 2).sub contDiff_const).mul
      ((contDiff_id.pow 2).sub contDiff_const)).pow 2))))

variable {r τ : ℝ}

theorem slowing_pos (hr : 0 < r) : 0 < slowing r τ := by
  have h0 := smoothTransition.nonneg (2 - ((τ ^ 2 - 1) * (τ ^ 2 - 9)) ^ 2)
  have h1 := smoothTransition.le_one (2 - ((τ ^ 2 - 1) * (τ ^ 2 - 9)) ^ 2)
  rw [slowing]
  nlinarith [mul_nonneg hr.le h0]

theorem slowing_eq_one (h : 2 ≤ ((τ ^ 2 - 1) * (τ ^ 2 - 9)) ^ 2) : slowing r τ = 1 := by
  rw [slowing, smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem slowing_of_four_le (h : 4 ≤ |τ|) : slowing r τ = 1 := by
  have h2 : 16 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
  refine slowing_eq_one ?_
  nlinarith [mul_le_mul (show (15 : ℝ) ≤ τ ^ 2 - 1 by linarith)
    (show (7 : ℝ) ≤ τ ^ 2 - 9 by linarith) (by norm_num) (by linarith)]

/-- Where the speed is slowed the barrier is not small. -/
theorem slowing_of_abs_barrier_lt (h : |barrier τ| < 1) : slowing r τ = 1 := by
  refine slowing_eq_one (not_lt.1 fun hq => ?_)
  obtain ⟨hq0, hq1⟩ := abs_lt.1 (show |(τ ^ 2 - 1) * (τ ^ 2 - 9)| < 2 from
    abs_lt_of_sq_lt_sq (by linarith) (by norm_num))
  have hA : τ ^ 2 < 47 / 5 := by
    by_contra hle
    nlinarith [not_lt.1 hle]
  have hB : 7 / 10 < τ ^ 2 := by
    by_contra hle
    nlinarith [not_lt.1 hle, sq_nonneg τ]
  have habs : |τ| ≤ 31 / 10 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have h08 : 4 / 5 ≤ |τ| := by nlinarith [sq_abs τ, abs_nonneg τ]
  have hw : 1 ≤ |wave τ| := by
    have e : wave τ = τ * ((τ ^ 2) ^ 2 / 5 - 10 / 3 * τ ^ 2 + 9) := by unfold wave; ring
    rw [e, abs_mul]
    have h2 : 2 ≤ |(τ ^ 2) ^ 2 / 5 - 10 / 3 * τ ^ 2 + 9| := by
      rcases le_or_gt (τ ^ 2) (8 / 5) with hlo | hlo
      · exact le_abs.2 (Or.inl (by nlinarith))
      · have h7 : 8 < τ ^ 2 := by
          by_contra hle
          nlinarith [not_lt.1 hle]
        exact le_abs.2 (Or.inr (by nlinarith))
    nlinarith [mul_le_mul h08 h2 (by norm_num) (abs_nonneg τ)]
  rw [barrier_of_abs_le habs] at h
  linarith

/-- The slowed speed over twice the width is linear next to its zeros, with rates `-1` at `-3`
and `1` and one at `-1` and `3`. -/
theorem slowed_linear (hr : r ≠ 0) :
    (|τ + 3| ≤ 1 / 100 → speed τ * slowing r τ / (2 * r) = -(τ + 3)) ∧
    (|τ + 1| ≤ 1 / 100 → speed τ * slowing r τ / (2 * r) = τ + 1) ∧
    (|τ - 1| ≤ 1 / 100 → speed τ * slowing r τ / (2 * r) = -(τ - 1)) ∧
    (|τ - 3| ≤ 1 / 100 → speed τ * slowing r τ / (2 * r) = τ - 3) := by
  have key : |(τ ^ 2 - 1) * (τ ^ 2 - 9)| ≤ 1 → slowing r τ = 4 * r / 5 := fun hq => by
    have h1 : ((τ ^ 2 - 1) * (τ ^ 2 - 9)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hq
    rw [slowing, smoothTransition.one_of_one_le (by linarith)]
    ring
  have low : |τ ^ 2 - 1| ≤ 3 / 100 → slowing r τ = 4 * r / 5 := fun h => key (by
    rw [abs_mul]
    refine (mul_le_mul h (show |τ ^ 2 - 9| ≤ 9 from ?_) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
    obtain ⟨h0, h1⟩ := abs_le.1 h
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have high : |τ ^ 2 - 9| ≤ 7 / 100 → slowing r τ = 4 * r / 5 := fun h => key (by
    rw [abs_mul]
    refine (mul_le_mul (show |τ ^ 2 - 1| ≤ 9 from ?_) h (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
    obtain ⟨h0, h1⟩ := abs_le.1 h
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨s3, s1, t1, t3⟩ := speed_linear (τ := τ)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    obtain ⟨h0, h1⟩ := abs_le.1 h
  · rw [high (abs_le.2 ⟨by nlinarith, by nlinarith⟩), s3 (h.trans (by norm_num))]
    field_simp; ring
  · rw [low (abs_le.2 ⟨by nlinarith, by nlinarith⟩), s1 (h.trans (by norm_num))]
    field_simp; ring
  · rw [low (abs_le.2 ⟨by nlinarith, by nlinarith⟩), t1 (h.trans (by norm_num))]
    field_simp; ring
  · rw [high (abs_le.2 ⟨by nlinarith, by nlinarith⟩), t3 (h.trans (by norm_num))]
    field_simp; ring

/-- The barrier does not decrease along the slowed speed. -/
theorem deriv_barrier_mul_slowed_nonneg (hr : 0 < r) :
    0 ≤ deriv barrier τ * (speed τ * slowing r τ) := by
  rw [← mul_assoc]
  exact mul_nonneg (deriv_barrier_mul_speed_nonneg τ) (slowing_pos hr).le

/-- Where the barrier is small it increases along the slowed speed at a rate bounded below,
whatever the width. -/
theorem exists_slowed_rate_of_abs_barrier_le :
    ∃ δ > 0, ∀ r, ∀ τ ∈ Icc (-4 : ℝ) 4, |barrier τ| < δ →
      δ ≤ deriv barrier τ * (speed τ * slowing r τ) := by
  obtain ⟨δ, hδ, h⟩ := exists_rate_of_abs_barrier_le
  refine ⟨min δ 1, lt_min hδ one_pos, fun r τ hτ hb => ?_⟩
  rw [slowing_of_abs_barrier_lt (lt_of_lt_of_le hb (min_le_right _ _)), mul_one]
  exact (min_le_left _ _).trans (h τ hτ (lt_of_lt_of_le hb (min_le_left _ _)))

end Sutured.SlabProfile
