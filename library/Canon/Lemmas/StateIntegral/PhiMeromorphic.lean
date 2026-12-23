import Canon.Lemmas.StateIntegral.PhiFunctionalEquation
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Faddeev's quantum dilogarithm as a meromorphic function

The value of `Complex.faddeevPhi` outside the strip does not depend on the number of shifts used to
return to the strip, so it is the meromorphic continuation from the strip.

## Main results

* `StateIntegral.meromorphicAt_faddeevPhi`
* `StateIntegral.faddeevPhi_sub_half`
-/

open Filter Topology Complex
open scoped Real

noncomputable section

namespace StateIntegral

variable {b : ℝ} {z : ℂ} {n m : ℕ}

/-- The shift `β = min (b, b⁻¹)`. -/
def phiStep (b : ℝ) : ℝ :=
  min b b⁻¹

/-- The step of the continuation is positive. -/
theorem phiStep_pos (hb : 0 < b) : 0 < phiStep b :=
  lt_min hb (inv_pos.2 hb)

/-- The step is at most half the height of the strip. -/
theorem phiStep_le (b : ℝ) : phiStep b ≤ (b + b⁻¹) / 2 := by
  linarith [min_le_left b b⁻¹, min_le_right b b⁻¹, show phiStep b = min b b⁻¹ from rfl]

/-- The value obtained by `n` downward shifts. -/
def phiUpper (b : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  exp (phiLog b (z - n * phiStep b * I)) / ∏ j ∈ Finset.range n,
    (1 + exp (2 * π * phiStep b * (z - (j + 1 / 2) * phiStep b * I)))

/-- The value obtained by `n` upward shifts. -/
def phiLower (b : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  exp (phiLog b (z + n * phiStep b * I)) * ∏ j ∈ Finset.range n,
    (1 + exp (2 * π * phiStep b * (z + (j + 1 / 2) * phiStep b * I)))

/-- Faddeev's function is the integral formula in the strip and the shifted values outside it. -/
theorem faddeevPhi_cases (hb : 0 < b) (z : ℂ) :
    faddeevPhi b z =
      if |z.im| < (b + b⁻¹) / 2 then exp (phiLog b z)
      else if 0 < z.im then phiUpper b ⌊|z.im| / phiStep b⌋₊ z
      else phiLower b ⌊|z.im| / phiStep b⌋₊ z := by
  simp only [faddeevPhi, abs_of_pos hb, hb, true_and, if_true, phiUpper, phiLower, phiLog, phiKernel, phiStep]

/-- The functional equation in the step `β`, inside the strip. -/
theorem exp_phiLog_step (hb : 0 < b) {u : ℂ}
    (h1 : |(u - phiStep b / 2 * I).im| < (b + b⁻¹) / 2)
    (h2 : |(u + phiStep b / 2 * I).im| < (b + b⁻¹) / 2) :
    exp (phiLog b (u - phiStep b / 2 * I)) =
        (1 + exp (2 * π * phiStep b * u)) * exp (phiLog b (u + phiStep b / 2 * I)) ∧
      1 + exp (2 * π * phiStep b * u) ≠ 0 := by
  have key : ∀ a : ℝ, 0 < a → phiLog a = phiLog b →
      |(u - a / 2 * I).im| < (a + a⁻¹) / 2 → |(u + a / 2 * I).im| < (a + a⁻¹) / 2 →
      exp (phiLog b (u - a / 2 * I)) =
          (1 + exp (2 * π * a * u)) * exp (phiLog b (u + a / 2 * I)) ∧
        1 + exp (2 * π * a * u) ≠ 0 := by
    intro a ha he h1 h2
    have hu : |u.im| < a⁻¹ / 2 := by
      simp [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    refine ⟨he ▸ exp_phiLog_sub_half ha hu, one_add_exp_ne_zero ?_⟩
    rw [abs_mul, abs_of_pos ha]
    calc a * |u.im| < a * (a⁻¹ / 2) := mul_lt_mul_of_pos_left hu ha
      _ = 1 / 2 := by field_simp
  unfold phiStep at *
  rcases min_choice b b⁻¹ with h | h <;> rw [h] at h1 h2 ⊢
  · exact key b hb rfl h1 h2
  · exact key b⁻¹ (inv_pos.2 hb) (phiLog_inv b) (by rwa [inv_inv, add_comm b⁻¹])
      (by rwa [inv_inv, add_comm b⁻¹])

/-- Shifting down by steps lowers the imaginary part. -/
theorem im_sub_natCast_mul (b : ℝ) (n : ℕ) (z : ℂ) :
    (z - n * phiStep b * I).im = z.im - n * phiStep b := by
  simp

/-- Shifting up by steps raises the imaginary part. -/
theorem im_add_natCast_mul (b : ℝ) (n : ℕ) (z : ℂ) :
    (z + n * phiStep b * I).im = z.im + n * phiStep b := by
  simp

/-- One more downward shift does not change the value when both shifts end in the strip. -/
theorem phiUpper_succ (hb : 0 < b) (h1 : |z.im - n * phiStep b| < (b + b⁻¹) / 2)
    (h2 : |z.im - (n + 1 : ℕ) * phiStep b| < (b + b⁻¹) / 2) :
    phiUpper b (n + 1) z = phiUpper b n z := by
  set u : ℂ := z - (n + 1 / 2) * phiStep b * I with hu
  have hm : z - ((n + 1 : ℕ) : ℂ) * phiStep b * I = u - phiStep b / 2 * I := by
    rw [hu]; push_cast; ring
  have hp : z - (n : ℂ) * phiStep b * I = u + phiStep b / 2 * I := by rw [hu]; ring
  obtain ⟨he, hne⟩ := exp_phiLog_step hb (u := u) (by rwa [← hm, im_sub_natCast_mul])
    (by rwa [← hp, im_sub_natCast_mul])
  rw [phiUpper, phiUpper, Finset.prod_range_succ, hm, hp, he, ← hu, mul_comm _ (1 + exp _),
    mul_div_mul_left _ _ hne]

/-- One more upward shift does not change the value when both shifts end in the strip. -/
theorem phiLower_succ (hb : 0 < b) (h1 : |z.im + n * phiStep b| < (b + b⁻¹) / 2)
    (h2 : |z.im + (n + 1 : ℕ) * phiStep b| < (b + b⁻¹) / 2) :
    phiLower b (n + 1) z = phiLower b n z := by
  set u : ℂ := z + (n + 1 / 2) * phiStep b * I with hu
  have hm : z + ((n + 1 : ℕ) : ℂ) * phiStep b * I = u + phiStep b / 2 * I := by
    rw [hu]; push_cast; ring
  have hp : z + (n : ℂ) * phiStep b * I = u - phiStep b / 2 * I := by rw [hu]; ring
  obtain ⟨he, -⟩ := exp_phiLog_step hb (u := u) (by rwa [← hp, im_add_natCast_mul])
    (by rwa [← hm, im_add_natCast_mul])
  rw [phiLower, phiLower, Finset.prod_range_succ, hm, hp, he, ← hu]
  ring

/-- A sequence that is constant at consecutive admissible indices of an interval is constant there.
-/
theorem eq_of_admissible {X : Type*} {F : ℕ → X} {p : ℕ → Prop}
    (hp : ∀ i j k, i ≤ j → j ≤ k → p i → p k → p j)
    (h : ∀ i, p i → p (i + 1) → F (i + 1) = F i) (hn : p n) (hm : p m) : F n = F m := by
  wlog hle : n ≤ m generalizing n m
  · exact (this hm hn (le_of_not_ge hle)).symm
  induction m, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' := hp n k (k + 1) hk k.le_succ hn hm
    rw [h k hk' hm]
    exact ih hk'

/-- All admissible numbers of downward shifts give the same value. -/
theorem phiUpper_eq (hb : 0 < b) (hn : |z.im - n * phiStep b| < (b + b⁻¹) / 2)
    (hm : |z.im - m * phiStep b| < (b + b⁻¹) / 2) : phiUpper b n z = phiUpper b m z := by
  refine eq_of_admissible (F := fun k => phiUpper b k z)
    (p := fun k : ℕ => |z.im - k * phiStep b| < (b + b⁻¹) / 2)
    (fun i j k hij hjk hi hk => ?_) (fun i hi hi' => phiUpper_succ hb hi hi') hn hm
  rw [abs_lt] at hi hk ⊢
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk
  constructor <;> nlinarith [phiStep_pos hb]

/-- All admissible numbers of upward shifts give the same value. -/
theorem phiLower_eq (hb : 0 < b) (hn : |z.im + n * phiStep b| < (b + b⁻¹) / 2)
    (hm : |z.im + m * phiStep b| < (b + b⁻¹) / 2) : phiLower b n z = phiLower b m z := by
  refine eq_of_admissible (F := fun k => phiLower b k z)
    (p := fun k : ℕ => |z.im + k * phiStep b| < (b + b⁻¹) / 2)
    (fun i j k hij hjk hi hk => ?_) (fun i hi hi' => phiLower_succ hb hi hi') hn hm
  rw [abs_lt] at hi hk ⊢
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk
  constructor <;> nlinarith [phiStep_pos hb]

/-- Rounding down to whole steps lands inside the strip. -/
theorem abs_sub_floor_mul_lt (hb : 0 < b) (x : ℝ) :
    |(|x| - ⌊|x| / phiStep b⌋₊ * phiStep b)| < (b + b⁻¹) / 2 := by
  have hβ := phiStep_pos hb
  have h1 := Nat.floor_le (by positivity : 0 ≤ |x| / phiStep b)
  have h2 := Nat.lt_floor_add_one (|x| / phiStep b)
  rw [le_div_iff₀ hβ] at h1
  rw [div_lt_iff₀ hβ] at h2
  rw [abs_lt]
  constructor <;> linarith [phiStep_le b]

/-- The quantum dilogarithm from any number of downward shifts ending in the strip. -/
theorem faddeevPhi_eq_phiUpper (hb : 0 < b) (hn : |z.im - n * phiStep b| < (b + b⁻¹) / 2) :
    faddeevPhi b z = phiUpper b n z := by
  rw [faddeevPhi_cases hb]
  split_ifs with h1 h2
  · rw [phiUpper_eq hb hn (m := 0) (by simpa using h1)]
    simp [phiUpper]
  · refine phiUpper_eq hb ?_ hn
    have := abs_sub_floor_mul_lt hb z.im
    rwa [abs_of_pos h2] at this ⊢
  · exfalso
    rw [abs_of_nonpos (not_lt.1 h2), not_lt] at h1
    rw [abs_lt] at hn
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (phiStep_pos hb).le]

/-- The quantum dilogarithm from any number of upward shifts ending in the strip. -/
theorem faddeevPhi_eq_phiLower (hb : 0 < b) (hn : |z.im + n * phiStep b| < (b + b⁻¹) / 2) :
    faddeevPhi b z = phiLower b n z := by
  rw [faddeevPhi_cases hb]
  split_ifs with h1 h2
  · rw [phiLower_eq hb hn (m := 0) (by simpa using h1)]
    simp [phiLower]
  · exfalso
    rw [abs_of_pos h2, not_lt] at h1
    rw [abs_lt] at hn
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (phiStep_pos hb).le]
  · refine phiLower_eq hb ?_ hn
    have := abs_sub_floor_mul_lt hb z.im
    rw [abs_of_nonpos (not_lt.1 h2)] at this ⊢
    rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at this

/-- Some number of steps brings any height into the strip. -/
theorem exists_shift (hb : 0 < b) (x : ℝ) :
    ∃ n : ℕ, |x - n * phiStep b| < (b + b⁻¹) / 2 ∨ |x + n * phiStep b| < (b + b⁻¹) / 2 := by
  refine ⟨⌊|x| / phiStep b⌋₊, ?_⟩
  have := abs_sub_floor_mul_lt hb x
  rcases le_total 0 x with h | h
  · left; rwa [abs_of_nonneg h] at this ⊢
  · right
    rw [abs_of_nonpos h] at this ⊢
    rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at this

/-- The exponential of the integral formula is analytic in the strip. -/
theorem analyticAt_exp_phiLog (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    AnalyticAt ℂ (fun u => exp (phiLog b u)) z :=
  (DifferentiableOn.analyticAt (fun _ hu =>
    (hasDerivAt_integral_phiKernel hb (isPhiHeight_default hb) hu).differentiableAt.cexp
      |>.differentiableWithinAt) ((isOpen_phiStrip b).mem_nhds hz))

/-- **The quantum dilogarithm is meromorphic on the whole plane.** -/
theorem meromorphicAt_faddeevPhi (hb : 0 < b) (z : ℂ) : MeromorphicAt (faddeevPhi b) z := by
  obtain ⟨n, h | h⟩ := exists_shift hb z.im
  · have hs : AnalyticAt ℂ (fun u => exp (phiLog b (u - n * phiStep b * I))) z :=
      (analyticAt_exp_phiLog hb (by rwa [im_sub_natCast_mul])).comp (by fun_prop)
    refine (hs.meromorphicAt.div (AnalyticAt.meromorphicAt
      (f := fun u => ∏ j ∈ Finset.range n,
        (1 + exp (2 * π * phiStep b * (u - (j + 1 / 2) * phiStep b * I)))) (by fun_prop))).congr ?_
    have ho : IsOpen {u : ℂ | |u.im - n * phiStep b| < (b + b⁻¹) / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds h)] with u hu using
      (faddeevPhi_eq_phiUpper hb hu).symm
  · have hs : AnalyticAt ℂ (fun u => exp (phiLog b (u + n * phiStep b * I))) z :=
      (analyticAt_exp_phiLog hb (by rwa [im_add_natCast_mul])).comp (by fun_prop)
    refine (hs.mul (g := fun u => ∏ j ∈ Finset.range n,
      (1 + exp (2 * π * phiStep b * (u + (j + 1 / 2) * phiStep b * I))))
      (by fun_prop)).meromorphicAt.congr ?_
    have ho : IsOpen {u : ℂ | |u.im + n * phiStep b| < (b + b⁻¹) / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds h)] with u hu using
      (faddeevPhi_eq_phiLower hb hu).symm

/-- **The functional equation** on the whole plane, away from the zeros of `1 + exp (2πβz)`. -/
theorem faddeevPhi_sub_half (hb : 0 < b) (hz : 1 + exp (2 * π * phiStep b * z) ≠ 0) :
    faddeevPhi b (z - phiStep b / 2 * I) =
      (1 + exp (2 * π * phiStep b * z)) * faddeevPhi b (z + phiStep b / 2 * I) := by
  have hβ := phiStep_pos hb
  obtain ⟨n, h | h⟩ := exists_shift hb (z.im - phiStep b / 2)
  · rw [faddeevPhi_eq_phiUpper hb (z := z + phiStep b / 2 * I) (n := n + 1)
      (by simpa [show z.im + phiStep b / 2 - (n + 1) * phiStep b =
        z.im - phiStep b / 2 - n * phiStep b by ring] using h),
      faddeevPhi_eq_phiUpper hb (z := z - phiStep b / 2 * I) (n := n) (by simpa using h),
      phiUpper, phiUpper, Finset.prod_range_succ']
    have e1 : z + phiStep b / 2 * I - ((n + 1 : ℕ) : ℂ) * phiStep b * I =
        z - phiStep b / 2 * I - n * phiStep b * I := by push_cast; ring
    have e2 : ∀ j : ℕ, z + phiStep b / 2 * I - (((j + 1 : ℕ) : ℂ) + 1 / 2) * phiStep b * I =
        z - phiStep b / 2 * I - ((j : ℂ) + 1 / 2) * phiStep b * I := fun j => by push_cast; ring
    simp only [e1, e2, Nat.cast_zero, zero_add,
      show z + phiStep b / 2 * I - (1 / 2 : ℂ) * phiStep b * I = z by ring]
    rw [mul_div_assoc', mul_comm _ (1 + exp _), mul_div_mul_left _ _ hz]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul, add_zero] at h
      rcases le_or_gt ((b + b⁻¹) / 2) (z.im + phiStep b / 2) with h' | h'
      · rw [faddeevPhi_eq_phiUpper hb (z := z + phiStep b / 2 * I) (n := 1)
          (by simpa [show z.im + phiStep b / 2 - phiStep b = z.im - phiStep b / 2 by ring] using h),
          faddeevPhi_eq_phiUpper hb (z := z - phiStep b / 2 * I) (n := 0) (by simpa using h)]
        simp only [phiUpper, Finset.prod_range_one, Finset.prod_range_zero, Nat.cast_one,
          Nat.cast_zero, zero_mul, sub_zero, div_one, one_mul, zero_add,
          show z + phiStep b / 2 * I - phiStep b * I = z - phiStep b / 2 * I by ring,
          show z + phiStep b / 2 * I - (1 / 2 : ℂ) * phiStep b * I = z by ring]
        rw [mul_div_cancel₀ _ hz]
      · rw [abs_lt] at h
        have h2 : |(z + phiStep b / 2 * I).im| < (b + b⁻¹) / 2 := by
          simp [abs_lt]; constructor <;> linarith
        have h1 : |(z - phiStep b / 2 * I).im| < (b + b⁻¹) / 2 := by
          simp [abs_lt]; constructor <;> linarith
        rw [faddeevPhi_cases hb, faddeevPhi_cases hb, if_pos h1, if_pos h2]
        exact (exp_phiLog_step hb h1 h2).1
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      push_cast at h
      rw [faddeevPhi_eq_phiLower hb (z := z - phiStep b / 2 * I) (n := k + 1) (by simpa using h),
        faddeevPhi_eq_phiLower hb (z := z + phiStep b / 2 * I) (n := k)
          (by simpa [show z.im + phiStep b / 2 + k * phiStep b =
            z.im - phiStep b / 2 + (k + 1) * phiStep b by ring] using h),
        phiLower, phiLower, Finset.prod_range_succ']
      have e1 : z - phiStep b / 2 * I + ((k + 1 : ℕ) : ℂ) * phiStep b * I =
          z + phiStep b / 2 * I + k * phiStep b * I := by push_cast; ring
      have e2 : ∀ j : ℕ, z - phiStep b / 2 * I + (((j + 1 : ℕ) : ℂ) + 1 / 2) * phiStep b * I =
          z + phiStep b / 2 * I + ((j : ℂ) + 1 / 2) * phiStep b * I := fun j => by push_cast; ring
      simp only [e1, e2, Nat.cast_zero, zero_add,
        show z - phiStep b / 2 * I + (1 / 2 : ℂ) * phiStep b * I = z by ring]
      ring

end StateIntegral
