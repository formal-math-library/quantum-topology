import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The clamp of the line to the bands

A smooth map of the line into `(0, 1)` which is the identity on `(5/16, 11/16)`, constant on
`(-∞, 1/4]` and on `[3/4, ∞)`, and of positive slope in between; and a weight which is `1` on
`[1/3, 2/3]` and `0` outside `(5/16, 11/16)`.

## Main definitions

* `Canon.Bordism.bandClamp`: the clamp.
* `Canon.Bordism.middleWeight`: the weight.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

/-- The line clamped to the bands at `1/8` and `7/8`. -/
def bandClamp (t : ℝ) : ℝ :=
  t + (1 / 8 - t) * smoothTransition (16 * (5 / 16 - t)) +
    (7 / 8 - t) * smoothTransition (16 * (t - 11 / 16))

theorem contDiff_bandClamp : ContDiff ℝ ∞ bandClamp := by
  have h := smoothTransition.contDiff (n := (⊤ : ℕ∞))
  unfold bandClamp
  exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (h.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))).add
    ((contDiff_const.sub contDiff_id).mul
      (h.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem bandClamp_of_le_quarter {t : ℝ} (h : t ≤ 1 / 4) : bandClamp t = 1 / 8 := by
  rw [bandClamp, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem bandClamp_of_le {t : ℝ} (h : 3 / 4 ≤ t) : bandClamp t = 7 / 8 := by
  rw [bandClamp, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem bandClamp_of_mem {t : ℝ} (h₀ : 5 / 16 ≤ t) (h₁ : t ≤ 11 / 16) : bandClamp t = t := by
  rw [bandClamp, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Below the middle the clamp stays there. -/
theorem bandClamp_le {t : ℝ} (h : t ≤ 1 / 3) : bandClamp t ≤ 1 / 3 := by
  rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (t - 11 / 16)) (by linarith)]
  rcases le_or_gt t (1 / 4) with h' | h'
  · rw [smoothTransition.one_of_one_le (by linarith)]
    linarith
  · nlinarith [smoothTransition.nonneg (16 * (5 / 16 - t))]

/-- Above the middle the clamp stays there. -/
theorem le_bandClamp {t : ℝ} (h : 2 / 3 ≤ t) : 2 / 3 ≤ bandClamp t := by
  rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (5 / 16 - t)) (by linarith)]
  rcases le_or_gt (3 / 4) t with h' | h'
  · rw [smoothTransition.one_of_one_le (by linarith)]
    linarith
  · nlinarith [smoothTransition.nonneg (16 * (t - 11 / 16))]

theorem bandClamp_mem_Ioo (t : ℝ) : bandClamp t ∈ Ioo 0 1 := by
  rcases le_or_gt t (1 / 4) with h | h
  · rw [bandClamp_of_le_quarter h]
    norm_num
  rcases le_or_gt (3 / 4) t with h' | h'
  · rw [bandClamp_of_le h']
    norm_num
  rcases le_or_gt t (11 / 16) with h'' | h''
  · rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (t - 11 / 16)) (by linarith)]
    constructor <;>
      nlinarith [smoothTransition.nonneg (16 * (5 / 16 - t)),
        smoothTransition.le_one (16 * (5 / 16 - t))]
  · rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (5 / 16 - t)) (by linarith)]
    constructor <;>
      nlinarith [smoothTransition.nonneg (16 * (t - 11 / 16)),
        smoothTransition.le_one (16 * (t - 11 / 16))]

theorem deriv_bandClamp (t : ℝ) : deriv bandClamp t =
    1 - smoothTransition (16 * (5 / 16 - t)) - smoothTransition (16 * (t - 11 / 16)) +
      16 * (t - 1 / 8) * deriv smoothTransition (16 * (5 / 16 - t)) +
      16 * (7 / 8 - t) * deriv smoothTransition (16 * (t - 11 / 16)) := by
  have hS : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x ↦
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h₁ := (hS (16 * (5 / 16 - t))).comp t
    (((hasDerivAt_id t).const_sub (5 / 16)).const_mul 16)
  have h₂ := (hS (16 * (t - 11 / 16))).comp t
    (((hasDerivAt_id t).sub_const (11 / 16)).const_mul 16)
  have h : HasDerivAt bandClamp _ t :=
    ((hasDerivAt_id t).add (((hasDerivAt_id t).const_sub (1 / 8)).mul h₁)).add
      (((hasDerivAt_id t).const_sub (7 / 8)).mul h₂)
  rw [h.deriv]
  simp only [Function.comp_apply, id]
  ring

/-- Between the bands the clamp increases. -/
theorem deriv_bandClamp_pos {t : ℝ} (h₀ : 1 / 4 < t) (h₁ : t < 3 / 4) : 0 < deriv bandClamp t := by
  rw [deriv_bandClamp]
  have d₀ := smoothTransition.monotone.deriv_nonneg (x := 16 * (5 / 16 - t))
  have d₁ := smoothTransition.monotone.deriv_nonneg (x := 16 * (t - 11 / 16))
  rcases le_or_gt t (11 / 16) with h | h
  · rw [smoothTransition.zero_of_nonpos (x := 16 * (t - 11 / 16)) (by linarith)]
    have := smoothTransition.lt_one_of_lt_one (x := 16 * (5 / 16 - t)) (by linarith)
    nlinarith
  · rw [smoothTransition.zero_of_nonpos (x := 16 * (5 / 16 - t)) (by linarith)]
    have := smoothTransition.lt_one_of_lt_one (x := 16 * (t - 11 / 16)) (by linarith)
    nlinarith

/-- Where it is the identity the slope of the clamp is one. -/
theorem deriv_bandClamp_of_mem {t : ℝ} (h₀ : 5 / 16 < t) (h₁ : t < 11 / 16) :
    deriv bandClamp t = 1 := by
  have h : bandClamp =ᶠ[nhds t] id := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with u hu using bandClamp_of_mem hu.1.le hu.2.le
  rw [h.deriv_eq, deriv_id]

/-- Only times in the middle clamp into it. -/
theorem mem_middle_of_bandClamp_mem {t : ℝ} (h : bandClamp t ∈ Ioo (5 / 16 : ℝ) (11 / 16)) :
    t ∈ Ioo (5 / 16 : ℝ) (11 / 16) := by
  constructor <;> by_contra hc <;> rw [not_lt] at hc
  · rcases le_or_gt t (1 / 4) with ht | ht
    · rw [bandClamp_of_le_quarter ht] at h
      norm_num at h
    · rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (t - 11 / 16))
        (by linarith)] at h
      nlinarith [h.1, smoothTransition.nonneg (16 * (5 / 16 - t))]
  · rcases le_or_gt (3 / 4) t with ht | ht
    · rw [bandClamp_of_le ht] at h
      norm_num at h
    · rw [bandClamp, smoothTransition.zero_of_nonpos (x := 16 * (5 / 16 - t))
        (by linarith)] at h
      nlinarith [h.2, smoothTransition.nonneg (16 * (t - 11 / 16))]

/-- The weight of the middle. -/
def middleWeight (t : ℝ) : ℝ := max 0 (min 1 (48 * min (t - 5 / 16) (11 / 16 - t)))

theorem continuous_middleWeight : Continuous middleWeight := by
  unfold middleWeight
  fun_prop

theorem middleWeight_mem_Icc (t : ℝ) : middleWeight t ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem middleWeight_eq_one {t : ℝ} (h₀ : 1 / 3 ≤ t) (h₁ : t ≤ 2 / 3) : middleWeight t = 1 := by
  have : (1 : ℝ) ≤ 48 * min (t - 5 / 16) (11 / 16 - t) := by
    rcases min_choice (t - 5 / 16) (11 / 16 - t) with h | h <;> rw [h] <;> linarith
  rw [middleWeight, min_eq_left this, max_eq_right zero_le_one]

theorem middleWeight_eq_zero {t : ℝ} (h : t ≤ 5 / 16 ∨ 11 / 16 ≤ t) : middleWeight t = 0 := by
  have : 48 * min (t - 5 / 16) (11 / 16 - t) ≤ 0 := by
    rcases h with h | h
    · linarith [min_le_left (t - 5 / 16) (11 / 16 - t)]
    · linarith [min_le_right (t - 5 / 16) (11 / 16 - t)]
  rw [middleWeight, max_eq_left ((min_le_right _ _).trans this)]

theorem mem_Ioo_of_middleWeight_ne_zero {t : ℝ} (h : middleWeight t ≠ 0) :
    t ∈ Ioo (5 / 16 : ℝ) (11 / 16) := by
  by_contra hc
  refine h (middleWeight_eq_zero ?_)
  simpa [mem_Ioo, imp_iff_not_or, not_lt] using hc

end Canon.Bordism
