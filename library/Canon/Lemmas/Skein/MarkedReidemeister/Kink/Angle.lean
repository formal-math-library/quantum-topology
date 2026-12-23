/-
The continuous angle of the velocity of the kink.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Bump
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The angle of the kink

The velocity of the kink `t ↦ (t - 2 t β(t), h β(t))`, read in a frame whose second vector has
length `a`, is the plane loop `t ↦ (1 - 2 β(t) - 2 t β'(t), h β'(t) / a)`.  It never vanishes, it
is the first basis vector outside `(-1, 1)` and its opposite at the origin, and it lies in the
half-plane of the sign of `h` before the origin and in the other half-plane after it.  Hence it
has an explicit continuous angle, which makes one full turn in the direction of `h`.

## Main results

* `Skein.FramedKink.exists_kinkAngle`: a continuous angle of the velocity of the kink which is
  `0` before the kink and `2π h` after it.
-/

open Real

noncomputable section

namespace Skein.FramedKink

/-- The derivative of the bump is continuous. -/
theorem continuous_deriv_bump : Continuous (deriv bump) :=
  contDiff_bump.continuous_deriv (by simp)

/-- The derivative of the bump is nonnegative on the negative half-line. -/
theorem deriv_bump_nonneg {t : ℝ} (h : t ≤ 0) : 0 ≤ deriv bump t := by
  rcases eq_or_lt_of_le h with rfl | h0
  · exact deriv_bump_zero.ge
  · rcases lt_or_ge (-1) t with h1 | h1
    · exact (deriv_bump_pos h1 h0).le
    · exact (deriv_bump_of_one_le_abs (le_abs.2 (Or.inr (by linarith)))).ge

/-- The derivative of the bump is nonpositive on the positive half-line. -/
theorem deriv_bump_nonpos {t : ℝ} (h : 0 ≤ t) : deriv bump t ≤ 0 := by
  have h1 := deriv_bump_nonneg (neg_nonpos.2 h)
  rw [deriv_bump_neg_apply] at h1
  linarith

/-- Where the derivative of the bump vanishes, the first coordinate of the velocity of the kink
is `1` or `-1`. -/
theorem sq_eq_one_of_deriv_bump_eq_zero {t : ℝ} (h : deriv bump t = 0) :
    (1 - 2 * bump t - 2 * t * deriv bump t) ^ 2 = 1 := by
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · rcases lt_or_ge (-1) t with h1 | h1
    · exact absurd h (deriv_bump_pos h1 h0).ne'
    · rw [bump_of_one_le_abs (le_abs.2 (Or.inr (by linarith))), h]
      ring
  · rw [bump_zero]
    ring
  · rcases lt_or_ge t 1 with h1 | h1
    · exact absurd h (deriv_bump_neg h0 h1).ne
    · rw [bump_of_one_le_abs (le_abs.2 (Or.inl h1)), h]
      ring

/-- The velocity of the kink does not vanish. -/
theorem sq_add_sq_velocity_pos {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (t : ℝ) :
    0 < (1 - 2 * bump t - 2 * t * deriv bump t) ^ 2 + (h * deriv bump t / a) ^ 2 := by
  by_cases h0 : deriv bump t = 0
  · rw [sq_eq_one_of_deriv_bump_eq_zero h0]
    positivity
  · have h1 : h * deriv bump t / a ≠ 0 := div_ne_zero (mul_ne_zero hh h0) ha
    positivity

/-- The angle `arccos (x / ρ)`, `ρ = √(x² + y²)`, of a plane vector `(x, y)` other than the
origin: the vector is `ρ (cos, sin)` of it up to the sign of `y`. -/
theorem cos_arccos_div_sqrt {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    x = √(x ^ 2 + y ^ 2) * cos (arccos (x / √(x ^ 2 + y ^ 2))) ∧
      |y| = √(x ^ 2 + y ^ 2) * sin (arccos (x / √(x ^ 2 + y ^ 2))) := by
  have hρ : 0 < √(x ^ 2 + y ^ 2) := sqrt_pos.2 h
  have hsq : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt h.le
  have hx : |x| ≤ √(x ^ 2 + y ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg y])
  have hc : |x / √(x ^ 2 + y ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ]
    exact (div_le_one hρ).2 hx
  constructor
  · rw [cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2, mul_div_cancel₀ _ hρ.ne']
  · have e : 1 - (x / √(x ^ 2 + y ^ 2)) ^ 2 = (y / √(x ^ 2 + y ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hsq]
      field_simp
      ring
    rw [sin_arccos, e, sqrt_sq_eq_abs, abs_div, abs_of_pos hρ, mul_div_cancel₀ _ hρ.ne']

/-- **The angle of the kink.**  The velocity `t ↦ (1 - 2 β(t) - 2 t β'(t), h β'(t) / a)` of the
kink of sign `h`, in a frame whose second vector has length `a`, has a continuous angle which is
`0` before the kink and `2π h` after it. -/
theorem exists_kinkAngle {a h : ℝ} (ha : 0 < a) (hh : h = 1 ∨ h = -1) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧ (∀ t, t ≤ -1 → Θ t = 0) ∧
      (∀ t, 1 ≤ t → Θ t = 2 * π * h) ∧
      ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ 1 - 2 * bump t - 2 * t * deriv bump t = ρ * cos (Θ t) ∧
        h * deriv bump t / a = ρ * sin (Θ t) := by
  have hh0 : h ≠ 0 := by rcases hh with rfl | rfl <;> norm_num
  set x : ℝ → ℝ := fun t => 1 - 2 * bump t - 2 * t * deriv bump t with hx
  set y : ℝ → ℝ := fun t => h * deriv bump t / a with hy
  set ρ : ℝ → ℝ := fun t => √(x t ^ 2 + y t ^ 2) with hρ
  have hpos : ∀ t, 0 < x t ^ 2 + y t ^ 2 := sq_add_sq_velocity_pos ha.ne' hh0
  have hρpos : ∀ t, 0 < ρ t := fun t => sqrt_pos.2 (hpos t)
  have hxc : Continuous x :=
    (continuous_const.sub (continuous_const.mul contDiff_bump.continuous)).sub
      ((continuous_const.mul continuous_id).mul continuous_deriv_bump)
  have hyc : Continuous y := (continuous_const.mul continuous_deriv_bump).div_const a
  have hρc : Continuous ρ := ((hxc.pow 2).add (hyc.pow 2)).sqrt
  have hαc : Continuous fun t => arccos (x t / ρ t) :=
    continuous_arccos.comp (hxc.div hρc fun t => (hρpos t).ne')
  -- the values outside `(-1, 1)` and at the origin
  have hout : ∀ t, 1 ≤ |t| → arccos (x t / ρ t) = 0 := by
    intro t ht
    have e1 : x t = 1 := by
      simp only [hx, bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]
      ring
    have e2 : y t = 0 := by
      simp only [hy, deriv_bump_of_one_le_abs ht]
      ring
    simp only [hρ, e1, e2]
    norm_num
  have hzero : arccos (x 0 / ρ 0) = π := by
    have e1 : x 0 = -1 := by
      simp only [hx, bump_zero, deriv_bump_zero]
      ring
    have e2 : y 0 = 0 := by
      simp only [hy, deriv_bump_zero]
      ring
    simp only [hρ, e1, e2]
    norm_num
  -- the sign of the second coordinate
  have habs : |h| = 1 := by rcases hh with rfl | rfl <;> simp
  have hy1 : ∀ t, t ≤ 0 → y t = h * |y t| := by
    intro t ht
    simp only [hy]
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_nonneg (deriv_bump_nonneg ht), habs, one_mul,
      mul_div_assoc]
  have hy2 : ∀ t, 0 ≤ t → y t = -(h * |y t|) := by
    intro t ht
    simp only [hy]
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_nonpos (deriv_bump_nonpos ht), habs, one_mul]
    ring
  refine ⟨fun t => if t ≤ 0 then h * arccos (x t / ρ t) else h * (2 * π - arccos (x t / ρ t)),
    ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (continuous_const.mul hαc)
      (continuous_const.mul (continuous_const.sub hαc)) continuous_id continuous_const ?_
    intro t ht
    have ht0 : t = 0 := ht
    rw [ht0, hzero]
    ring
  · intro t ht
    have h0 : t ≤ 0 := by linarith
    simp only [if_pos h0]
    rw [hout t (le_abs.2 (Or.inr (by linarith))), mul_zero]
  · intro t ht
    have h0 : ¬t ≤ 0 := by linarith
    simp only [if_neg h0]
    rw [hout t (le_abs.2 (Or.inl ht))]
    ring
  · intro t
    obtain ⟨hcos, hsin⟩ := cos_arccos_div_sqrt (hpos t)
    refine ⟨ρ t, hρpos t, ?_, ?_⟩
    · change x t = _
      by_cases h0 : t ≤ 0
      · simp only [if_pos h0]
        rcases hh with rfl | rfl
        · rw [one_mul]
          exact hcos
        · rw [neg_one_mul, cos_neg]
          exact hcos
      · simp only [if_neg h0]
        rcases hh with rfl | rfl
        · rw [one_mul, cos_two_pi_sub]
          exact hcos
        · rw [neg_one_mul, cos_neg, cos_two_pi_sub]
          exact hcos
    · change y t = _
      by_cases h0 : t ≤ 0
      · simp only [if_pos h0]
        rw [hy1 t h0, hsin]
        rcases hh with rfl | rfl
        · rw [one_mul, one_mul]
        · rw [neg_one_mul, neg_one_mul, sin_neg]
          ring
      · simp only [if_neg h0]
        rw [hy2 t (le_of_not_ge h0), hsin]
        rcases hh with rfl | rfl
        · rw [one_mul, one_mul, sin_two_pi_sub]
          ring
        · rw [neg_one_mul, neg_one_mul, sin_neg, sin_two_pi_sub]
          ring

end Skein.FramedKink
