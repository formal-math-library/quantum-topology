/-
A potential on the line whose derivative is periodic and which is `log tan (π t / 2)` near the
middle.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The potential of the plumbed torus

The potential `ℓ` has a periodic derivative `≥ 1`, so it is a diffeomorphism of the line with
`ℓ (t + 1) = ℓ t + P`, and it is `log tan (π t / 2)` where this tangent is between `3/8` and `8/3`.
The twist rises by one over each interval of length one and vanishes where the potential is this
logarithm.

## Main definitions

* `FarTopology.PlumbedTorus.potential`, `FarTopology.PlumbedTorus.period`: the potential and `P`.
* `FarTopology.PlumbedTorus.twist`: the twist.
* `FarTopology.PlumbedTorus.radius`, `FarTopology.PlumbedTorus.level`: `tan (π t / 2)` and its
  inverse.
-/

open Set
open scoped ContDiff Real

noncomputable section

namespace FarTopology.PlumbedTorus

/-- The derivative of the potential: `π / |sin π t|` where `sin² π t ≥ 2/5`, periodic, positive. -/
def density (t : ℝ) : ℝ :=
  π / √(Real.sin (π * t) ^ 2 + (1 - Real.smoothTransition (5 / 2 * Real.sin (π * t) ^ 2)))

/-- The radicand of the density is positive. -/
theorem radicand_pos (t : ℝ) :
    0 < Real.sin (π * t) ^ 2 + (1 - Real.smoothTransition (5 / 2 * Real.sin (π * t) ^ 2)) := by
  rcases (sq_nonneg (Real.sin (π * t))).eq_or_lt' with h | h
  · simp [h, Real.smoothTransition.zero]
  · linarith [Real.smoothTransition.le_one (5 / 2 * Real.sin (π * t) ^ 2)]

/-- The density is smooth. -/
theorem contDiff_density : ContDiff ℝ ∞ density := by
  refine ContDiff.div contDiff_const (ContDiff.sqrt ?_ fun t => (radicand_pos t).ne')
    fun t => (Real.sqrt_pos.2 (radicand_pos t)).ne'
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).add
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2))))

/-- The density is continuous. -/
theorem continuous_density : Continuous density := contDiff_density.continuous

/-- The density has period one. -/
theorem density_add_one (t : ℝ) : density (t + 1) = density t := by
  simp [density, mul_add, Real.sin_add_pi]

/-- The density is at least one. -/
theorem one_le_density (t : ℝ) : 1 ≤ density t := by
  rw [density, one_le_div (Real.sqrt_pos.2 (radicand_pos t)), Real.sqrt_le_iff]
  exact ⟨Real.pi_pos.le, by nlinarith [Real.sin_sq_le_one (π * t), Real.two_le_pi,
    Real.smoothTransition.nonneg (5 / 2 * Real.sin (π * t) ^ 2)]⟩

/-- The potential. -/
def potential (t : ℝ) : ℝ :=
  ∫ x in (1 / 2 : ℝ)..t, density x

/-- The derivative of the potential is the density. -/
theorem hasDerivAt_potential (t : ℝ) : HasDerivAt potential (density t) t :=
  continuous_density.integral_hasStrictDerivAt _ t |>.hasDerivAt

/-- The potential is smooth. -/
theorem contDiff_potential : ContDiff ℝ ∞ potential := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hasDerivAt_potential t).differentiableAt,
    (funext fun t => (hasDerivAt_potential t).deriv : deriv potential = density) ▸
      contDiff_density⟩

/-- The potential is strictly increasing. -/
theorem strictMono_potential : StrictMono potential :=
  strictMono_of_deriv_pos fun t => (hasDerivAt_potential t).deriv.symm ▸
    zero_lt_one.trans_le (one_le_density t)

/-- The period of the potential. -/
def period : ℝ :=
  ∫ x in (0 : ℝ)..1, density x

/-- The potential rises by the period over an interval of length one. -/
theorem potential_add_one (t : ℝ) : potential (t + 1) = potential t + period := by
  have hp : Function.Periodic density 1 := density_add_one
  rw [potential, potential, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_density.intervalIntegrable _ t) (continuous_density.intervalIntegrable t _),
    hp.intervalIntegral_add_eq t 0, zero_add]
  rfl

/-- The potential rises by `n` periods over an interval of integral length `n`. -/
theorem potential_add_intCast (t : ℝ) (n : ℤ) : potential (t + n) = potential t + n * period := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, potential_add_one, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := potential_add_one (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at h
    linarith

/-- The potential takes every real value. -/
theorem surjective_potential : Function.Surjective potential := by
  have hmono : Monotone fun t => potential t - t := monotone_of_deriv_nonneg
    (fun t => ((hasDerivAt_potential t).sub (hasDerivAt_id t)).differentiableAt) fun t => by
      rw [show deriv (fun t => potential t - t) t = density t - 1 from
        ((hasDerivAt_potential t).sub (hasDerivAt_id t)).deriv]
      linarith [one_le_density t]
  refine contDiff_potential.continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ (Filter.tendsto_atTop_add_const_right _ (potential 0)
      Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    show id t + potential 0 ≤ potential t
    simp only [id]
    linarith [hmono ht]
  · refine Filter.tendsto_atBot_mono' _ ?_ (Filter.tendsto_atBot_add_const_right _ (potential 0)
      Filter.tendsto_id)
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
    show potential t ≤ id t + potential 0
    simp only [id]
    linarith [hmono ht]

/-- `tan (π t / 2)`, written without a quotient of the half angle. -/
def radius (t : ℝ) : ℝ :=
  Real.sin (π * t) / (1 + Real.cos (π * t))

/-- `sin π t` is positive for `0 < t < 1`. -/
theorem sin_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < Real.sin (π * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- `1 + cos π t` is positive for `0 < t < 1`. -/
theorem one_add_cos_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < 1 + Real.cos (π * t) := by
  nlinarith [Real.sin_sq_add_cos_sq (π * t), sin_pos h0 h1, Real.cos_le_one (π * t),
    Real.neg_one_le_cos (π * t)]

/-- `tan (π t / 2)` is positive for `0 < t < 1`. -/
theorem radius_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < radius t :=
  div_pos (sin_pos h0 h1) (one_add_cos_pos h0 h1)

/-- `sin π t` is `2 r / (1 + r²)` for `r = tan (π t / 2)`. -/
theorem sin_eq_radius {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.sin (π * t) = 2 * radius t / (1 + radius t ^ 2) := by
  have h := one_add_cos_pos h0 h1
  have hs := sin_pos h0 h1
  rw [radius]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (π * t)

/-- The derivative of `log tan (π t / 2)` is `π / sin π t`. -/
theorem hasDerivAt_log_radius {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun s => Real.log (radius s)) (π / Real.sin (π * t)) t := by
  have hs := sin_pos h0 h1
  have hc := one_add_cos_pos h0 h1
  have hm : HasDerivAt (fun s => π * s) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  refine ((((Real.hasDerivAt_sin _).comp t hm).div
    (((Real.hasDerivAt_cos _).comp t hm).const_add 1) hc.ne').log
      (radius_pos h0 h1).ne').congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (π * t)

/-- Where `3/8 ≤ tan (π t / 2) ≤ 8/3` the sine is at least `13/20`, up to the middle. -/
theorem le_sin_of_radius {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (h : 3 / 8 ≤ radius t)
    (h' : radius t ≤ 8 / 3) {x : ℝ} (hx : x ∈ uIcc (1 / 2 : ℝ) t) :
    0 < x ∧ x < 1 ∧ 13 / 20 ≤ Real.sin (π * x) := by
  have hsin : 13 / 20 ≤ Real.sin (π * t) := by
    rw [sin_eq_radius h0 h1, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  have hx' : 0 < x ∧ x < 1 := by
    rcases mem_uIcc.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  refine ⟨hx'.1, hx'.2, hsin.trans ?_⟩
  rcases mem_uIcc.1 hx with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_sub (π * x)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- Where `3/8 ≤ tan (π t / 2) ≤ 8/3` the potential is the logarithm of this tangent. -/
theorem potential_eq_log {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (h : 3 / 8 ≤ radius t)
    (h' : radius t ≤ 8 / 3) : potential t = Real.log (radius t) := by
  have heq : ∀ x ∈ uIcc (1 / 2 : ℝ) t, density x = π / Real.sin (π * x) := by
    intro x hx
    obtain ⟨-, -, hs⟩ := le_sin_of_radius h0 h1 h h' hx
    rw [density, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, add_zero,
      Real.sqrt_sq (by linarith)]
  rw [potential, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.log (radius s)) (fun x hx => by
      rw [heq x hx]
      exact hasDerivAt_log_radius (le_sin_of_radius h0 h1 h h' hx).1
          (le_sin_of_radius h0 h1 h h' hx).2.1)
    (continuous_density.intervalIntegrable _ _)]
  have hr : radius (1 / 2) = 1 := by
    rw [radius, show π * (1 / 2) = π / 2 by ring]
    simp
  simp only [hr, Real.log_one, sub_zero]

/-! ### The twist -/

/-- A bump around the integers, zero where `sin² π t ≥ 2/5`. -/
def bump (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (5 / 2 * Real.sin (π * t) ^ 2)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)))

/-- The bump has period one. -/
theorem bump_add_one (t : ℝ) : bump (t + 1) = bump t := by
  simp [bump, mul_add, Real.sin_add_pi]

/-- The mass of one bump. -/
def bumpMass : ℝ :=
  ∫ x in (0 : ℝ)..1, bump x

/-- The mass of one bump is positive. -/
theorem bumpMass_pos : 0 < bumpMass :=
  intervalIntegral.integral_pos zero_lt_one contDiff_bump.continuous.continuousOn
    (fun x _ => sub_nonneg.2 (Real.smoothTransition.le_one _))
    ⟨0, left_mem_Icc.2 zero_le_one, by simp [bump, Real.smoothTransition.zero]⟩

/-- The twist: the bumps integrated from `1/2`, each of mass one. -/
def twist (t : ℝ) : ℝ :=
  (∫ x in (1 / 2 : ℝ)..t, bump x) / bumpMass

/-- The derivative of the twist is the bump divided by its mass. -/
theorem hasDerivAt_twist (t : ℝ) : HasDerivAt twist (bump t / bumpMass) t :=
  (contDiff_bump.continuous.integral_hasStrictDerivAt _ t).hasDerivAt.div_const _

/-- The twist is smooth. -/
theorem contDiff_twist : ContDiff ℝ ∞ twist := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hasDerivAt_twist t).differentiableAt,
    (funext fun t => (hasDerivAt_twist t).deriv :
      deriv twist = fun t => bump t / bumpMass) ▸ contDiff_bump.div_const _⟩

/-- The twist rises by one over an interval of length one. -/
theorem twist_add_one (t : ℝ) : twist (t + 1) = twist t + 1 := by
  have hp : Function.Periodic bump 1 := bump_add_one
  rw [twist, twist, ← intervalIntegral.integral_add_adjacent_intervals
    (contDiff_bump.continuous.intervalIntegrable _ t)
    (contDiff_bump.continuous.intervalIntegrable t _),
    hp.intervalIntegral_add_eq t 0, zero_add, add_div, ← bumpMass, div_self bumpMass_pos.ne']

/-- The twist rises by `n` over an interval of integral length `n`. -/
theorem twist_add_intCast (t : ℝ) (n : ℤ) : twist (t + n) = twist t + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, twist_add_one, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := twist_add_one (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at h
    linarith

/-- Where `3/8 ≤ tan (π t / 2) ≤ 8/3` the twist is zero. -/
theorem twist_eq_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (h : 3 / 8 ≤ radius t)
    (h' : radius t ≤ 8 / 3) : twist t = 0 := by
  rw [twist, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
  · simp
  · obtain ⟨-, -, hs⟩ := le_sin_of_radius h0 h1 h h' hx
    rw [bump, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]

/-! ### `tan (π t / 2)` -/

/-- On `[0, 1)` the quotient `radius t` is `tan (π t / 2)`. -/
theorem radius_eq_tan {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : radius t = Real.tan (π * t / 2) := by
  have hc : 0 < Real.cos (π * t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [radius, Real.tan_eq_sin_div_cos, show π * t = 2 * (π * t / 2) by ring, Real.sin_two_mul,
    Real.cos_two_mul, show 2 * (π * t / 2) / 2 = π * t / 2 by ring]
  field_simp
  ring

/-- The parameter at which the tangent of the half angle is `c`. -/
def level (c : ℝ) : ℝ :=
  2 / π * Real.arctan c

/-- `tan (π t / 2) < c` says that `t` is below the level of `c`. -/
theorem radius_lt_iff {t c : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : radius t < c ↔ t < level c := by
  rw [radius_eq_tan h0 h1, ← Real.arctan_lt_arctan_iff, Real.arctan_tan
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]), level, div_mul_eq_mul_div,
    div_lt_iff₀ two_pos, lt_div_iff₀ Real.pi_pos]
  constructor <;> intro <;> linarith

/-- `c < tan (π t / 2)` says that `t` is above the level of `c`. -/
theorem lt_radius_iff {t c : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : c < radius t ↔ level c < t := by
  rw [radius_eq_tan h0 h1, ← Real.arctan_lt_arctan_iff, Real.arctan_tan
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]), level, div_mul_eq_mul_div,
    lt_div_iff₀ two_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> intro <;> linarith

/-- Levels are less than one. -/
theorem level_lt_one (c : ℝ) : level c < 1 := by
  rw [level, div_mul_eq_mul_div, div_lt_one Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two c]

/-- The level of a positive number is positive. -/
theorem level_pos {c : ℝ} (hc : 0 < c) : 0 < level c :=
  mul_pos (div_pos two_pos Real.pi_pos) (Real.arctan_pos.2 hc)

/-- At the level of `c` the tangent of the half angle is `c`. -/
theorem radius_level {c : ℝ} (hc : 0 < c) : radius (level c) = c := by
  rw [radius_eq_tan (level_pos hc).le (level_lt_one c), level]
  convert Real.tan_arctan c using 2
  field_simp

/-- The levels of `c` and `1 / c` add up to one. -/
theorem level_inv {c : ℝ} (hc : 0 < c) : level c⁻¹ = 1 - level c := by
  rw [level, level, Real.arctan_inv_of_pos hc, mul_sub]
  field_simp

/-- The level of a number less than one is less than `1/2`. -/
theorem level_lt_half {c : ℝ} (hc : c < 1) : level c < 1 / 2 := by
  have h : level c < level 1 :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_arctan_iff.2 hc) (div_pos two_pos Real.pi_pos)
  have h' : level 1 = 1 / 2 := by rw [level, Real.arctan_one]; field_simp; norm_num
  linarith

end FarTopology.PlumbedTorus

end
