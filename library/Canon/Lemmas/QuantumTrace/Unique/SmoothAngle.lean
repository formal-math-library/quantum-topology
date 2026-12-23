/-
The smooth angle of a smooth plane curve which avoids the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The smooth angle of a plane curve

A smooth curve `τ ↦ (p τ, q τ)` of the plane which avoids the origin has a smooth angle `θ`:
`(p τ, q τ) = r (cos (θ τ), sin (θ τ))` with `r > 0`.  The angle is the integral of the angular
velocity `u v' - v u'` of the direction `(u, v)` of the curve: read in the frame which turns by
this integral, the direction does not move.

An angle of a curve is determined up to whole turns.  So a continuous angle of a closed curve
increases by a fixed number of whole turns over a period, and it is a constant number of whole
turns on a connected set of parameters at which the curve points along the positive first axis.

## Main statements

* `Skein.exists_int_eq_of_isPreconnected`: a continuous function with integer values on a
  preconnected set is constant there.
* `Skein.exists_contDiff_angle`: the smooth angle.
* `Skein.exists_int_angle_add_one`: the turning number of a continuous angle of a closed curve.
* `Skein.exists_int_angle_eq_of_isPreconnected`: the angle where the curve points along the
  positive first axis.
-/

open scoped ContDiff
open Set

namespace Skein

/-- A continuous real function on a preconnected set all of whose values there are integers is
constant there. -/
theorem exists_int_eq_of_isPreconnected {α : Type*} [TopologicalSpace α] {f : α → ℝ} {I : Set α}
    (hI : IsPreconnected I) (hf : ContinuousOn f I) (hint : ∀ τ ∈ I, ∃ k : ℤ, f τ = k) :
    ∃ k : ℤ, ∀ τ ∈ I, f τ = k := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨τ₀, h₀⟩
  · exact ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
  obtain ⟨k, hk⟩ := hint τ₀ h₀
  refine ⟨k, fun τ hτ => ?_⟩
  obtain ⟨l, hl⟩ := hint τ hτ
  -- between two different integers lies a number which is not an integer
  have key : ∀ {a b : α} {i j : ℤ}, a ∈ I → b ∈ I → f a = i → f b = j → ¬ i < j := by
    intro a b i j ha hb hi hj hij
    have hmem : (i : ℝ) + 1 / 2 ∈ Icc (f a) (f b) := by
      rw [hi, hj]
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      constructor <;> linarith
    obtain ⟨z, hz, hfz⟩ := hI.intermediate_value ha hb hf hmem
    obtain ⟨e, he⟩ := hint z hz
    rw [he] at hfz
    have h2 : (2 * e : ℝ) = 2 * i + 1 := by linarith
    have h3 : 2 * e = 2 * i + 1 := by exact_mod_cast h2
    omega
  have h1 := key h₀ hτ hk hl
  have h2 := key hτ h₀ hl hk
  have h3 : l = k := by omega
  rw [hl, h3]

/-- **A smooth angle.**  A smooth curve `τ ↦ (p τ, q τ)` of the plane which avoids the origin
has a smooth angle: `(p, q) = r (cos θ, sin θ)` with `r > 0`. -/
theorem exists_contDiff_angle {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hne : ∀ τ, p τ ≠ 0 ∨ q τ ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      ∀ τ, ∃ r : ℝ, 0 < r ∧ p τ = r * Real.cos (θ τ) ∧ q τ = r * Real.sin (θ τ) := by
  -- the distance to the origin
  have hN : ∀ τ, 0 < p τ ^ 2 + q τ ^ 2 := fun τ => by
    rcases hne τ with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      exact add_pos_of_pos_of_nonneg this (sq_nonneg (q τ))
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (p τ)]
  let ρ : ℝ → ℝ := fun τ => √(p τ ^ 2 + q τ ^ 2)
  have hρs : ContDiff ℝ ∞ ρ := ((hp.pow 2).add (hq.pow 2)).sqrt fun τ => (hN τ).ne'
  have hρpos : ∀ τ, 0 < ρ τ := fun τ => Real.sqrt_pos.2 (hN τ)
  -- the direction of the curve, a point of the unit circle
  let u : ℝ → ℝ := fun τ => p τ / ρ τ
  let v : ℝ → ℝ := fun τ => q τ / ρ τ
  have hus : ContDiff ℝ ∞ u := hp.div hρs fun τ => (hρpos τ).ne'
  have hvs : ContDiff ℝ ∞ v := hq.div hρs fun τ => (hρpos τ).ne'
  have huv : ∀ τ, u τ ^ 2 + v τ ^ 2 = 1 := fun τ => by
    show (p τ / ρ τ) ^ 2 + (q τ / ρ τ) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div]
    show (p τ ^ 2 + q τ ^ 2) / √(p τ ^ 2 + q τ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (hN τ).le, div_self (hN τ).ne']
  have hud : ∀ τ, HasDerivAt u (deriv u τ) τ := fun τ =>
    (hus.differentiable (by simp)).differentiableAt.hasDerivAt
  have hvd : ∀ τ, HasDerivAt v (deriv v τ) τ := fun τ =>
    (hvs.differentiable (by simp)).differentiableAt.hasDerivAt
  have horth : ∀ τ, u τ * deriv u τ + v τ * deriv v τ = 0 := fun τ => by
    have h1 := ((hud τ).pow 2).add ((hvd τ).pow 2)
    have h2 : (fun τ => u τ ^ 2 + v τ ^ 2) = fun _ => (1 : ℝ) := funext huv
    have h3 := h1.unique (h2 ▸ hasDerivAt_const τ (1 : ℝ))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
    linarith
  -- the angular velocity and its integral
  let w : ℝ → ℝ := fun τ => u τ * deriv v τ - v τ * deriv u τ
  have hws : ContDiff ℝ ∞ w :=
    (hus.mul (contDiff_infty_iff_deriv.1 hvs).2).sub (hvs.mul (contDiff_infty_iff_deriv.1 hus).2)
  have hwc : Continuous w := hws.continuous
  let z₀ : ℂ := (p 0 : ℂ) + (q 0 : ℂ) * Complex.I
  let θ : ℝ → ℝ := fun τ => Complex.arg z₀ + ∫ x in (0 : ℝ)..τ, w x
  have hθd : ∀ τ, HasDerivAt θ (w τ) τ := fun τ =>
    (intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
      (hwc.stronglyMeasurableAtFilter _ _) hwc.continuousAt).const_add _
  have hθs : ContDiff ℝ ∞ θ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun τ => (hθd τ).differentiableAt, ?_⟩
    have h1 : deriv θ = w := funext fun τ => (hθd τ).deriv
    rw [h1]
    exact hws
  -- read in the frame which turns by the angle, the direction does not move
  let A : ℝ → ℝ := fun τ => u τ * Real.cos (θ τ) + v τ * Real.sin (θ τ)
  let B : ℝ → ℝ := fun τ => v τ * Real.cos (θ τ) - u τ * Real.sin (θ τ)
  have hAd : ∀ τ, HasDerivAt A 0 τ := fun τ => by
    have h1 : HasDerivAt A (deriv u τ * Real.cos (θ τ) + u τ * (-Real.sin (θ τ) * w τ) +
        (deriv v τ * Real.sin (θ τ) + v τ * (Real.cos (θ τ) * w τ))) τ :=
      ((hud τ).mul (hθd τ).cos).add ((hvd τ).mul (hθd τ).sin)
    refine h1.congr_deriv ?_
    show deriv u τ * Real.cos (θ τ) +
      u τ * (-Real.sin (θ τ) * (u τ * deriv v τ - v τ * deriv u τ)) +
      (deriv v τ * Real.sin (θ τ) +
        v τ * (Real.cos (θ τ) * (u τ * deriv v τ - v τ * deriv u τ))) = 0
    linear_combination (Real.cos (θ τ) * u τ + Real.sin (θ τ) * v τ) * horth τ -
      (Real.cos (θ τ) * deriv u τ + Real.sin (θ τ) * deriv v τ) * huv τ
  have hBd : ∀ τ, HasDerivAt B 0 τ := fun τ => by
    have h1 : HasDerivAt B (deriv v τ * Real.cos (θ τ) + v τ * (-Real.sin (θ τ) * w τ) -
        (deriv u τ * Real.sin (θ τ) + u τ * (Real.cos (θ τ) * w τ))) τ :=
      ((hvd τ).mul (hθd τ).cos).sub ((hud τ).mul (hθd τ).sin)
    refine h1.congr_deriv ?_
    show deriv v τ * Real.cos (θ τ) +
      v τ * (-Real.sin (θ τ) * (u τ * deriv v τ - v τ * deriv u τ)) -
      (deriv u τ * Real.sin (θ τ) +
        u τ * (Real.cos (θ τ) * (u τ * deriv v τ - v τ * deriv u τ))) = 0
    linear_combination (Real.cos (θ τ) * v τ - Real.sin (θ τ) * u τ) * horth τ -
      (Real.cos (θ τ) * deriv v τ - Real.sin (θ τ) * deriv u τ) * huv τ
  have hAc : ∀ τ, A τ = A 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun x => (hAd x).differentiableAt) (fun x => (hAd x).deriv) τ 0
  have hBc : ∀ τ, B τ = B 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun x => (hBd x).differentiableAt) (fun x => (hBd x).deriv) τ 0
  -- at the time `0` the frame points along the curve
  have hz₀ : ‖z₀‖ = ρ 0 := Complex.norm_add_mul_I (p 0) (q 0)
  have hz₀ne : z₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at hz₀
    exact (hρpos 0).ne hz₀
  have hθ0 : θ 0 = Complex.arg z₀ := by
    show Complex.arg z₀ + ∫ x in (0 : ℝ)..0, w x = Complex.arg z₀
    rw [intervalIntegral.integral_same, add_zero]
  have hcos0 : Real.cos (θ 0) = u 0 := by
    rw [hθ0, Complex.cos_arg hz₀ne, hz₀]
    show (((p 0 : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ) * Complex.I).re / ρ 0 = p 0 / ρ 0
    simp
  have hsin0 : Real.sin (θ 0) = v 0 := by
    rw [hθ0, Complex.sin_arg, hz₀]
    show (((p 0 : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ) * Complex.I).im / ρ 0 = q 0 / ρ 0
    simp
  have hA0 : A 0 = 1 := by
    show u 0 * Real.cos (θ 0) + v 0 * Real.sin (θ 0) = 1
    rw [hcos0, hsin0]
    linear_combination huv 0
  have hB0 : B 0 = 0 := by
    show v 0 * Real.cos (θ 0) - u 0 * Real.sin (θ 0) = 0
    rw [hcos0, hsin0]
    exact sub_eq_zero.2 (mul_comm _ _)
  refine ⟨θ, hθs, fun τ => ⟨ρ τ, hρpos τ, ?_, ?_⟩⟩
  · have h1 : u τ * Real.cos (θ τ) + v τ * Real.sin (θ τ) = 1 := (hAc τ).trans hA0
    have h2 : v τ * Real.cos (θ τ) - u τ * Real.sin (θ τ) = 0 := (hBc τ).trans hB0
    have h3 : u τ = Real.cos (θ τ) := by
      linear_combination Real.cos (θ τ) * h1 - Real.sin (θ τ) * h2 -
        u τ * Real.sin_sq_add_cos_sq (θ τ)
    rw [← h3]
    show p τ = ρ τ * (p τ / ρ τ)
    rw [mul_div_cancel₀ _ (hρpos τ).ne']
  · have h1 : u τ * Real.cos (θ τ) + v τ * Real.sin (θ τ) = 1 := (hAc τ).trans hA0
    have h2 : v τ * Real.cos (θ τ) - u τ * Real.sin (θ τ) = 0 := (hBc τ).trans hB0
    have h3 : v τ = Real.sin (θ τ) := by
      linear_combination Real.sin (θ τ) * h1 + Real.cos (θ τ) * h2 -
        v τ * Real.sin_sq_add_cos_sq (θ τ)
    rw [← h3]
    show q τ = ρ τ * (q τ / ρ τ)
    rw [mul_div_cancel₀ _ (hρpos τ).ne']

/-- **A closed curve turns a whole number of times.**  A continuous angle of a curve of period
`1` increases by a fixed multiple of the full turn over a period. -/
theorem exists_int_angle_add_one {p q θ : ℝ → ℝ} (hθ : Continuous θ)
    (hpol : ∀ τ, ∃ r : ℝ, 0 < r ∧ p τ = r * Real.cos (θ τ) ∧ q τ = r * Real.sin (θ τ))
    (hper : ∀ τ, p (τ + 1) = p τ ∧ q (τ + 1) = q τ) :
    ∃ k : ℤ, ∀ τ, θ (τ + 1) = θ τ + k * (2 * Real.pi) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hint : ∀ τ ∈ (univ : Set ℝ), ∃ k : ℤ, (θ (τ + 1) - θ τ) / (2 * Real.pi) = k := by
    intro τ _
    obtain ⟨r, hr, hp, hq⟩ := hpol τ
    obtain ⟨r', hr', hp', hq'⟩ := hpol (τ + 1)
    rw [(hper τ).1] at hp'
    rw [(hper τ).2] at hq'
    -- the two radii are the distance to the origin
    have h1 : r ^ 2 = p τ ^ 2 + q τ ^ 2 := by
      rw [hp, hq]
      linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq (θ τ)
    have h2 : r' ^ 2 = p τ ^ 2 + q τ ^ 2 := by
      rw [hp', hq']
      linear_combination (-(r' ^ 2)) * Real.sin_sq_add_cos_sq (θ (τ + 1))
    have hrr : r' = r := (pow_left_inj₀ hr'.le hr.le two_ne_zero).1 (h2.trans h1.symm)
    rw [hrr] at hp' hq'
    have hc : Real.cos (θ (τ + 1)) = Real.cos (θ τ) :=
      mul_left_cancel₀ hr.ne' (hp'.symm.trans hp)
    have hs : Real.sin (θ (τ + 1)) = Real.sin (θ τ) :=
      mul_left_cancel₀ hr.ne' (hq'.symm.trans hq)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by rw [hk, mul_div_cancel_left₀ _ hπ]⟩
  obtain ⟨k, hk⟩ := exists_int_eq_of_isPreconnected
    (f := fun τ => (θ (τ + 1) - θ τ) / (2 * Real.pi)) isPreconnected_univ
    (((hθ.comp (continuous_id.add continuous_const)).sub hθ).div_const _).continuousOn hint
  refine ⟨k, fun τ => ?_⟩
  have h1 := hk τ (mem_univ τ)
  rw [div_eq_iff hπ] at h1
  exact le_antisymm (sub_le_iff_le_add'.1 h1.le) (le_sub_iff_add_le'.1 h1.ge)

/-- **Where the curve points along the positive first axis the angle is a constant multiple of
the full turn**, on a preconnected set of parameters. -/
theorem exists_int_angle_eq_of_isPreconnected {p q θ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hθ : ContinuousOn θ I)
    (hpol : ∀ τ ∈ I, ∃ r : ℝ, 0 < r ∧ p τ = r * Real.cos (θ τ) ∧ q τ = r * Real.sin (θ τ))
    (hpos : ∀ τ ∈ I, 0 < p τ ∧ q τ = 0) :
    ∃ k : ℤ, ∀ τ ∈ I, θ τ = k * (2 * Real.pi) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hint : ∀ τ ∈ I, ∃ k : ℤ, θ τ / (2 * Real.pi) = k := by
    intro τ hτ
    obtain ⟨r, hr, hp, hq⟩ := hpol τ hτ
    obtain ⟨hp0, hq0⟩ := hpos τ hτ
    have hs : Real.sin (θ τ) = 0 := by
      rw [hq0] at hq
      exact (mul_eq_zero.1 hq.symm).resolve_left hr.ne'
    have hc : 0 < Real.cos (θ τ) := by
      rw [hp] at hp0
      exact (mul_pos_iff_of_pos_left hr).1 hp0
    have hc1 : Real.cos (θ τ) = 1 := by
      have h1 := Real.sin_sq_add_cos_sq (θ τ)
      rw [hs] at h1
      nlinarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc1
    exact ⟨k, by rw [← hk, mul_div_cancel_right₀ _ hπ]⟩
  obtain ⟨k, hk⟩ := exists_int_eq_of_isPreconnected hI (hθ.div_const _) hint
  exact ⟨k, fun τ hτ => (div_eq_iff hπ).1 (hk τ hτ)⟩

end Skein
