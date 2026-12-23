/-
The `∞`-smoothing of the kink: a ring isotopic to a round annulus, and its class in the skein
module.
-/
import Canon.Lemmas.Skein.Kink.Chart
import Canon.Lemmas.Skein.Kink.Zigzag
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The `∞`-smoothing of the kink

Smoothing the crossing of the kink in the `∞` direction gives one closed curve which does not go
around the third axis of `ℝ³`.  In the source of the exponential polar covering its band is a
ring around the point `(48, 48, 0)`: in the coordinates `U = x - y` and `W = x + y - 96` it is
the set where the gauge `smoothAbs U - zig (96 + W)` has absolute value at most `1/2`.

The first part of this file shows that the ring is star-shaped about its centre: on each ray
from the centre the gauge is strictly increasing outside a core where it is very negative, so
that it takes each value of `[-3/2, 3/2]` exactly once, at a distance from the centre which
depends smoothly on the ray and on the value.  The second part moves each point of the ring along
its ray: this gives an isotopy of bands to a round annulus, the image of the standard flat
annulus under an affine chart, so the class of the `∞`-smoothing in the skein module of `ℝ³` is
`-(A² + A⁻²) [∅]`.

## Main definitions and results

* `Skein.Kink.gaugeRay a d ρ`: the gauge at the point at distance `ρ` on the ray of direction
  `(a, d)`.
* `Skein.Kink.gaugeRay_lt`, `Skein.Kink.exists_gaugeRay_eq`, `Skein.Kink.eq_ringRadius`: the
  gauge is increasing on rays, and takes each value exactly once.
* `Skein.Kink.ringRad`: the radius of the ring as a function of the variables of its band.
* `Skein.Kink.contDiff_ringRad`: it is smooth.
* `Skein.Kink.deriv_ringRad_snd_pos`, `Skein.Kink.strictMonoOn_ringRad`: it increases across the
  band.
* `Skein.Kink.ringBand u`: the band of the ring at the time `u` of the isotopy.
* `Skein.Kink.isBandFamilyMod_ringBand`: it is a band modulo the lattice of the covering.
* `Skein.Kink.ringSet`, `Skein.Kink.bandSet_ringBand_zero`: the ring, swept out at the time `0`.
* `Skein.Kink.kinkInfty`: the `∞`-smoothing of the kink, a framed knot in `ℝ³`.
* `Skein.Kink.mk_kinkInfty`: its class in the skein module.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein.Kink

/-! ### The derivative of the rounded absolute value -/

/-- The derivative of the rounded absolute value. -/
theorem hasDerivAt_smoothAbs (u : ℝ) :
    HasDerivAt smoothAbs (u * (1 - deriv smoothTransition (2 - u * u)) / smoothAbs u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u * u) (u + u) u := by
    simpa using (hasDerivAt_id u).fun_mul (hasDerivAt_id u)
  have h2 : HasDerivAt (fun u : ℝ => 2 - u * u) (-(u + u)) u := h1.const_sub 2
  have h3 : HasDerivAt (fun u : ℝ => smoothTransition (2 - u * u))
      (deriv smoothTransition (2 - u * u) * -(u + u)) u :=
    (hasDerivAt_smoothTransition _).comp u h2
  have h4 := (h1.fun_add h3).sqrt
    (lt_of_lt_of_le one_pos (one_le_smoothAbs_radicand u)).ne'
  have e : (u + u + deriv smoothTransition (2 - u * u) * -(u + u)) /
      (2 * √(u * u + smoothTransition (2 - u * u))) =
      u * (1 - deriv smoothTransition (2 - u * u)) / smoothAbs u := by
    unfold smoothAbs
    have hpos : 0 < √(u * u + smoothTransition (2 - u * u)) := smoothAbs_pos u
    field_simp
    ring
  rw [e] at h4
  exact h4

/-- Away from the corner, `u` times the derivative of the rounded absolute value at `u` is
`|u|`. -/
theorem mul_deriv_smoothAbs_of_two_le {u : ℝ} (h : 2 ≤ u * u) : u * deriv smoothAbs u = |u| := by
  rw [(hasDerivAt_smoothAbs u).deriv, deriv_smoothTransition_of_nonpos (by linarith),
    smoothAbs_eq_abs h]
  have hu : 0 < |u| := by
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0] at h
      norm_num at h
    · exact abs_pos.2 h0
  rw [sub_zero, mul_one, ← mul_div_assoc, ← abs_mul_abs_self u, mul_div_assoc, div_self hu.ne',
    mul_one]

/-- Everywhere, `u` times the derivative of the rounded absolute value at `u` is at least
`-28`. -/
theorem neg_le_mul_deriv_smoothAbs (u : ℝ) : -28 ≤ u * deriv smoothAbs u := by
  rcases le_or_gt 2 (u * u) with h | h
  · rw [mul_deriv_smoothAbs_of_two_le h]
    linarith [abs_nonneg u]
  · rw [(hasDerivAt_smoothAbs u).deriv]
    have h0 := deriv_smoothTransition_nonneg (2 - u * u)
    have h1 := deriv_smoothTransition_le (2 - u * u)
    have hs := one_le_smoothAbs u
    have e : u * (u * (1 - deriv smoothTransition (2 - u * u)) / smoothAbs u) =
        u * u * (1 - deriv smoothTransition (2 - u * u)) / smoothAbs u := by ring
    rw [e, le_div_iff₀ (by linarith)]
    have hu := mul_self_nonneg u
    nlinarith

/-! ### The zigzag near its maximum -/

/-- The zigzag is at most `96`. -/
theorem zig_le (v : ℝ) : zig v ≤ 96 :=
  (le_abs_self _).trans (abs_zig_le_period v)

/-- Within `32` of its maximum at `96` the zigzag is at least `64`. -/
theorem le_zig_add {w : ℝ} (h : |w| ≤ 32) : 64 ≤ zig (96 + w) := by
  have hw := abs_le.1 h
  rcases le_total w 0 with h0 | h0
  · have hm := monotoneOn_zig (a := 64) (b := 96 + w) ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    rw [zig_of_abs_le (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 64)])] at hm
    exact hm
  · have hm := monotoneOn_zig (a := w - 96) (b := -64) ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)
    rw [zig_of_abs_le (v := -64) (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)])] at hm
    have e := zig_add_int (w - 96) 1
    have e' : w - 96 + 192 * ((1 : ℤ) : ℝ) = 96 + w := by push_cast; ring
    rw [e'] at e
    rw [e]
    norm_num
    linarith

/-- At distance between `32` and `160` from `96` the zigzag is `v ↦ 96 - |v - 96|`. -/
theorem zig_add_of_le {w : ℝ} (h1 : 32 ≤ |w|) (h2 : |w| ≤ 160) : zig (96 + w) = 96 - |w| := by
  rcases le_total w 0 with h0 | h0
  · rw [abs_of_nonpos h0] at h1 h2 ⊢
    rw [zig_of_abs_le (by rw [abs_le]; constructor <;> linarith)]
    ring
  · rw [abs_of_nonneg h0] at h1 h2 ⊢
    have h := zig_of_abs_sub_le (v := 96 + w) (k := 1)
      (by push_cast; rw [abs_le]; constructor <;> linarith)
    rw [h]
    push_cast
    ring

/-- At distance between `32` and `160` from `96` the slope of the zigzag is `1` before `96` and
`-1` after it. -/
theorem mul_sgn_add_of_le {w : ℝ} (h1 : 32 ≤ |w|) (h2 : |w| ≤ 160) :
    w * sgn (96 + w) = -|w| := by
  rcases le_total w 0 with h0 | h0
  · rw [abs_of_nonpos h0] at h1 h2 ⊢
    rw [sgn_of_abs_le (by rw [abs_le]; constructor <;> linarith)]
    ring
  · rw [abs_of_nonneg h0] at h1 h2 ⊢
    have h := sgn_of_abs_sub_le (v := 96 + w) (k := 1)
      (by push_cast; rw [abs_le]; constructor <;> linarith)
    rw [h]
    norm_num

/-- Within `192` of `96` the zigzag increases before `96` and decreases after it. -/
theorem mul_sgn_add_nonpos {w : ℝ} (h : |w| ≤ 192) : w * sgn (96 + w) ≤ 0 := by
  have hw := abs_le.1 h
  rcases le_total w 0 with h0 | h0
  · have := sgn_nonneg (v := 96 + w) (by rw [abs_le]; constructor <;> linarith)
    nlinarith
  · have := sgn_nonpos (v := 96 + w) (by rw [abs_le]; constructor <;> linarith)
    nlinarith

/-! ### The gauge of the ring -/

/-- The gauge of the ring of the `∞`-smoothing along the ray of direction `(a, d)` from its
centre: in the coordinates `U = x - y` and `W = x + y - 96` centred at the centre of the ring,
the ring is the set where the function `smoothAbs U - zig (96 + W)` has absolute value at most
`1/2`, and `gaugeRay a d ρ` is the value of this function at the point `(ρ a, ρ d)`. -/
def gaugeRay (a d ρ : ℝ) : ℝ :=
  smoothAbs (ρ * a) - zig (96 + ρ * d)

/-- The derivative of the gauge along a ray. -/
theorem hasDerivAt_gaugeRay (a d ρ : ℝ) :
    HasDerivAt (gaugeRay a d) (deriv smoothAbs (ρ * a) * a - sgn (96 + ρ * d) * d) ρ := by
  have h1 : HasDerivAt (fun ρ : ℝ => ρ * a) a ρ := by
    simpa using (hasDerivAt_id ρ).mul_const a
  have h2 : HasDerivAt (fun ρ : ℝ => 96 + ρ * d) d ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const d).const_add 96
  have hs : HasDerivAt smoothAbs (deriv smoothAbs (ρ * a)) (ρ * a) :=
    (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
  exact (hs.comp ρ h1).sub ((hasDerivAt_zig _).comp ρ h2)

/-- The gauge increases along the rays, at the points outside the core of the ring. -/
theorem gaugeRay_deriv_pos {a d ρ : ℝ} (hρ : 0 < ρ) (hW : |ρ * d| ≤ 160)
    (hgood : 2 ≤ ρ * a * (ρ * a) ∨ 32 ≤ |ρ * d|) :
    0 < deriv smoothAbs (ρ * a) * a - sgn (96 + ρ * d) * d := by
  have key : 0 < ρ * a * deriv smoothAbs (ρ * a) - ρ * d * sgn (96 + ρ * d) := by
    rcases le_or_gt 2 (ρ * a * (ρ * a)) with h | h
    · rw [mul_deriv_smoothAbs_of_two_le h]
      have h1 := mul_sgn_add_nonpos (w := ρ * d) (by linarith)
      have h2 : 0 < |ρ * a| := by
        rw [abs_pos]
        rintro h0
        rw [h0] at h
        norm_num at h
      linarith
    · have h32 : 32 ≤ |ρ * d| := hgood.resolve_left (not_le.2 h)
      rw [mul_sgn_add_of_le h32 hW]
      have := neg_le_mul_deriv_smoothAbs (ρ * a)
      linarith
  have e : ρ * a * deriv smoothAbs (ρ * a) - ρ * d * sgn (96 + ρ * d) =
      ρ * (deriv smoothAbs (ρ * a) * a - sgn (96 + ρ * d) * d) := by ring
  rw [e] at key
  rcases (mul_pos_iff.1 key) with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd hρ (not_lt.2 h'.le)

/-- A point where the gauge is at least `-2` lies outside the core of the ring. -/
theorem good_of_le_gaugeRay {a d ρ : ℝ} (h : -2 ≤ gaugeRay a d ρ) :
    2 ≤ ρ * a * (ρ * a) ∨ 32 ≤ |ρ * d| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hz := le_zig_add h2.le
  have hs := smoothAbs_le (ρ * a)
  have ha : |ρ * a| < 2 := by
    rw [← abs_mul_abs_self] at h1
    nlinarith [abs_nonneg (ρ * a)]
  unfold gaugeRay at h
  linarith

/-- On a ray from the centre the gauge is strictly increasing from the first point where it is
at least `-2`, up to the distance `100`. -/
theorem gaugeRay_lt {a d ρ₁ ρ₂ : ℝ} (had : a * a + d * d = 2) (h : -2 ≤ gaugeRay a d ρ₁)
    (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 100) : gaugeRay a d ρ₁ < gaugeRay a d ρ₂ := by
  have hmono : StrictMonoOn (gaugeRay a d) (Icc ρ₁ ρ₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x _ => (hasDerivAt_gaugeRay a d x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gaugeRay a d x).deriv]
      have hx0 : 0 < x := h1.trans hx.1
      have hd2 : d * d ≤ 2 := by nlinarith [mul_self_nonneg a]
      have hW : |x * d| ≤ 160 := by
        have hxx : x * x ≤ 100 * 100 := by nlinarith [hx.2]
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        nlinarith [mul_self_nonneg x, mul_self_nonneg d, mul_le_mul hxx hd2 (mul_self_nonneg d)
          (by norm_num : (0 : ℝ) ≤ 100 * 100)]
      refine gaugeRay_deriv_pos hx0 hW ?_
      rcases good_of_le_gaugeRay h with hg | hg
      · left
        have : ρ₁ * ρ₁ ≤ x * x := by nlinarith [hx.1]
        nlinarith [mul_self_nonneg a]
      · right
        rw [abs_mul, abs_of_pos h1] at hg
        rw [abs_mul, abs_of_pos hx0]
        nlinarith [abs_nonneg d, hx.1]
  exact hmono ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12

/-- On every ray from the centre the gauge takes every value in `[-3/2, 3/2]` at a distance less
than `100`. -/
theorem exists_gaugeRay_eq {a d l : ℝ} (had : a * a + d * d = 2) (hl : |l| ≤ 3 / 2) :
    ∃ ρ, 0 < ρ ∧ ρ < 100 ∧ gaugeRay a d ρ = l := by
  have hl' := abs_le.1 hl
  have hc : ContinuousOn (gaugeRay a d) (Icc 0 100) :=
    fun x _ => (hasDerivAt_gaugeRay a d x).continuousAt.continuousWithinAt
  have h0 : gaugeRay a d 0 < l := by
    unfold gaugeRay
    have hz := le_zig_add (w := 0 * d) (by simp)
    have hs := smoothAbs_le (0 * a)
    simp only [zero_mul, abs_zero] at hs hz ⊢
    linarith
  have h100 : l < gaugeRay a d 100 := by
    unfold gaugeRay
    have hs := abs_le_smoothAbs (100 * a)
    have hz := zig_le (96 + 100 * d)
    have hd2 : d * d ≤ 2 := by nlinarith [mul_self_nonneg a]
    have hW : |100 * d| ≤ 160 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith [mul_self_nonneg d]
    have hsum : 141 ≤ |100 * a| + |100 * d| := by
      have hA := abs_nonneg (100 * a)
      have hD := abs_nonneg (100 * d)
      have hsq : |100 * a| * |100 * a| + |100 * d| * |100 * d| = 20000 := by
        rw [abs_mul_abs_self, abs_mul_abs_self]
        linear_combination 10000 * had
      nlinarith
    rcases le_or_gt 32 |100 * d| with h32 | h32
    · rw [zig_add_of_le h32 hW]
      linarith
    · linarith
  obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 100) hc
    ⟨h0.le, h100.le⟩
  refine ⟨ρ, ?_, ?_, hρe⟩
  · rcases hρ.1.eq_or_lt with h | h
    · rw [← h] at hρe
      linarith
    · exact h
  · rcases hρ.2.eq_or_lt with h | h
    · rw [h] at hρe
      linarith
    · exact h

/-- The distance from the centre at which the gauge takes the value `l` on the ray of direction
`(a, d)`. -/
def ringRadius (a d l : ℝ) : ℝ :=
  if h : a * a + d * d = 2 ∧ |l| ≤ 3 / 2 then Classical.choose (exists_gaugeRay_eq h.1 h.2) else 1

/-- On a ray of direction `(a, d)` with `a² + d² = 2`, the distance `ringRadius a d l` lies in
`(0, 100)` and the gauge takes the value `l` there, for `|l| ≤ 3/2`. -/
theorem ringRadius_spec {a d l : ℝ} (had : a * a + d * d = 2) (hl : |l| ≤ 3 / 2) :
    0 < ringRadius a d l ∧ ringRadius a d l < 100 ∧ gaugeRay a d (ringRadius a d l) = l := by
  unfold ringRadius
  rw [dif_pos ⟨had, hl⟩]
  exact Classical.choose_spec (exists_gaugeRay_eq had hl)

/-- The gauge takes the value `l` on a ray at only one point at distance at most `100`. -/
theorem eq_ringRadius {a d l ρ : ℝ} (had : a * a + d * d = 2) (hl : |l| ≤ 3 / 2) (h0 : 0 < ρ)
    (h100 : ρ ≤ 100) (h : gaugeRay a d ρ = l) : ρ = ringRadius a d l := by
  obtain ⟨h1, h2, h3⟩ := ringRadius_spec had hl
  have hl' := abs_le.1 hl
  rcases lt_trichotomy ρ (ringRadius a d l) with hlt | heq | hgt
  · have := gaugeRay_lt had (by rw [h]; linarith) h0 hlt h2.le
    rw [h, h3] at this
    exact absurd this (lt_irrefl _)
  · exact heq
  · have := gaugeRay_lt had (by rw [h3]; linarith) h1 hgt h100
    rw [h, h3] at this
    exact absurd this (lt_irrefl _)

/-! ### The radius of the ring as a function of the variables of its band -/

/-- The coordinate `U = x - y` of the unit vector at the angle `2 π τ`. -/
def dirA (τ : ℝ) : ℝ :=
  cos (2 * π * τ) - sin (2 * π * τ)

/-- The coordinate `W = x + y` of the unit vector at the angle `2 π τ`. -/
def dirD (τ : ℝ) : ℝ :=
  cos (2 * π * τ) + sin (2 * π * τ)

/-- The vector `(dirA τ, dirD τ)` has squared length `2`. -/
theorem dir_sq (τ : ℝ) : dirA τ * dirA τ + dirD τ * dirD τ = 2 := by
  unfold dirA dirD
  have h := sin_sq_add_cos_sq (2 * π * τ)
  linear_combination 2 * h

/-- The function `dirA` is smooth. -/
theorem contDiff_dirA : ContDiff ℝ ∞ dirA :=
  (contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
    (contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- The function `dirD` is smooth. -/
theorem contDiff_dirD : ContDiff ℝ ∞ dirD :=
  (contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- A smooth function with values in `[-3, 3]` which is the identity on `[-2, 2]`. -/
def clamp (s : ℝ) : ℝ :=
  3 * triangleWave (s / 3)

/-- The clamp is smooth. -/
theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  contDiff_const.mul (contDiff_triangleWave.comp (contDiff_id.div_const 3))

/-- The clamp takes its values in `[-3, 3]`. -/
theorem abs_clamp_le (s : ℝ) : |clamp s| ≤ 3 := by
  unfold clamp
  obtain ⟨k, hk⟩ := exists_int_abs_sub_two_mul_le (s / 3)
  have h := triangleWave_add_int (s / 3 - 2 * k) k
  rw [sub_add_cancel] at h
  rw [h, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [abs_triangleWave_le (s / 3 - 2 * k)]

/-- The clamp is the identity on `[-2, 2]`. -/
theorem clamp_of_abs_le {s : ℝ} (h : |s| ≤ 2) : clamp s = s := by
  unfold clamp
  rw [triangleWave_of_abs_le]
  · ring
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
    linarith

/-- The clamp has derivative `1` on `[-2, 2]`. -/
theorem hasDerivAt_clamp {s : ℝ} (h : |s| ≤ 2) : HasDerivAt clamp 1 s := by
  have h1 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) s := (hasDerivAt_id s).div_const 3
  have h2 := ((hasDerivAt_triangleWave (s / 3)).comp s h1).const_mul 3
  rw [squareWave_of_abs_le (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
    linarith)] at h2
  have e : (3 : ℝ) * (1 * (1 / 3)) = 1 := by norm_num
  rw [e] at h2
  exact h2

/-- Half the clamp takes its values in `[-3/2, 3/2]`. -/
theorem abs_clamp_div_two_le (s : ℝ) : |clamp s / 2| ≤ 3 / 2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_clamp_le s]

/-- The radius of the ring of the `∞`-smoothing as a function of the variables `(τ, s)` of its
band: the distance from the centre of the point of the ray at the angle `2 π τ` where the gauge
takes the value `clamp s / 2`, which is `s / 2` on the band. -/
def ringRad (q : ℝ × ℝ) : ℝ :=
  ringRadius (dirA q.1) (dirD q.1) (clamp q.2 / 2)

/-- The radius of the ring is positive. -/
theorem ringRad_pos (q : ℝ × ℝ) : 0 < ringRad q :=
  (ringRadius_spec (dir_sq q.1) (abs_clamp_div_two_le q.2)).1

/-- The radius of the ring is less than `100`. -/
theorem ringRad_lt (q : ℝ × ℝ) : ringRad q < 100 :=
  (ringRadius_spec (dir_sq q.1) (abs_clamp_div_two_le q.2)).2.1

/-- At the distance `ringRad (τ, s)` on the ray at the angle `2 π τ` the gauge takes the value
`clamp s / 2`. -/
theorem gaugeRay_ringRad (q : ℝ × ℝ) :
    gaugeRay (dirA q.1) (dirD q.1) (ringRad q) = clamp q.2 / 2 :=
  (ringRadius_spec (dir_sq q.1) (abs_clamp_div_two_le q.2)).2.2

/-- At the points of the ring the gauge increases along the rays. -/
theorem gaugeRay_deriv_pos_ringRad (q : ℝ × ℝ) :
    0 < deriv smoothAbs (ringRad q * dirA q.1) * dirA q.1 -
      sgn (96 + ringRad q * dirD q.1) * dirD q.1 := by
  have hpos := ringRad_pos q
  have hlt := ringRad_lt q
  have hd2 : dirD q.1 * dirD q.1 ≤ 2 := by nlinarith [mul_self_nonneg (dirA q.1), dir_sq q.1]
  have hW : |ringRad q * dirD q.1| ≤ 160 := by
    have hxx : ringRad q * ringRad q ≤ 100 * 100 := by nlinarith
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [mul_self_nonneg (ringRad q), mul_self_nonneg (dirD q.1),
      mul_le_mul hxx hd2 (mul_self_nonneg (dirD q.1)) (by norm_num : (0 : ℝ) ≤ 100 * 100)]
  refine gaugeRay_deriv_pos hpos hW (good_of_le_gaugeRay ?_)
  rw [gaugeRay_ringRad]
  linarith [(abs_le.1 (abs_clamp_div_two_le q.2)).1]

/-- The radius of the ring is a smooth function of the variables of the band. -/
theorem contDiff_ringRad : ContDiff ℝ ∞ ringRad := by
  have hf : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ =>
      gaugeRay (dirA x.1.1) (dirD x.1.1) x.2 - clamp x.1.2 / 2 := by
    unfold gaugeRay
    have h11 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => x.1.1 := contDiff_fst.comp contDiff_fst
    have h12 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => x.1.2 := contDiff_snd.comp contDiff_fst
    exact ((contDiff_smoothAbs.comp (contDiff_snd.mul (contDiff_dirA.comp h11))).sub
      (contDiff_zig.comp (contDiff_const.add (contDiff_snd.mul (contDiff_dirD.comp h11))))).sub
      ((contDiff_clamp.comp h12).div_const 2)
  rw [contDiff_iff_contDiffAt]
  intro q
  refine contDiffAt_of_eventually_root (f := fun x : (ℝ × ℝ) × ℝ =>
    gaugeRay (dirA x.1.1) (dirD x.1.1) x.2 - clamp x.1.2 / 2) (by simp) hf.contDiffAt ?_ ?_ ?_
  · have hder : HasDerivAt (fun t : ℝ => gaugeRay (dirA q.1) (dirD q.1) t - clamp q.2 / 2)
        (deriv smoothAbs (ringRad q * dirA q.1) * dirA q.1 -
          sgn (96 + ringRad q * dirD q.1) * dirD q.1) (ringRad q) :=
      (hasDerivAt_gaugeRay _ _ _).sub_const _
    have hγ : HasDerivAt (fun t : ℝ => (q, t)) ((0 : ℝ × ℝ), (1 : ℝ)) (ringRad q) :=
      (hasDerivAt_const (ringRad q) q).prodMk (hasDerivAt_id (ringRad q))
    have hcomp := (hf.differentiable (by simp) (q, ringRad q)).hasFDerivAt.comp_hasDerivAt
      (ringRad q) hγ
    rw [hcomp.unique hder]
    exact (gaugeRay_deriv_pos_ringRad q).ne'
  · simp only
    rw [gaugeRay_ringRad, sub_self]
  · have hopen : IsOpen {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 < 100} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    filter_upwards [hopen.mem_nhds (show (q, ringRad q) ∈ {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 < 100}
      from ⟨ringRad_pos q, ringRad_lt q⟩)] with p hp hp0
    exact eq_ringRadius (dir_sq _) (abs_clamp_div_two_le _) hp.1 hp.2.le (by linarith)

/-- On the band the radius of the ring has positive derivative across the band. -/
theorem deriv_ringRad_snd_pos (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    0 < deriv (fun t => ringRad (τ, t)) s := by
  have hd : HasDerivAt (fun t => ringRad (τ, t)) (deriv (fun t => ringRad (τ, t)) s) s :=
    ((contDiff_ringRad.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      s).hasDerivAt
  have h1 : HasDerivAt (fun t => gaugeRay (dirA τ) (dirD τ) (ringRad (τ, t)))
      ((deriv smoothAbs (ringRad (τ, s) * dirA τ) * dirA τ -
        sgn (96 + ringRad (τ, s) * dirD τ) * dirD τ) * deriv (fun t => ringRad (τ, t)) s) s :=
    (hasDerivAt_gaugeRay _ _ _).comp s hd
  have h2 : HasDerivAt (fun t => gaugeRay (dirA τ) (dirD τ) (ringRad (τ, t))) (1 / 2) s := by
    have e : (fun t => gaugeRay (dirA τ) (dirD τ) (ringRad (τ, t))) = fun t => clamp t / 2 :=
      funext fun t => gaugeRay_ringRad (τ, t)
    rw [e]
    exact (hasDerivAt_clamp (by linarith)).div_const 2
  have h3 := h1.unique h2
  have hpos := gaugeRay_deriv_pos_ringRad (τ, s)
  simp only at hpos
  by_contra hcon
  push Not at hcon
  nlinarith

/-- On the band the radius of the ring is strictly increasing across the band. -/
theorem strictMonoOn_ringRad (τ : ℝ) : StrictMonoOn (fun t => ringRad (τ, t)) (Icc (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (contDiff_ringRad.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact deriv_ringRad_snd_pos τ (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

/-! ### The band of the ring and its isotopy to a round annulus -/

/-- The radius of the ring of the `∞`-smoothing at the time `u` of its isotopy to a round
annulus: the straight-line interpolation between the radius of the ring and the radius
`4 (3/2 + s/2)` of the round annulus between the circles of radii `4` and `8`. -/
def ringRadAt (u : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - u) * ringRad q + u * (4 * (3 / 2 + q.2 / 2))

/-- The band of the `∞`-smoothing of the kink at the time `u` of its isotopy to a round annulus,
in the source of the exponential polar covering: the point `(τ, s)` is sent to the point at the
distance `ringRadAt u (τ, s)` from the centre `(48, 48, 0)`, at the angle `2 π τ`, in the plane
`z = 0`. -/
def ringBand (u : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[48 + ringRadAt u q * cos (2 * π * q.1), 48 + ringRadAt u q * sin (2 * π * q.1), 0]

/-- The first coordinate of a point of the band of the ring. -/
theorem ringBand_apply_zero (u : ℝ) (q : ℝ × ℝ) :
    ringBand u q 0 = 48 + ringRadAt u q * cos (2 * π * q.1) := by
  simp [ringBand]

/-- The second coordinate of a point of the band of the ring. -/
theorem ringBand_apply_one (u : ℝ) (q : ℝ × ℝ) :
    ringBand u q 1 = 48 + ringRadAt u q * sin (2 * π * q.1) := by
  simp [ringBand]

/-- The band of the ring lies in the plane `z = 0`. -/
theorem ringBand_apply_two (u : ℝ) (q : ℝ × ℝ) : ringBand u q 2 = 0 := by
  simp [ringBand]

/-- The coordinate `U = x - y` of a point of the band of the ring. -/
theorem ringBand_sub (u : ℝ) (q : ℝ × ℝ) :
    ringBand u q 0 - ringBand u q 1 = ringRadAt u q * dirA q.1 := by
  rw [ringBand_apply_zero, ringBand_apply_one]
  unfold dirA
  ring

/-- The coordinate `x + y` of a point of the band of the ring. -/
theorem ringBand_add (u : ℝ) (q : ℝ × ℝ) :
    ringBand u q 0 + ringBand u q 1 = 96 + ringRadAt u q * dirD q.1 := by
  rw [ringBand_apply_zero, ringBand_apply_one]
  unfold dirD
  ring

/-- At the time `0` the radius is the radius of the ring. -/
theorem ringRadAt_zero (q : ℝ × ℝ) : ringRadAt 0 q = ringRad q := by
  unfold ringRadAt
  ring

/-- The radius of the ring is invariant under the integer shifts of the variable along the
band. -/
theorem ringRad_add_int (τ s : ℝ) (k : ℤ) : ringRad (τ + k, s) = ringRad (τ, s) := by
  unfold ringRad dirA dirD
  have e : 2 * π * (τ + k) = 2 * π * τ + k * (2 * π) := by ring
  simp only [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The radius at the time `u` is invariant under the integer shifts of the variable along the
band. -/
theorem ringRadAt_add_int (u τ s : ℝ) (k : ℤ) : ringRadAt u (τ + k, s) = ringRadAt u (τ, s) := by
  unfold ringRadAt
  rw [ringRad_add_int]

/-- The radius at the time `u` is jointly smooth. -/
theorem contDiff_ringRadAt : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ringRadAt p.1 p.2 := by
  unfold ringRadAt
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).mul (contDiff_ringRad.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_const.mul (contDiff_const.add (hs.div_const 2))))

/-- The radius at a given time `u` is smooth. -/
theorem contDiff_ringRadAt_apply (u : ℝ) : ContDiff ℝ ∞ (ringRadAt u) :=
  contDiff_ringRadAt.comp (contDiff_const.prodMk contDiff_id)

/-- The band of the ring at the time `u` is jointly smooth. -/
theorem contDiff_ringBand : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ringBand p.1 p.2 := by
  rw [contDiff_euclidean]
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * π * p.2.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ringBand_apply_zero]
    exact contDiff_const.add (contDiff_ringRadAt.mul (contDiff_cos.comp ht))
  · simp only [Fin.mk_one, ringBand_apply_one]
    exact contDiff_const.add (contDiff_ringRadAt.mul (contDiff_sin.comp ht))
  · simp only [Fin.reduceFinMk, ringBand_apply_two]
    exact contDiff_const

/-- The band of the ring at a given time `u` is smooth. -/
theorem contDiff_ringBand_apply (u : ℝ) : ContDiff ℝ ∞ (ringBand u) :=
  contDiff_ringBand.comp (contDiff_const.prodMk contDiff_id)

/-- On the band the radius at the time `u` is positive. -/
theorem ringRadAt_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hs : |q.2| ≤ 1) :
    0 < ringRadAt u q := by
  unfold ringRadAt
  have h1 := ringRad_pos q
  have hs' := abs_le.1 hs
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have : 0 ≤ (1 - u) * ringRad q := mul_nonneg (by linarith [hu.2]) h1.le
    have : 0 < u * (4 * (3 / 2 + q.2 / 2)) := mul_pos h (by linarith)
    linarith

/-- On the band the ring stays within `191/2` of the line `x + y = 96`. -/
theorem abs_ringRad_mul_dirD_le {q : ℝ × ℝ} (hs : |q.2| ≤ 1) :
    |ringRad q * dirD q.1| ≤ 191 / 2 := by
  have hpos := ringRad_pos q
  have hlt := ringRad_lt q
  have hd2 : dirD q.1 * dirD q.1 ≤ 2 := by nlinarith [mul_self_nonneg (dirA q.1), dir_sq q.1]
  have hW : |ringRad q * dirD q.1| ≤ 160 := by
    have hxx : ringRad q * ringRad q ≤ 100 * 100 := by nlinarith
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [mul_self_nonneg (ringRad q), mul_self_nonneg (dirD q.1),
      mul_le_mul hxx hd2 (mul_self_nonneg (dirD q.1)) (by norm_num : (0 : ℝ) ≤ 100 * 100)]
  rcases le_or_gt 32 |ringRad q * dirD q.1| with h32 | h32
  · have hg := gaugeRay_ringRad q
    unfold gaugeRay at hg
    rw [zig_add_of_le h32 hW, clamp_of_abs_le (by linarith)] at hg
    have h1 := one_le_smoothAbs (ringRad q * dirA q.1)
    have := (abs_le.1 hs).2
    linarith
  · linarith

/-- On the band, at every time, the ring stays within `191/2` of the line `x + y = 96`. -/
theorem abs_ringRadAt_mul_dirD_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hs : |q.2| ≤ 1) : |ringRadAt u q * dirD q.1| ≤ 191 / 2 := by
  have h1 := abs_ringRad_mul_dirD_le hs
  have hd2 : dirD q.1 * dirD q.1 ≤ 2 := by nlinarith [mul_self_nonneg (dirA q.1), dir_sq q.1]
  have hd : |dirD q.1| ≤ 3 / 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hs' := abs_le.1 hs
  have e : ringRadAt u q * dirD q.1 =
      (1 - u) * (ringRad q * dirD q.1) + u * (4 * (3 / 2 + q.2 / 2) * dirD q.1) := by
    unfold ringRadAt
    ring
  have h2 : |4 * (3 / 2 + q.2 / 2) * dirD q.1| ≤ 12 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * (3 / 2 + q.2 / 2))]
    nlinarith [abs_nonneg (dirD q.1)]
  rw [e]
  calc |(1 - u) * (ringRad q * dirD q.1) + u * (4 * (3 / 2 + q.2 / 2) * dirD q.1)|
      ≤ |(1 - u) * (ringRad q * dirD q.1)| + |u * (4 * (3 / 2 + q.2 / 2) * dirD q.1)| :=
        abs_add_le _ _
    _ = (1 - u) * |ringRad q * dirD q.1| + u * |4 * (3 / 2 + q.2 / 2) * dirD q.1| := by
        have e1 : |(1 - u) * (ringRad q * dirD q.1)| = (1 - u) * |ringRad q * dirD q.1| := by
          rw [abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
        have e2 : |u * (4 * (3 / 2 + q.2 / 2) * dirD q.1)| =
            u * |4 * (3 / 2 + q.2 / 2) * dirD q.1| := by
          rw [abs_mul, abs_of_nonneg hu.1]
        rw [e1, e2]
    _ ≤ (1 - u) * (191 / 2) + u * 12 := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
        have := mul_le_mul_of_nonneg_left h2 hu.1
        linarith
    _ ≤ 191 / 2 := by nlinarith [hu.1, hu.2]

/-- On the band the radius at the time `u` is strictly increasing across the band. -/
theorem ringRadAt_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) {s s' : ℝ} (hs : -1 ≤ s)
    (hss : s < s') (hs' : s' ≤ 1) : ringRadAt u (τ, s) < ringRadAt u (τ, s') := by
  unfold ringRadAt
  have h := strictMonoOn_ringRad τ (a := s) (b := s') ⟨hs, by linarith⟩ ⟨by linarith, hs'⟩ hss
  simp only at h ⊢
  rcases hu.2.eq_or_lt with h1 | h1
  · rw [h1]
    linarith
  · have : (1 - u) * ringRad (τ, s) < (1 - u) * ringRad (τ, s') :=
      mul_lt_mul_of_pos_left h (by linarith)
    have : u * (4 * (3 / 2 + s / 2)) ≤ u * (4 * (3 / 2 + s' / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hu.1
    linarith

/-- The differential of the band of the ring at the time `u` is injective on the band. -/
theorem injective_fderiv_ringBand {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) : Function.Injective (fderiv ℝ (ringBand u) (τ, s)) := by
  have hb : DifferentiableAt ℝ (ringBand u) (τ, s) :=
    (contDiff_ringBand_apply u).differentiable (by simp) _
  have hP : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 0 - 48, p 1 - 48) := by
    have h0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 0 : ℝ) :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    have h1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℝ) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    exact (h0.sub_const 48).prodMk (h1.sub_const 48)
  refine injective_fderiv_of_comp (P := fun p : EuclideanSpace ℝ (Fin 3) => (p 0 - 48, p 1 - 48))
    (hP _) hb ?_
  have hcomp : (fun p : EuclideanSpace ℝ (Fin 3) => (p 0 - 48, p 1 - 48)) ∘ ringBand u =
      fun q : ℝ × ℝ => (ringRadAt u q * cos (2 * π * q.1), ringRadAt u q * sin (2 * π * q.1)) := by
    funext q
    simp only [Function.comp_apply, ringBand_apply_zero, ringBand_apply_one]
    ext <;> simp
  rw [hcomp]
  have hrad := contDiff_ringRadAt_apply u
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      (ringRadAt u q * cos (2 * π * q.1), ringRadAt u q * sin (2 * π * q.1))) (τ, s) := by
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.1 := contDiff_const.mul contDiff_fst
    exact ((hrad.mul (contDiff_cos.comp hc)).prodMk
      (hrad.mul (contDiff_sin.comp hc))).differentiable
      (by simp) _
  -- the partial derivatives of the radius
  have hτ : HasDerivAt (fun t => ringRadAt u (t, s)) (deriv (fun t => ringRadAt u (t, s)) τ) τ :=
    ((hrad.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) τ).hasDerivAt
  have hs1 : HasDerivAt (fun t => ringRad (τ, t)) (deriv (fun t => ringRad (τ, t)) s) s :=
    ((contDiff_ringRad.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      s).hasDerivAt
  have hs2 : HasDerivAt (fun t => ringRadAt u (τ, t))
      ((1 - u) * deriv (fun t => ringRad (τ, t)) s + u * (4 * (1 / 2))) s := by
    unfold ringRadAt
    have h4 : HasDerivAt (fun t : ℝ => 4 * (3 / 2 + t / 2)) (4 * (1 / 2)) s :=
      (((hasDerivAt_id s).div_const 2).const_add (3 / 2)).const_mul 4
    exact (hs1.const_mul (1 - u)).add (h4.const_mul u)
  have hDs : 0 < (1 - u) * deriv (fun t => ringRad (τ, t)) s + u * (4 * (1 / 2)) := by
    have h1 := deriv_ringRad_snd_pos τ hs
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have : 0 ≤ (1 - u) * deriv (fun t => ringRad (τ, t)) s :=
        mul_nonneg (by linarith [hu.2]) h1.le
      linarith
  have hcos : HasDerivAt (fun t : ℝ => cos (2 * π * t)) (-sin (2 * π * τ) * (2 * π)) τ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * π)
    exact (hasDerivAt_cos _).comp τ h1
  have hsin : HasDerivAt (fun t : ℝ => sin (2 * π * t)) (cos (2 * π * τ) * (2 * π)) τ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * π)
    exact (hasDerivAt_sin _).comp τ h1
  have hA := (hτ.fun_mul hcos).prodMk (hτ.fun_mul hsin)
  have hB := (hs2.mul_const (cos (2 * π * τ))).prodMk (hs2.mul_const (sin (2 * π * τ)))
  refine injective_fderiv_of_partials hd hA hB ?_
  have hr := ringRadAt_pos hu (q := (τ, s)) hs
  have hcs := sin_sq_add_cos_sq (2 * π * τ)
  have hpi := pi_pos
  simp only
  intro h0
  have : ringRadAt u (τ, s) * (2 * π) *
      ((1 - u) * deriv (fun t => ringRad (τ, t)) s + u * (4 * (1 / 2))) = 0 := by
    linear_combination (-(ringRadAt u (τ, s) * (2 * π) *
      ((1 - u) * deriv (fun t => ringRad (τ, t)) s + u * (4 * (1 / 2))))) * hcs - h0
  have hpos : 0 < ringRadAt u (τ, s) * (2 * π) *
      ((1 - u) * deriv (fun t => ringRad (τ, t)) s + u * (4 * (1 / 2))) := by positivity
  linarith

/-- Two points of the band of the ring differ by an element of the lattice only if they have the
same coordinate across the band and their coordinates along the band differ by an integer. -/
theorem ringBand_sub_mem_lattice {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ s τ' s' : ℝ}
    (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (h : ringBand u (τ, s) - ringBand u (τ', s') ∈ lattice) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨k, h0, h1, -⟩ := (mem_lattice_iff _).1 h
  simp only [PiLp.sub_apply] at h0 h1
  have hW := abs_le.1 (abs_ringRadAt_mul_dirD_le hu (q := (τ, s)) hs)
  have hW' := abs_le.1 (abs_ringRadAt_mul_dirD_le hu (q := (τ', s')) hs')
  have hadd := ringBand_add u (τ, s)
  have hadd' := ringBand_add u (τ', s')
  simp only at hW hW' hadd hadd'
  -- the two points are equal
  have hk : k = 0 := by
    have h192 : ringRadAt u (τ, s) * dirD τ - ringRadAt u (τ', s') * dirD τ' = 192 * k := by
      linarith
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have : |k| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.1 this
  rw [hk] at h0 h1
  simp only [Int.cast_zero, mul_zero] at h0 h1
  rw [ringBand_apply_zero, ringBand_apply_zero] at h0
  rw [ringBand_apply_one, ringBand_apply_one] at h1
  simp only at h0 h1
  have hr := ringRadAt_pos hu (q := (τ, s)) hs
  have hr' := ringRadAt_pos hu (q := (τ', s')) hs'
  have hcs := sin_sq_add_cos_sq (2 * π * τ)
  have hcs' := sin_sq_add_cos_sq (2 * π * τ')
  have hc : ringRadAt u (τ, s) * cos (2 * π * τ) = ringRadAt u (τ', s') * cos (2 * π * τ') := by
    linarith
  have hsn : ringRadAt u (τ, s) * sin (2 * π * τ) = ringRadAt u (τ', s') * sin (2 * π * τ') := by
    linarith
  have hsq : ringRadAt u (τ, s) ^ 2 = ringRadAt u (τ', s') ^ 2 := by
    have e1 : ringRadAt u (τ, s) ^ 2 = (ringRadAt u (τ, s) * cos (2 * π * τ)) ^ 2 +
        (ringRadAt u (τ, s) * sin (2 * π * τ)) ^ 2 := by
      linear_combination (-(ringRadAt u (τ, s) ^ 2)) * hcs
    rw [e1, hc, hsn]
    linear_combination (ringRadAt u (τ', s') ^ 2) * hcs'
  have hrr : ringRadAt u (τ, s) = ringRadAt u (τ', s') := by nlinarith
  rw [hrr] at hc hsn
  have hcos : cos (2 * π * τ) = cos (2 * π * τ') := mul_left_cancel₀ hr'.ne' hc
  have hsin : sin (2 * π * τ) = sin (2 * π * τ') := mul_left_cancel₀ hr'.ne' hsn
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hpi := pi_pos
  have hτ : τ = τ' + j := by
    have : 2 * π * (τ - τ') = 2 * π * j := by linarith
    have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this
    linarith
  have hrr2 : ringRadAt u (τ', s) = ringRadAt u (τ', s') := by
    rw [← hrr, hτ, ringRadAt_add_int]
  have hs1 := abs_le.1 hs
  have hs2 := abs_le.1 hs'
  refine ⟨?_, -j, by rw [hτ]; push_cast; ring⟩
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd hrr2 (ringRadAt_lt hu τ' hs1.1 hlt hs2.2).ne
  · exact heq
  · exact absurd hrr2 (ringRadAt_lt hu τ' hs2.1 hgt hs1.2).ne'

/-- At every time in `[0, 1]` the band of the ring is a band modulo the lattice. -/
theorem isBandFamilyMod_ringBand {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamilyMod lattice fun _ : Fin 1 => ringBand u := by
  refine ⟨fun _ => contDiff_ringBand_apply u, fun _ τ s => ?_,
    fun _ τ _ hs => injective_fderiv_ringBand hu τ hs,
    fun i j _ _ _ _ hs hs' h => ⟨Subsingleton.elim i j, ringBand_sub_mem_lattice hu hs hs' h⟩⟩
  have e : ringBand u (τ + 1, s) = ringBand u (τ, s) := by
    have h1 := ringRadAt_add_int u τ s 1
    simp only [Int.cast_one] at h1
    unfold ringBand
    simp only
    rw [h1, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  show ringBand u (τ + 1, s) - ringBand u (τ, s) ∈ lattice
  rw [e, sub_self]
  exact lattice.zero_mem

/-- The ring of the `∞`-smoothing in the source of the exponential polar covering: the part of
the plane `z = 0`, between the lines `x + y = 0` and `x + y = 192`, where
`smoothAbs (x - y) - zig (x + y)` has absolute value at most `1/2`. -/
def ringSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |smoothAbs (p 0 - p 1) - zig (p 0 + p 1)| ≤ 1 / 2 ∧ |p 0 + p 1 - 96| ≤ 96}

/-- At the time `0` the band of the ring sweeps out the ring. -/
theorem bandSet_ringBand_zero : bandSet (fun _ : Fin 1 => ringBand 0) = ringSet := by
  ext p
  constructor
  · rintro ⟨-, τ, s, hs, rfl⟩
    have hg := gaugeRay_ringRad (τ, s)
    unfold gaugeRay at hg
    simp only at hg
    rw [clamp_of_abs_le (by linarith)] at hg
    refine ⟨ringBand_apply_two _ _, ?_, ?_⟩
    · rw [ringBand_sub, ringBand_add, ringRadAt_zero, hg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [ringBand_add, ringRadAt_zero]
      have := abs_ringRad_mul_dirD_le (q := (τ, s)) hs
      simp only at this
      have e : 96 + ringRad (τ, s) * dirD τ - 96 = ringRad (τ, s) * dirD τ := by ring
      rw [e]
      linarith
  · rintro ⟨h2, hg, hV⟩
    have hpi := pi_pos
    set z : ℂ := ⟨p 0 - 48, p 1 - 48⟩ with hz
    have hnorm : ‖z‖ ^ 2 = (p 0 - 48) * (p 0 - 48) + (p 1 - 48) * (p 1 - 48) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz0 : z ≠ 0 := by
      intro h0
      have hre : p 0 - 48 = 0 := congrArg Complex.re h0
      have him : p 1 - 48 = 0 := congrArg Complex.im h0
      have e1 : p 0 - p 1 = 0 := by linarith
      have e2 : p 0 + p 1 = 96 := by linarith
      rw [e1, e2] at hg
      have h64 : 64 ≤ zig 96 := by simpa using le_zig_add (w := 0) (by simp)
      have h1 := smoothAbs_le 0
      simp only [abs_zero, zero_add] at h1
      have := (abs_le.1 hg).1
      linarith
    have hρ : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hcos : cos (2 * π * (Complex.arg z / (2 * π))) = (p 0 - 48) / ‖z‖ := by
      have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
      rw [e, Complex.cos_arg hz0]
    have hsin : sin (2 * π * (Complex.arg z / (2 * π))) = (p 1 - 48) / ‖z‖ := by
      have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
      rw [e, Complex.sin_arg]
    have hA : ‖z‖ * dirA (Complex.arg z / (2 * π)) = p 0 - p 1 := by
      unfold dirA
      rw [hcos, hsin]
      field_simp
      ring
    have hD : ‖z‖ * dirD (Complex.arg z / (2 * π)) = p 0 + p 1 - 96 := by
      unfold dirD
      rw [hcos, hsin]
      field_simp
      ring
    have hgauge : gaugeRay (dirA (Complex.arg z / (2 * π))) (dirD (Complex.arg z / (2 * π))) ‖z‖ =
        smoothAbs (p 0 - p 1) - zig (p 0 + p 1) := by
      unfold gaugeRay
      rw [hA, hD]
      congr 2
      ring
    have hs : |2 * (smoothAbs (p 0 - p 1) - zig (p 0 + p 1))| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hclamp : clamp (2 * (smoothAbs (p 0 - p 1) - zig (p 0 + p 1))) / 2 =
        smoothAbs (p 0 - p 1) - zig (p 0 + p 1) := by
      rw [clamp_of_abs_le (by linarith)]
      ring
    have h100 : ‖z‖ ≤ 100 := by
      have hU : |p 0 - p 1| ≤ 193 / 2 := by
        have h1 := abs_le_smoothAbs (p 0 - p 1)
        have h2 := zig_le (p 0 + p 1)
        have := (abs_le.1 hg).2
        linarith
      have hU2 : (p 0 - p 1) * (p 0 - p 1) ≤ 193 / 2 * (193 / 2) := by
        rw [← abs_mul_abs_self]
        exact mul_self_le_mul_self (abs_nonneg _) hU
      have hW2 : (p 0 + p 1 - 96) * (p 0 + p 1 - 96) ≤ 96 * 96 := by
        rw [← abs_mul_abs_self]
        exact mul_self_le_mul_self (abs_nonneg _) hV
      have : ‖z‖ ^ 2 ≤ 100 ^ 2 := by
        rw [hnorm]
        nlinarith
      exact (pow_le_pow_iff_left₀ hρ.le (by norm_num) two_ne_zero).1 this
    have hrad : ‖z‖ = ringRad (Complex.arg z / (2 * π),
        2 * (smoothAbs (p 0 - p 1) - zig (p 0 + p 1))) :=
      eq_ringRadius (dir_sq _) (abs_clamp_div_two_le _) hρ h100 (by rw [hgauge, hclamp])
    refine ⟨0, Complex.arg z / (2 * π), 2 * (smoothAbs (p 0 - p 1) - zig (p 0 + p 1)), hs, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, ringBand_apply_zero, ringRadAt_zero]
      rw [← hrad, hcos]
      field_simp
      ring
    · simp only [Fin.mk_one, ringBand_apply_one, ringRadAt_zero]
      rw [← hrad, hsin]
      field_simp
      ring
    · simp only [Fin.reduceFinMk, ringBand_apply_two, h2]

/-- The centre of the ring of the `∞`-smoothing. -/
def ringCentre : EuclideanSpace ℝ (Fin 3) :=
  !₂[48, 48, 0]

/-- At the time `1` the band of the ring is the standard flat annulus, scaled by `4` and moved
to the centre of the ring. -/
theorem ringBand_one (q : ℝ × ℝ) : ringBand 1 q = ringCentre + (4 : ℝ) • tiltedBand 0 q := by
  ext i
  fin_cases i
  · simp [ringBand, ringRadAt, ringCentre, tiltedBand]
    ring
  · simp [ringBand, ringRadAt, ringCentre, tiltedBand]
    ring
  · simp [ringBand, ringCentre, tiltedBand]

/-- At the time `1` the band of the ring sweeps out a round annulus. -/
theorem bandSet_ringBand_one :
    bandSet (fun _ : Fin 1 => ringBand 1) =
      (fun p : EuclideanSpace ℝ (Fin 3) => ringCentre + (4 : ℝ) • p) '' standardAnnulus := by
  have h := bandSet_comp (fun p : EuclideanSpace ℝ (Fin 3) => ringCentre + (4 : ℝ) • p)
    (fun _ : Fin 1 => tiltedBand 0)
  rw [bandSet_tiltedBand_zero] at h
  rw [← h]
  congr 1
  funext i q
  exact ringBand_one q

/-- The `∞`-smoothing of the kink: the framed knot in `ℝ³` which is the image of the ring under
the exponential polar covering. -/
def kinkInfty : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link (isBandFamilyMod_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩)

/-- The carrier of the `∞`-smoothing of the kink is the image of the ring under the covering. -/
theorem coe_kinkInfty : (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) = cover '' ringSet := by
  show cover '' bandSet (fun _ : Fin 1 => ringBand 0) = _
  rw [bandSet_ringBand_zero]

/-- The framed knot in `ℝ³` which is the image of a round annulus about the centre of the ring
under the exponential polar covering. -/
def roundRing : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link (isBandFamilyMod_ringBand (u := 1) ⟨zero_le_one, le_rfl⟩)

/-- The carrier of the round ring is the image under the covering of the standard flat annulus
scaled by `4` and moved to the centre of the ring. -/
theorem coe_roundRing :
    (roundRing : Set (EuclideanSpace ℝ (Fin 3))) =
      cover '' ((fun p : EuclideanSpace ℝ (Fin 3) => ringCentre + (4 : ℝ) • p) ''
        standardAnnulus) := by
  show cover '' bandSet (fun _ : Fin 1 => ringBand 1) = _
  rw [bandSet_ringBand_one]

/-- The `∞`-smoothing of the kink is isotopic to the image of the round annulus. -/
theorem isotopic_kinkInfty : kinkInfty.IsotopicB roundRing :=
  (isLatticeCover_cover.bandIsotopic (F := fun u (_ : Fin 1) => ringBand u)
    (fun _ => contDiff_ringBand) (fun _ hu => isBandFamilyMod_ringBand hu) rfl rfl).isotopic

/-- The image of the round annulus is a trivial framed knot. -/
theorem isTrivialUnion_roundRing :
    IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ roundRing := by
  refine isLatticeCover_cover.isTrivialUnion preserves_cover ringCentre (l := 4) (by norm_num)
    (lattice_coord_lt (by norm_num)) ?_ ?_
  · simp
  · rw [coe_roundRing]
    simp

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the `∞`-smoothing of the kink in the skein module of `ℝ³` is
`-(A² + A⁻²) [∅]`. -/
theorem mk_kinkInfty :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A kinkInfty =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) := by
  rw [SkeinModule.mk_eq_of_isotopic _ R A isotopic_kinkInfty]
  exact SkeinModule.mk_trivialUnion _ R A isTrivialUnion_roundRing

end Skein.Kink
