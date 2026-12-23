/-
The straight strips of the two ovals across the bridge, as affine windows.
-/
import Canon.Lemmas.Analysis.PeriodicShear
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeOvals
import Canon.Lemmas.Skein.BandLengthwiseShear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The windows of the two ovals across the bridge

The two ovals `Surface.StandardModel.ovalBand g` round the holes `0` and `1` of the standard
surface cross the bridge between the holes in two straight vertical strips.  In the bands of the
ovals these strips are swept out by the rays of the two-centre coordinate, which are not
horizontal.  This file changes the parameter along the bands, by an amount which depends on the
position across the band, so that the strips are swept out by horizontal segments run through
at constant speed: the bands get affine windows, as the local statements about twists of two
straight strips require.

With `x = 9/20 - 3/800 ψ(t)` the abscissa of the strip in units of `ρ` and `σ = s - 1/2`, the
point at the height `∓ 6 ρ σ` of the strip lies on the ray of angle
`1/2 + arctan (12 x σ / (9 - x² + 36 σ²)) / (2π)` (in turns).  The new parameter is this angle
for `|σ| ≤ 1/20` and the old one for `|σ| ≥ 1/10`.

## Main statements

* `Surface.StandardModel.ovalBand_windowAngle`: the points of the strips as points of the
  bands.
* `Surface.StandardModel.exists_bridgeOvals_windows`: bands of the two ovals with two affine
  windows.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The angle of the rays through the strips -/

/-- The distance of the lines of the strips from the axis of the bridge, in units of `ρ`, as a
function of the parameter across the band. -/
def stripAbscissa (t : ℝ) : ℝ :=
  9 / 20 - 3 / 800 * bandClamp t

/-- The distance of the lines of the strips from the axis of the bridge is a smooth function of the
parameter across the band. -/
theorem contDiff_stripAbscissa : ContDiff ℝ ∞ stripAbscissa :=
  contDiff_const.sub (contDiff_const.mul contDiff_bandClamp)

/-- The distance of the lines of the strips from the axis of the bridge is more than `177/400`, in
units of `ρ`. -/
theorem lt_stripAbscissa (t : ℝ) : 177 / 400 < stripAbscissa t := by
  have h := abs_lt.1 (abs_bandClamp_lt t)
  unfold stripAbscissa
  linarith [h.2]

/-- The distance of the lines of the strips from the axis of the bridge is less than `183/400`, in
units of `ρ`. -/
theorem stripAbscissa_lt (t : ℝ) : stripAbscissa t < 183 / 400 := by
  have h := abs_lt.1 (abs_bandClamp_lt t)
  unfold stripAbscissa
  linarith [h.1]

/-- The denominator `9 - x² + 36 σ²` of the slope. -/
def windowDen (p : ℝ × ℝ) : ℝ :=
  9 - stripAbscissa p.2 ^ 2 + 36 * (p.1 - 1 / 2) ^ 2

/-- The denominator of the slope is more than `8`. -/
theorem lt_windowDen (p : ℝ × ℝ) : 8 < windowDen p := by
  have h1 := lt_stripAbscissa p.2
  have h2 := stripAbscissa_lt p.2
  unfold windowDen
  nlinarith [sq_nonneg (p.1 - 1 / 2)]

/-- The denominator of the slope is smooth. -/
theorem contDiff_windowDen : ContDiff ℝ ∞ windowDen :=
  (contDiff_const.sub ((contDiff_stripAbscissa.comp contDiff_snd).pow 2)).add
    (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2))

/-- The slope `12 x σ / (9 - x² + 36 σ²)`: the tangent of the angle between the negative real
axis and the value of the two-centre coordinate at the point of the strip at the height
`∓ 6 ρ σ`. -/
def windowSlope (p : ℝ × ℝ) : ℝ :=
  12 * stripAbscissa p.2 * (p.1 - 1 / 2) / windowDen p

/-- The slope is smooth. -/
theorem contDiff_windowSlope : ContDiff ℝ ∞ windowSlope :=
  ((contDiff_const.mul (contDiff_stripAbscissa.comp contDiff_snd)).mul
    (contDiff_fst.sub contDiff_const)).div contDiff_windowDen fun p => (by
      linarith [lt_windowDen p] : windowDen p ≠ 0)

/-- The slope times the denominator. -/
theorem windowSlope_mul (p : ℝ × ℝ) :
    windowSlope p * windowDen p = 12 * stripAbscissa p.2 * (p.1 - 1 / 2) := by
  have h : windowDen p ≠ 0 := by linarith [lt_windowDen p]
  unfold windowSlope
  field_simp

/-- The slope is not steeper than `σ`. -/
theorem abs_windowSlope_le (p : ℝ × ℝ) : |windowSlope p| ≤ |p.1 - 1 / 2| := by
  have h1 := lt_stripAbscissa p.2
  have h2 := stripAbscissa_lt p.2
  have h3 := lt_windowDen p
  rw [windowSlope, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 12 * stripAbscissa p.2),
    abs_of_pos (by linarith : 0 < windowDen p), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (p.1 - 1 / 2)]

/-- The slope has the sign of `σ`. -/
theorem windowSlope_nonneg {p : ℝ × ℝ} (h : 1 / 2 ≤ p.1) : 0 ≤ windowSlope p := by
  have h1 := lt_stripAbscissa p.2
  have h3 := lt_windowDen p
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The slope is non-positive for `s ≤ 1/2`. -/
theorem windowSlope_nonpos {p : ℝ × ℝ} (h : p.1 ≤ 1 / 2) : windowSlope p ≤ 0 := by
  have h1 := lt_stripAbscissa p.2
  have h3 := lt_windowDen p
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)

/-- The angle, in turns, of the ray of the two-centre coordinate through the point of the strip
at the height `∓ 6 ρ σ`. -/
def windowAngle (p : ℝ × ℝ) : ℝ :=
  1 / 2 + Real.arctan (windowSlope p) / (2 * Real.pi)

/-- The angle of the ray through the point of the strip is smooth. -/
theorem contDiff_windowAngle : ContDiff ℝ ∞ windowAngle :=
  contDiff_const.add ((Real.contDiff_arctan.comp contDiff_windowSlope).div_const _)

/-- The arc tangent of a non-negative number is at most the number. -/
theorem arctan_le_self_of_nonneg {v : ℝ} (hv : 0 ≤ v) : Real.arctan v ≤ v := by
  have h := Real.le_tan (Real.arctan_nonneg.2 hv) (Real.arctan_lt_pi_div_two v)
  rwa [Real.tan_arctan] at h

/-- The angle is nearer to `1/2` than `s`, on the same side. -/
theorem windowAngle_sub_mul_nonpos (p : ℝ × ℝ) : (windowAngle p - p.1) * (p.1 - 1 / 2) ≤ 0 := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hv := abs_windowSlope_le p
  rcases le_total (1 / 2) p.1 with h | h
  · have h0 := windowSlope_nonneg h
    have h1 := arctan_le_self_of_nonneg h0
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)] at hv
    have h2 : Real.arctan (windowSlope p) / (2 * Real.pi) ≤ p.1 - 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    unfold windowAngle
    linarith
  · have h0 := windowSlope_nonpos h
    have h1 := arctan_le_self_of_nonneg (neg_nonneg.2 h0)
    rw [Real.arctan_neg] at h1
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)] at hv
    have h2 : p.1 - 1 / 2 ≤ Real.arctan (windowSlope p) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
    unfold windowAngle
    linarith

/-! ### The change of parameter -/

/-- The cut-off of the window: `1` for `|s - 1/2| ≤ 1/20` and `0` for `|s - 1/2| ≥ 1/10`. -/
def windowCut (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2)

/-- The cut-off of the window is smooth. -/
theorem contDiff_windowCut : ContDiff ℝ ∞ windowCut :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))

/-- The cut-off of the window is `1` for `|s - 1/2| ≤ 1/20`. -/
theorem windowCut_of_abs_le {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 20) : windowCut s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : (s - 1 / 2) ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h).1])
    (abs_le.1 h).2
  linarith

/-- The cut-off of the window is `0` for `|s - 1/2| ≥ 1/10`. -/
theorem windowCut_of_le_abs {s : ℝ} (h : 1 / 10 ≤ |s - 1 / 2|) : windowCut s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : (1 / 10 : ℝ) ^ 2 ≤ (s - 1 / 2) ^ 2 := by
    rw [← sq_abs (s - 1 / 2)]
    exact pow_le_pow_left₀ (by norm_num) h 2
  linarith

/-- The new parameter along the bands before it is made periodic: the angle of the ray near
`s = 1/2`, and `s` away from it. -/
def windowShear (p : ℝ × ℝ) : ℝ :=
  p.1 + windowCut p.1 * (windowAngle p - p.1)

/-- The new parameter along the bands, before it is made periodic, is smooth. -/
theorem contDiff_windowShear : ContDiff ℝ ∞ windowShear :=
  contDiff_fst.add ((contDiff_windowCut.comp contDiff_fst).mul
    (contDiff_windowAngle.sub contDiff_fst))

/-- For `|s - 1/2| ≤ 1/20` the new parameter along the bands is the angle of the ray. -/
theorem windowShear_of_abs_le {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    windowShear (s, t) = windowAngle (s, t) := by
  simp only [windowShear, windowCut_of_abs_le h]
  ring

/-- For `|s - 1/2| ≥ 1/10` the new parameter along the bands is the old one. -/
theorem windowShear_of_le_abs {s : ℝ} (h : 1 / 10 ≤ |s - 1 / 2|) (t : ℝ) :
    windowShear (s, t) = s := by
  simp only [windowShear, windowCut_of_le_abs h]
  ring

/-- The derivative of the slope in the first variable. -/
theorem hasDerivAt_windowSlope (s t : ℝ) :
    HasDerivAt (fun s => windowSlope (s, t))
      ((12 * stripAbscissa t * windowDen (s, t) -
        12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2)))) / windowDen (s, t) ^ 2)
      s := by
  have hnum : HasDerivAt (fun s : ℝ => 12 * stripAbscissa t * (s - 1 / 2))
      (12 * stripAbscissa t) s := by
    have h := ((hasDerivAt_id s).sub_const (1 / 2)).const_mul (12 * stripAbscissa t)
    simp only [id_eq, mul_one] at h
    exact h
  have hden : HasDerivAt (fun s : ℝ => windowDen (s, t)) (36 * (2 * (s - 1 / 2))) s := by
    have h := ((((hasDerivAt_id s).sub_const (1 / 2)).pow 2).const_mul (36 : ℝ)).const_add
      (9 - stripAbscissa t ^ 2)
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h
    exact h
  exact hnum.div hden (by linarith [lt_windowDen (s, t)])

/-- The derivative of the slope in the first variable is positive near `s = 1/2`. -/
theorem windowSlope_deriv_pos {s : ℝ} (t : ℝ) (h : (s - 1 / 2) ^ 2 < 1 / 200) :
    0 < (12 * stripAbscissa t * windowDen (s, t) -
      12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2)))) / windowDen (s, t) ^ 2 := by
  have h1 := lt_stripAbscissa t
  have h2 := stripAbscissa_lt t
  have h3 := lt_windowDen (s, t)
  refine div_pos ?_ (by positivity)
  have h4 : 12 * stripAbscissa t * windowDen (s, t) -
      12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2))) =
      12 * stripAbscissa t * (9 - stripAbscissa t ^ 2 - 36 * (s - 1 / 2) ^ 2) := by
    unfold windowDen
    ring
  rw [h4]
  exact mul_pos (by linarith) (by nlinarith)

/-- The derivative of the new parameter in the first variable. -/
theorem hasDerivAt_windowShear (s t : ℝ) :
    HasDerivAt (fun s => windowShear (s, t))
      (1 + (deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
          -(400 * (2 * (s - 1 / 2))) * (windowAngle (s, t) - s) +
        windowCut s * (1 / (1 + windowSlope (s, t) ^ 2) *
          ((12 * stripAbscissa t * windowDen (s, t) -
            12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2)))) /
              windowDen (s, t) ^ 2) / (2 * Real.pi) - 1))) s := by
  have hA : HasDerivAt (fun s => windowAngle (s, t))
      (1 / (1 + windowSlope (s, t) ^ 2) *
        ((12 * stripAbscissa t * windowDen (s, t) -
          12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2)))) /
            windowDen (s, t) ^ 2) / (2 * Real.pi)) s :=
    (((hasDerivAt_windowSlope s t).arctan).div_const (2 * Real.pi)).const_add (1 / 2)
  have hin : HasDerivAt (fun s : ℝ => 2 - 400 * (s - 1 / 2) ^ 2) (-(400 * (2 * (s - 1 / 2))))
      s := by
    have h := ((((hasDerivAt_id s).sub_const (1 / 2)).pow 2).const_mul (400 : ℝ)).const_sub 2
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h
    exact h
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2)) (2 - 400 * (s - 1 / 2) ^ 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hν : HasDerivAt windowCut (deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
      -(400 * (2 * (s - 1 / 2)))) s := hst.comp s hin
  exact (hasDerivAt_id s).add (hν.mul (hA.sub (hasDerivAt_id s)))

/-- The derivative of the new parameter in the first variable is positive. -/
theorem fderiv_windowShear_pos (s t : ℝ) : 0 < fderiv ℝ windowShear (s, t) (1, 0) := by
  have hd : DifferentiableAt ℝ windowShear (s, t) :=
    contDiff_windowShear.differentiable (by simp) (s, t)
  have h1 : HasDerivAt (fun s => windowShear (s, t)) (fderiv ℝ windowShear (s, t) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s hd.hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  rw [h1.unique (hasDerivAt_windowShear s t)]
  have hst : 0 ≤ deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hsign := windowAngle_sub_mul_nonpos (s, t)
  have ha : 0 ≤ deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
      -(400 * (2 * (s - 1 / 2))) * (windowAngle (s, t) - s) := by
    have : deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
        -(400 * (2 * (s - 1 / 2))) * (windowAngle (s, t) - s) =
        deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
          (800 * -((windowAngle (s, t) - s) * (s - 1 / 2))) := by ring
    rw [this]
    exact mul_nonneg hst (by dsimp only at hsign; linarith)
  have hν0 : 0 ≤ windowCut s := Real.smoothTransition.nonneg _
  have hν1 : windowCut s ≤ 1 := Real.smoothTransition.le_one _
  rcases eq_or_ne (windowCut s) 0 with h0 | h0
  · rw [h0, zero_mul, add_zero]
    linarith
  · have hlt : (s - 1 / 2) ^ 2 < 1 / 200 := by
      by_contra hcon
      rw [not_lt] at hcon
      exact h0 (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hv := windowSlope_deriv_pos t hlt
    have hA : 0 < 1 / (1 + windowSlope (s, t) ^ 2) *
        ((12 * stripAbscissa t * windowDen (s, t) -
          12 * stripAbscissa t * (s - 1 / 2) * (36 * (2 * (s - 1 / 2)))) /
            windowDen (s, t) ^ 2) / (2 * Real.pi) :=
      div_pos (mul_pos (by positivity) hv) (by positivity)
    have hpos : 0 < windowCut s := lt_of_le_of_ne hν0 (Ne.symm h0)
    nlinarith [mul_pos hpos hA]

/-! ### The points of the strips as points of the bands -/

/-- The angle of the ray in radians. -/
theorem two_pi_mul_windowAngle (p : ℝ × ℝ) :
    2 * Real.pi * windowAngle p = Real.pi + Real.arctan (windowSlope p) := by
  have hpi := Real.pi_ne_zero
  unfold windowAngle
  field_simp

/-- The square of the slope is small on the window. -/
theorem windowSlope_sq_le {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    windowSlope (s, t) ^ 2 ≤ 1 / 400 := by
  have h := (abs_windowSlope_le (s, t)).trans hs
  have h2 := sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
  linarith

/-- On the window the rays are rays on which the cut-off of the ovals is `1`. -/
theorem ovalCut_windowAngle {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    ovalCut (windowAngle (s, t)) = 1 := by
  apply ovalCut_of_le
  have hv := windowSlope_sq_le hs t
  have hv0 := sq_nonneg (windowSlope (s, t))
  have hr1 : 0 < √(1 + windowSlope (s, t) ^ 2) := by positivity
  have hr2 : √(1 + windowSlope (s, t) ^ 2) ≤ 500 / 499 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h3 : 499 / 500 ≤ 1 / √(1 + windowSlope (s, t) ^ 2) := by
    rw [le_div_iff₀ hr1]
    linarith
  rw [two_pi_mul_windowAngle, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_arctan]
  linarith

/-- **The points of the strips as points of the bands.**  For `|s - 1/2| ≤ 1/20` the point of
the band of the oval `i` whose first parameter is the angle of the ray is the point of the
vertical line at the distance `(9/20 - 3/800 ψ(t)) ρ` from the axis of the bridge, on the side
of the hole `i`, at the height `∓ 6 ρ (s - 1/2)`. -/
theorem ovalBand_windowAngle (hg : 2 ≤ g) (i : Fin 2) {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 20)
    (t : ℝ) :
    ovalBand g i (windowAngle (s, t), t) =
      ⟨neckCentre g + (2 * (i : ℝ) - 1) * (stripAbscissa t * holeRadius g),
        -(2 * (i : ℝ) - 1) * (6 * holeRadius g * (s - 1 / 2))⟩ := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hee : (2 * ((i : ℕ) : ℝ) - 1) * (2 * ((i : ℕ) : ℝ) - 1) = 1 := by
    fin_cases i <;> norm_num
  have h1 := lt_stripAbscissa t
  have h2 := stripAbscissa_lt t
  have hd := lt_windowDen (s, t)
  have hddef : windowDen (s, t) = 9 - stripAbscissa t ^ 2 + 36 * (s - 1 / 2) ^ 2 := rfl
  have hvd := windowSlope_mul (s, t)
  have hr : 0 < √(1 + windowSlope (s, t) ^ 2) := by positivity
  have hzm : ∀ a b : ℝ, (⟨neckCentre g + a, b⟩ : ℂ) - (neckCentre g : ℂ) = ⟨a, b⟩ := fun a b =>
    Complex.ext (by simp) (by simp)
  have hσ : (s - 1 / 2) ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hs).1])
    (abs_le.1 hs).2
  refine ovalBand_eq_of_re_eq hg i
    (R := holeRadius g ^ 2 * windowDen (s, t) * √(1 + windowSlope (s, t) ^ 2))
    (ovalCut_windowAngle hs t) (by positivity) ?_ ?_ ?_
  · have hR1 : holeRadius g ^ 2 * windowDen (s, t) * √(1 + windowSlope (s, t) ^ 2) *
        (1 / √(1 + windowSlope (s, t) ^ 2)) = holeRadius g ^ 2 * windowDen (s, t) := by
      field_simp
    have hR2 : holeRadius g ^ 2 * windowDen (s, t) * √(1 + windowSlope (s, t) ^ 2) *
        (windowSlope (s, t) / √(1 + windowSlope (s, t) ^ 2)) =
        holeRadius g ^ 2 * windowDen (s, t) * windowSlope (s, t) := by
      field_simp
    rw [hzm]
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, curve_re, two_pi_mul_windowAngle, Real.cos_add,
        Real.cos_pi, Real.sin_pi, Real.cos_arctan, ← Complex.ofReal_pow, Complex.ofReal_re]
      generalize √(1 + windowSlope (s, t) ^ 2) = r at hR1 ⊢
      simp only [pow_two, Complex.mul_re]
      dsimp only at hvd hddef
      linear_combination
        (stripAbscissa t ^ 2 * holeRadius g ^ 2 - 36 * holeRadius g ^ 2 * (s - 1 / 2) ^ 2) * hee +
        holeRadius g ^ 2 * hddef + hR1
    · rw [Complex.add_im, Complex.im_ofReal_mul, curve_im, two_pi_mul_windowAngle, Real.sin_add,
        Real.cos_pi, Real.sin_pi, Real.sin_arctan, ← Complex.ofReal_pow, Complex.ofReal_im]
      generalize √(1 + windowSlope (s, t) ^ 2) = r at hR2 ⊢
      simp only [pow_two, Complex.mul_im]
      dsimp only at hvd hddef
      linear_combination
        (-12 * stripAbscissa t * holeRadius g ^ 2 * (s - 1 / 2)) * hee +
        holeRadius g ^ 2 * hvd + hR2
  · rw [hzm]
    dsimp only
    unfold stripAbscissa at hee ⊢
    linear_combination ((9 / 20 - 3 / 800 * bandClamp t) * holeRadius g) * hee
  · rw [hzm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_mk]
    have he2 : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by rw [pow_two, hee]
    have e1 : (2 * ((i : ℕ) : ℝ) - 1) * (stripAbscissa t * holeRadius g) *
        ((2 * ((i : ℕ) : ℝ) - 1) * (stripAbscissa t * holeRadius g)) +
        -(2 * ((i : ℕ) : ℝ) - 1) * (6 * holeRadius g * (s - 1 / 2)) *
          (-(2 * ((i : ℕ) : ℝ) - 1) * (6 * holeRadius g * (s - 1 / 2))) =
        holeRadius g ^ 2 * (stripAbscissa t ^ 2 + 36 * (s - 1 / 2) ^ 2) := by
      linear_combination
        (holeRadius g ^ 2 * (stripAbscissa t ^ 2 + 36 * (s - 1 / 2) ^ 2)) * hee
    rw [e1]
    nlinarith [sq_nonneg (holeRadius g)]

/-! ### The windows -/

/-- **Bands of the two ovals with affine windows across the bridge.**  For `g ≥ 2` the two
ovals round the holes `0` and `1` are swept out by a family of bands `K` of the region of the
sheets in which the two straight strips across the bridge, over the heights `|y| ≤ 1 / (10 g)`,
are affine windows: the band of the oval round the hole `1` runs through the strip
`x - x₀ = 3 / (20 g) + s / (800 g)` and the band of the oval round the hole `0` through the
strip `x - x₀ = -3 / (20 g) + s / (800 g)`, `|s| ≤ 1`, with the height as parameter along the
band up to an affine change. -/
theorem exists_bridgeOvals_windows (hg : 2 ≤ g) :
    ∃ K : Fin 2 → ℝ × ℝ → ℂ, IsBandFamily 𝓘(ℝ, ℂ) K ∧ (∀ i p, K i p ∈ sheetRegion g) ∧
      bandSet K = bandSet (ovalBand g) ∧ ∃ t₁ c₁ t₂ c₂ : ℝ,
        (∀ t ∈ Icc (-(1 / (10 * (g : ℝ)))) (1 / (10 * g)), ∀ s ∈ Icc (-1 : ℝ) 1,
          K 1 (t₁ + c₁ * t, -1 * s) =
            ⟨neckCentre g + (3 / (20 * g) + 1 / (800 * g) * s), t⟩) ∧
        ∀ t ∈ Icc (-(1 / (10 * (g : ℝ)))) (1 / (10 * g)), ∀ s ∈ Icc (-1 : ℝ) 1,
          K 0 (t₂ + c₂ * t, 1 * s) =
            ⟨neckCentre g + (-(3 / (20 * g)) + 1 / (800 * g) * s), t⟩ := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  obtain ⟨S, hS, hSpos, hSper, hSeq⟩ := SmoothReparam.exists_periodic_shear_of_eq_id
    (c := 0) (c' := 2 / 5) (d' := 3 / 5) contDiff_windowShear fderiv_windowShear_pos
    (by norm_num) (by norm_num)
    (fun s t h => windowShear_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith) t)
    (fun s t h => windowShear_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith) t)
  have key : ∀ (i : Fin 2) (s t : ℝ), |s - 1 / 2| ≤ 1 / 20 → ovalBand g i (S (s, t), t) =
      ⟨neckCentre g + (2 * (i : ℝ) - 1) * (stripAbscissa t * holeRadius g),
        -(2 * (i : ℝ) - 1) * (6 * holeRadius g * (s - 1 / 2))⟩ := by
    intro i s t hs
    have hmem : s ∈ Icc (0 : ℝ) (0 + 1) := by
      constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]
    rw [hSeq s hmem t, windowShear_of_abs_le hs t, ovalBand_windowAngle hg i hs t]
  have hwin : ∀ t ∈ Icc (-(1 / (10 * (g : ℝ)))) (1 / (10 * g)), (g : ℝ) / 2 * |t| ≤ 1 / 20 := by
    intro t ht
    have h1 : |t| ≤ 1 / (10 * (g : ℝ)) := abs_le.2 ht
    calc (g : ℝ) / 2 * |t| ≤ (g : ℝ) / 2 * (1 / (10 * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 20 := by field_simp; norm_num
  refine ⟨fun i p => ovalBand g i (S p, p.2),
    (isBandFamily_ovalBand hg).comp_lengthwise_shear (S := fun _ => S) (fun _ => hS)
      (fun _ => hSper) (fun _ => hSpos), fun i p => ovalBand_mem_sheetRegion hg i _,
    bandSet_comp_lengthwise_shear (ovalBand g) (S := fun _ => S) (fun _ => hS.continuous)
      (fun _ => hSper), 1 / 2, -((g : ℝ) / 2), 1 / 2, (g : ℝ) / 2, ?_, ?_⟩
  · intro t ht s hs
    have hw : |1 / 2 + -((g : ℝ) / 2) * t - 1 / 2| ≤ 1 / 20 := by
      rw [add_sub_cancel_left, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact hwin t ht
    have hc : bandClamp (-1 * s) = -1 * s :=
      bandClamp_of_abs_le (by rw [neg_one_mul, abs_neg]; exact abs_le.2 hs)
    show ovalBand g 1 (S (1 / 2 + -((g : ℝ) / 2) * t, -1 * s), -1 * s) = _
    rw [key 1 _ _ hw]
    apply Complex.ext
    · simp only [stripAbscissa, hc, holeRadius, Fin.val_one, Nat.cast_one]
      field_simp
      ring
    · simp only [holeRadius, Fin.val_one, Nat.cast_one]
      field_simp
      ring
  · intro t ht s hs
    have hw : |1 / 2 + (g : ℝ) / 2 * t - 1 / 2| ≤ 1 / 20 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
      exact hwin t ht
    have hc : bandClamp (1 * s) = 1 * s :=
      bandClamp_of_abs_le (by rw [one_mul]; exact abs_le.2 hs)
    show ovalBand g 0 (S (1 / 2 + (g : ℝ) / 2 * t, 1 * s), 1 * s) = _
    rw [key 0 _ _ hw]
    apply Complex.ext
    · simp only [stripAbscissa, hc, holeRadius, Fin.val_zero, Nat.cast_zero]
      field_simp
      ring
    · simp only [holeRadius, Fin.val_zero, Nat.cast_zero]
      field_simp
      ring

end Surface.StandardModel
