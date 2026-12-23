/-
The straight strips of the dumbbell of the neck, as affine windows.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeWindows
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellIsotopy

/-!
# The windows of the dumbbell of the neck

The dumbbell `Surface.StandardModel.dumbbellBand g` round the holes `0` and `1` of the standard
surface crosses the neck between the holes in two straight horizontal strips.  In the band of
the dumbbell these strips are swept out by the rays of the two-centre coordinate, which are not
vertical.  This file changes the parameter along the band, by an amount which depends on the
position across the band, so that the strips are swept out by vertical segments run through at
constant speed: the band gets two affine windows, as the local statements about twists of two
straight strips require.

With `η = 3/20 + 3/1600 ψ(t)` the height of the upper strip in units of `ρ` and `σ = u - 1/2`,
the point of the strip at the abscissa `-12 ρ σ` lies on the ray of the two-centre coordinate of
angle `1/2 + arctan (24 η σ / (9 + η² - 144 σ²)) / (2π)` (in turns).  The new parameter, in
turns of the two-centre coordinate, is this angle for `|σ| ≤ 1/20` and the old one for
`|σ| ≥ 1/10`; the angle of the loop chart is half of it, and the lower strip is the reflection
of the upper one in the midpoint of the two centres.

## Main statements

* `Surface.StandardModel.dumbbellBand_neckWindowAngle`: the points of the upper strip as points
  of the band.
* `Surface.StandardModel.exists_bands_neckDumbbell`: a band of the dumbbell with two affine
  windows.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The angle of the rays through the upper strip -/

/-- The distance of the lines of the strips from the axis of the holes, in units of `ρ`, as a
function of the parameter across the band. -/
def stripOrdinate (t : ℝ) : ℝ :=
  3 / 20 + 3 / 1600 * bandClamp t

/-- The distance of the lines of the strips from the axis is a smooth function of the parameter
across the band. -/
theorem contDiff_stripOrdinate : ContDiff ℝ ∞ stripOrdinate :=
  contDiff_const.add (contDiff_const.mul contDiff_bandClamp)

/-- The lines of the strips stay further than `117/800 ρ` from the axis of the holes. -/
theorem lt_stripOrdinate (t : ℝ) : 117 / 800 < stripOrdinate t := by
  have h := abs_lt.1 (abs_bandClamp_lt t)
  unfold stripOrdinate
  linarith [h.1]

/-- The lines of the strips stay nearer than `123/800 ρ` to the axis of the holes. -/
theorem stripOrdinate_lt (t : ℝ) : stripOrdinate t < 123 / 800 := by
  have h := abs_lt.1 (abs_bandClamp_lt t)
  unfold stripOrdinate
  linarith [h.2]

/-- The denominator `9 + η² - 144 σ²` of the slope. -/
def neckWindowDen (p : ℝ × ℝ) : ℝ :=
  9 + stripOrdinate p.2 ^ 2 - 144 * (p.1 - 1 / 2) ^ 2

/-- For `σ² < 1/100` the denominator of the slope is larger than `7`. -/
theorem lt_neckWindowDen {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) : 7 < neckWindowDen p := by
  unfold neckWindowDen
  nlinarith [sq_nonneg (stripOrdinate p.2)]

/-- The denominator of the slope is smooth. -/
theorem contDiff_neckWindowDen : ContDiff ℝ ∞ neckWindowDen :=
  (contDiff_const.add ((contDiff_stripOrdinate.comp contDiff_snd).pow 2)).sub
    (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2))

/-- The slope `24 η σ / (9 + η² - 144 σ²)`: the tangent of the angle between the negative real
axis and the value of the two-centre coordinate at the point of the upper strip at the
abscissa `-12 ρ σ`. -/
def neckWindowSlope (p : ℝ × ℝ) : ℝ :=
  24 * stripOrdinate p.2 * (p.1 - 1 / 2) / neckWindowDen p

/-- The slope is smooth at the points with `σ² < 1/100`. -/
theorem contDiffAt_neckWindowSlope {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) :
    ContDiffAt ℝ ∞ neckWindowSlope p :=
  (((contDiff_const.mul (contDiff_stripOrdinate.comp contDiff_snd)).mul
    (contDiff_fst.sub contDiff_const)).contDiffAt).div contDiff_neckWindowDen.contDiffAt
      (by linarith [lt_neckWindowDen h])

/-- The slope times the denominator. -/
theorem neckWindowSlope_mul {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) :
    neckWindowSlope p * neckWindowDen p = 24 * stripOrdinate p.2 * (p.1 - 1 / 2) := by
  have h' : neckWindowDen p ≠ 0 := by linarith [lt_neckWindowDen h]
  unfold neckWindowSlope
  field_simp

/-- The slope is not steeper than `σ`. -/
theorem abs_neckWindowSlope_le {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) :
    |neckWindowSlope p| ≤ |p.1 - 1 / 2| := by
  have h1 := lt_stripOrdinate p.2
  have h2 := stripOrdinate_lt p.2
  have h3 := lt_neckWindowDen h
  rw [neckWindowSlope, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 24 * stripOrdinate p.2),
    abs_of_pos (by linarith : 0 < neckWindowDen p), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (p.1 - 1 / 2)]

/-- The slope has the sign of `σ`. -/
theorem neckWindowSlope_nonneg {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100)
    (h' : 1 / 2 ≤ p.1) : 0 ≤ neckWindowSlope p := by
  have h1 := lt_stripOrdinate p.2
  have h3 := lt_neckWindowDen h
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The slope has the sign of `σ`: it is not positive for `σ ≤ 0`. -/
theorem neckWindowSlope_nonpos {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100)
    (h' : p.1 ≤ 1 / 2) : neckWindowSlope p ≤ 0 := by
  have h1 := lt_stripOrdinate p.2
  have h3 := lt_neckWindowDen h
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)

/-- The angle, in turns, of the ray of the two-centre coordinate through the point of the upper
strip at the abscissa `-12 ρ σ`. -/
def neckWindowAngle (p : ℝ × ℝ) : ℝ :=
  1 / 2 + Real.arctan (neckWindowSlope p) / (2 * Real.pi)

/-- The angle of the ray is smooth at the points with `σ² < 1/100`. -/
theorem contDiffAt_neckWindowAngle {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) :
    ContDiffAt ℝ ∞ neckWindowAngle p :=
  contDiffAt_const.add
    ((Real.contDiff_arctan.contDiffAt.comp p (contDiffAt_neckWindowSlope h)).div_const _)

/-- The angle is nearer to `1/2` than `s`, on the same side. -/
theorem neckWindowAngle_sub_mul_nonpos {p : ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 < 1 / 100) :
    (neckWindowAngle p - p.1) * (p.1 - 1 / 2) ≤ 0 := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hv := abs_neckWindowSlope_le h
  rcases le_total (1 / 2) p.1 with h' | h'
  · have h0 := neckWindowSlope_nonneg h h'
    have h1 := arctan_le_self_of_nonneg h0
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)] at hv
    have h2 : Real.arctan (neckWindowSlope p) / (2 * Real.pi) ≤ p.1 - 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    unfold neckWindowAngle
    linarith
  · have h0 := neckWindowSlope_nonpos h h'
    have h1 := arctan_le_self_of_nonneg (neg_nonneg.2 h0)
    rw [Real.arctan_neg] at h1
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)] at hv
    have h2 : p.1 - 1 / 2 ≤ Real.arctan (neckWindowSlope p) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
    unfold neckWindowAngle
    linarith

/-! ### The change of parameter -/

/-- The new parameter along the band, in turns of the two-centre coordinate, before it is made
periodic: the angle of the ray near `s = 1/2`, and `s` away from it. -/
def neckWindowShear (p : ℝ × ℝ) : ℝ :=
  p.1 + windowCut p.1 * (neckWindowAngle p - p.1)

/-- On the window `|s - 1/2| ≤ 1/20` the new parameter is the angle of the ray. -/
theorem neckWindowShear_of_abs_le {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    neckWindowShear (s, t) = neckWindowAngle (s, t) := by
  simp only [neckWindowShear, windowCut_of_abs_le h]
  ring

/-- For `|s - 1/2| ≥ 1/10` the new parameter is the old one. -/
theorem neckWindowShear_of_le_abs {s : ℝ} (h : 1 / 10 ≤ |s - 1 / 2|) (t : ℝ) :
    neckWindowShear (s, t) = s := by
  simp only [neckWindowShear, windowCut_of_le_abs h]
  ring

/-- Away from the window the new parameter is the old one. -/
theorem neckWindowShear_eventuallyEq {p : ℝ × ℝ} (h : 1 / 200 < (p.1 - 1 / 2) ^ 2) :
    neckWindowShear =ᶠ[𝓝 p] Prod.fst := by
  have hopen : IsOpen {q : ℝ × ℝ | 1 / 200 < (q.1 - 1 / 2) ^ 2} :=
    isOpen_lt continuous_const ((continuous_fst.sub continuous_const).pow 2)
  filter_upwards [hopen.mem_nhds h] with q hq
  have hq' : (1 / 200 : ℝ) < (q.1 - 1 / 2) ^ 2 := hq
  have h0 : windowCut q.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [neckWindowShear, h0]

/-- The change of parameter is smooth. -/
theorem contDiff_neckWindowShear : ContDiff ℝ ∞ neckWindowShear := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge ((p.1 - 1 / 2) ^ 2) (1 / 100) with h | h
  · exact contDiffAt_fst.add (((contDiff_windowCut.comp contDiff_fst).contDiffAt).mul
      ((contDiffAt_neckWindowAngle h).sub contDiffAt_fst))
  · exact contDiffAt_fst.congr_of_eventuallyEq (neckWindowShear_eventuallyEq (by linarith))

/-- The derivative of the slope in the first variable. -/
theorem hasDerivAt_neckWindowSlope {s : ℝ} (t : ℝ) (h : (s - 1 / 2) ^ 2 < 1 / 100) :
    HasDerivAt (fun s => neckWindowSlope (s, t))
      ((24 * stripOrdinate t * neckWindowDen (s, t) -
        24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2)))) /
          neckWindowDen (s, t) ^ 2) s := by
  have hnum : HasDerivAt (fun s : ℝ => 24 * stripOrdinate t * (s - 1 / 2))
      (24 * stripOrdinate t) s := by
    have h := ((hasDerivAt_id s).sub_const (1 / 2)).const_mul (24 * stripOrdinate t)
    simp only [id_eq, mul_one] at h
    exact h
  have hden : HasDerivAt (fun s : ℝ => neckWindowDen (s, t)) (-(144 * (2 * (s - 1 / 2)))) s := by
    have h := ((((hasDerivAt_id s).sub_const (1 / 2)).pow 2).const_mul (144 : ℝ)).const_sub
      (9 + stripOrdinate t ^ 2)
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h
    exact h
  exact hnum.div hden (by linarith [lt_neckWindowDen (p := (s, t)) h])

/-- The derivative of the slope in the first variable is positive. -/
theorem neckWindowSlope_deriv_pos {s : ℝ} (t : ℝ) (h : (s - 1 / 2) ^ 2 < 1 / 100) :
    0 < (24 * stripOrdinate t * neckWindowDen (s, t) -
      24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2)))) /
        neckWindowDen (s, t) ^ 2 := by
  have h1 := lt_stripOrdinate t
  have h3 := lt_neckWindowDen (p := (s, t)) h
  refine div_pos ?_ (by positivity)
  have h4 : 24 * stripOrdinate t * neckWindowDen (s, t) -
      24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2))) =
      24 * stripOrdinate t * (9 + stripOrdinate t ^ 2 + 144 * (s - 1 / 2) ^ 2) := by
    unfold neckWindowDen
    ring
  rw [h4]
  exact mul_pos (by linarith) (by positivity)

/-- The derivative of the new parameter in the first variable, near the window. -/
theorem hasDerivAt_neckWindowShear {s : ℝ} (t : ℝ) (h : (s - 1 / 2) ^ 2 < 1 / 100) :
    HasDerivAt (fun s => neckWindowShear (s, t))
      (1 + (deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
          -(400 * (2 * (s - 1 / 2))) * (neckWindowAngle (s, t) - s) +
        windowCut s * (1 / (1 + neckWindowSlope (s, t) ^ 2) *
          ((24 * stripOrdinate t * neckWindowDen (s, t) -
            24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2)))) /
              neckWindowDen (s, t) ^ 2) / (2 * Real.pi) - 1))) s := by
  have hA : HasDerivAt (fun s => neckWindowAngle (s, t))
      (1 / (1 + neckWindowSlope (s, t) ^ 2) *
        ((24 * stripOrdinate t * neckWindowDen (s, t) -
          24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2)))) /
            neckWindowDen (s, t) ^ 2) / (2 * Real.pi)) s :=
    (((hasDerivAt_neckWindowSlope t h).arctan).div_const (2 * Real.pi)).const_add (1 / 2)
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
theorem fderiv_neckWindowShear_pos (s t : ℝ) : 0 < fderiv ℝ neckWindowShear (s, t) (1, 0) := by
  rcases lt_or_ge ((s - 1 / 2) ^ 2) (1 / 100) with h | h
  · have hd : DifferentiableAt ℝ neckWindowShear (s, t) :=
      contDiff_neckWindowShear.differentiable (by simp) (s, t)
    have h1 : HasDerivAt (fun s => neckWindowShear (s, t))
        (fderiv ℝ neckWindowShear (s, t) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s hd.hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    rw [h1.unique (hasDerivAt_neckWindowShear t h)]
    have hst : 0 ≤ deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hsign := neckWindowAngle_sub_mul_nonpos (p := (s, t)) h
    have ha : 0 ≤ deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
        -(400 * (2 * (s - 1 / 2))) * (neckWindowAngle (s, t) - s) := by
      have : deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
          -(400 * (2 * (s - 1 / 2))) * (neckWindowAngle (s, t) - s) =
          deriv Real.smoothTransition (2 - 400 * (s - 1 / 2) ^ 2) *
            (800 * -((neckWindowAngle (s, t) - s) * (s - 1 / 2))) := by ring
      rw [this]
      exact mul_nonneg hst (by dsimp only at hsign; linarith)
    have hν0 : 0 ≤ windowCut s := Real.smoothTransition.nonneg _
    have hν1 : windowCut s ≤ 1 := Real.smoothTransition.le_one _
    have hv := neckWindowSlope_deriv_pos t h
    have hA : 0 < 1 / (1 + neckWindowSlope (s, t) ^ 2) *
        ((24 * stripOrdinate t * neckWindowDen (s, t) -
          24 * stripOrdinate t * (s - 1 / 2) * -(144 * (2 * (s - 1 / 2)))) /
            neckWindowDen (s, t) ^ 2) / (2 * Real.pi) :=
      div_pos (mul_pos (by positivity) hv) (by positivity)
    rcases eq_or_ne (windowCut s) 0 with h0 | h0
    · rw [h0, zero_mul, add_zero]
      linarith
    · have hpos : 0 < windowCut s := lt_of_le_of_ne hν0 (Ne.symm h0)
      nlinarith [mul_pos hpos hA]
  · have he : neckWindowShear =ᶠ[𝓝 (s, t)] Prod.fst :=
      neckWindowShear_eventuallyEq (by dsimp only; linarith)
    rw [he.fderiv_eq, fderiv_fst]
    exact one_pos

/-! ### The points of the strips as points of the band -/

/-- The angle of the ray in radians. -/
theorem two_pi_mul_neckWindowAngle (p : ℝ × ℝ) :
    2 * Real.pi * neckWindowAngle p = Real.pi + Real.arctan (neckWindowSlope p) := by
  have hpi := Real.pi_ne_zero
  unfold neckWindowAngle
  field_simp

/-- The square of the slope is small on the window. -/
theorem neckWindowSlope_sq_le {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    neckWindowSlope (s, t) ^ 2 ≤ 1 / 2000 := by
  have hσ : (s - 1 / 2) ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hs).1])
    (abs_le.1 hs).2
  have h1 := lt_stripOrdinate t
  have h2 := stripOrdinate_lt t
  have hD : 216 / 25 < neckWindowDen (s, t) := by
    unfold neckWindowDen
    nlinarith [sq_nonneg (stripOrdinate t)]
  have hvd := neckWindowSlope_mul (p := (s, t)) (by dsimp only; linarith)
  dsimp only at hvd
  have h3 : (neckWindowSlope (s, t) * neckWindowDen (s, t)) ^ 2 ≤
      (24 * (123 / 800)) ^ 2 * (1 / 20) ^ 2 := by
    rw [hvd, mul_pow, mul_pow]
    have h4 : stripOrdinate t ^ 2 ≤ (123 / 800) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (stripOrdinate t), sq_nonneg (s - 1 / 2)]
  have h5 : neckWindowSlope (s, t) ^ 2 * (216 / 25) ^ 2 ≤
      (neckWindowSlope (s, t) * neckWindowDen (s, t)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  nlinarith

/-- On the window the rays are rays on which the levels of the dumbbell are horizontal
lines. -/
theorem one_add_cos_neckWindowAngle_le {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 20) (t : ℝ) :
    1 + Real.cos (2 * Real.pi * neckWindowAngle (s, t)) ≤ 1 / 4000 := by
  have hv := neckWindowSlope_sq_le hs t
  have hv0 := sq_nonneg (neckWindowSlope (s, t))
  have hr1 : 0 < √(1 + neckWindowSlope (s, t) ^ 2) := by positivity
  have hr2 : √(1 + neckWindowSlope (s, t) ^ 2) ≤ 4000 / 3999 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h3 : 3999 / 4000 ≤ 1 / √(1 + neckWindowSlope (s, t) ^ 2) := by
    rw [le_div_iff₀ hr1]
    linarith
  rw [two_pi_mul_neckWindowAngle, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_arctan]
  linarith

/-- **The points of the upper strip as points of the band.**  For `|u - 1/2| ≤ 1/20` the point
of the band of the dumbbell whose first parameter is half the angle of the ray is the point of
the horizontal line at the height `(3/20 + 3/1600 ψ(t)) ρ` above the axis of the holes, at the
abscissa `-12 ρ (u - 1/2)` from the midpoint of the two centres. -/
theorem dumbbellBand_neckWindowAngle (hg : 0 < g) {u : ℝ} (hu : |u - 1 / 2| ≤ 1 / 20)
    (t : ℝ) :
    dumbbellBand g (neckWindowAngle (u, t) / 2, t) =
      ⟨neckCentre g + -(12 * holeRadius g * (u - 1 / 2)), stripOrdinate t * holeRadius g⟩ := by
  have hρ := holeRadius_pos hg
  have h1 := lt_stripOrdinate t
  have hσ : (u - 1 / 2) ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hu).1])
    (abs_le.1 hu).2
  have hσ' : (((u, t) : ℝ × ℝ).1 - 1 / 2) ^ 2 < 1 / 100 := by
    dsimp only
    linarith
  have hd := lt_neckWindowDen hσ'
  have hddef : neckWindowDen (u, t) = 9 + stripOrdinate t ^ 2 - 144 * (u - 1 / 2) ^ 2 := rfl
  have hvd := neckWindowSlope_mul hσ'
  have hr : 0 < √(1 + neckWindowSlope (u, t) ^ 2) := by positivity
  have hzm : ∀ a b : ℝ, (⟨neckCentre g + a, b⟩ : ℂ) - (neckCentre g : ℂ) = ⟨a, b⟩ := fun a b =>
    Complex.ext (by simp) (by simp)
  have hdbl : 2 * (neckWindowAngle (u, t) / 2) = neckWindowAngle (u, t) := by ring
  refine dumbbellBand_eq_of_im_eq hg
    (R := holeRadius g ^ 2 * neckWindowDen (u, t) * √(1 + neckWindowSlope (u, t) ^ 2))
    ?_ (by positivity) ?_ ?_ ?_
  · rw [hdbl]
    exact one_add_cos_neckWindowAngle_le hu t
  · have hR1 : holeRadius g ^ 2 * neckWindowDen (u, t) * √(1 + neckWindowSlope (u, t) ^ 2) *
        (1 / √(1 + neckWindowSlope (u, t) ^ 2)) = holeRadius g ^ 2 * neckWindowDen (u, t) := by
      field_simp
    have hR2 : holeRadius g ^ 2 * neckWindowDen (u, t) * √(1 + neckWindowSlope (u, t) ^ 2) *
        (neckWindowSlope (u, t) / √(1 + neckWindowSlope (u, t) ^ 2)) =
        holeRadius g ^ 2 * neckWindowDen (u, t) * neckWindowSlope (u, t) := by
      field_simp
    rw [hzm, hdbl]
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, curve_re, two_pi_mul_neckWindowAngle,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_arctan, ← Complex.ofReal_pow,
        Complex.ofReal_re]
      generalize √(1 + neckWindowSlope (u, t) ^ 2) = r at hR1 ⊢
      simp only [pow_two, Complex.mul_re]
      dsimp only at hvd hddef
      linear_combination holeRadius g ^ 2 * hddef + hR1
    · rw [Complex.add_im, Complex.im_ofReal_mul, curve_im, two_pi_mul_neckWindowAngle,
        Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_arctan, ← Complex.ofReal_pow,
        Complex.ofReal_im]
      generalize √(1 + neckWindowSlope (u, t) ^ 2) = r at hR2 ⊢
      simp only [pow_two, Complex.mul_im]
      dsimp only at hvd hddef
      linear_combination holeRadius g ^ 2 * hvd + hR2
  · rw [hzm]
    dsimp only
    rw [abs_of_pos (mul_pos (by linarith) hρ)]
    rfl
  · rw [hzm, Complex.mul_re, curve_re, curve_im]
    dsimp only
    have hang : 2 * Real.pi * -(neckWindowAngle (u, t) / 2) =
        -(Real.pi / 2 + Real.arctan (neckWindowSlope (u, t)) / 2) := by
      have hpi := Real.pi_ne_zero
      unfold neckWindowAngle
      field_simp
    rw [hang, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    have ha1 := Real.neg_pi_div_two_lt_arctan (neckWindowSlope (u, t))
    have ha2 := Real.arctan_lt_pi_div_two (neckWindowSlope (u, t))
    have hc : 0 < Real.cos (Real.arctan (neckWindowSlope (u, t)) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsn : 0 ≤ (u - 1 / 2) * Real.sin (Real.arctan (neckWindowSlope (u, t)) / 2) := by
      rcases le_total (1 / 2) u with h' | h'
      · have h0 := neckWindowSlope_nonneg hσ' h'
        exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [Real.arctan_nonneg.2 h0]) (by linarith [Real.pi_pos]))
      · have h0 := neckWindowSlope_nonpos hσ' h'
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (by linarith [Real.arctan_le_zero.2 h0]) (by linarith [Real.pi_pos]))
    have h5 := mul_pos (mul_pos (by linarith : 0 < stripOrdinate t) hρ) hc
    nlinarith [mul_nonneg hρ.le hsn]

/-- Half a turn of the angle of the loop chart reflects the band of the dumbbell in the
midpoint of the two centres. -/
theorem dumbbellBand_add_half (g : ℕ) (s t : ℝ) :
    dumbbellBand g (s + 1 / 2, t) =
      (neckCentre g : ℂ) - (dumbbellBand g (s, t) - (neckCentre g : ℂ)) := by
  have h : dumbbellRadius g (s + 1 / 2, t) = dumbbellRadius g (s, t) := by
    simp only [dumbbellRadius]
    rw [show 2 * (s + 1 / 2) = 2 * s + 1 by ring, neckLevel_add_one]
  rw [dumbbellBand, chartBand, chartBand, h, loopChart_add_half]

/-- The points of the band of the dumbbell lie in the region of the sheets, further than
`3/2 ρ` from the centres of the holes `0` and `1`. -/
theorem dumbbellBand_mem_sheetRegion (hg : 2 ≤ g) (p : ℝ × ℝ) :
    dumbbellBand g p ∈ sheetRegion g ∧
      ∀ i : Fin 2, 3 / 2 * holeRadius g < ‖dumbbellBand g p - (holeCentre g i : ℂ)‖ :=
  loopChart_mem_sheetRegion_of_neckLower_lt hg
    ((isBandRadius_dumbbellRadius (by omega)).lower_lt 0 p.1 p.2)
    ((isBandRadius_dumbbellRadius (by omega)).lt_upper 0 p.1 p.2)

/-! ### The windows -/

/-- **A band of the dumbbell with affine windows across the neck.**  For `g ≥ 2` the dumbbell
round the holes `0` and `1` is swept out by a band `K` of the region of the sheets, further
than `3/2 ρ` from the centre of the hole `0`, in which the two straight strips across the neck,
over the abscissae `|x - x₀| ≤ 1 / (5 g)`, are affine windows: the band runs through the strips
`y = ± 1 / (20 g) + s / (1600 g)`, `|s| ≤ 1`, with the abscissa as parameter along the band up
to an affine change, in opposite directions. -/
theorem exists_bands_neckDumbbell (hg : 2 ≤ g) :
    ∃ (K : Fin 1 → ℝ × ℝ → ℂ) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
      IsBandFamily 𝓘(ℝ, ℂ) K ∧ bandSet K = neckDumbbell g ∧
      (∀ i p, K i p ∈ sheetRegion g) ∧
      (∀ i p, 3 / 2 * holeRadius g < ‖K i p - (holeCentre g 0 : ℂ)‖) ∧
      c₁ ≠ 0 ∧ |e₁| = 1 ∧ c₂ ≠ 0 ∧ |e₂| = 1 ∧ 0 < c₁ * e₁ * (c₂ * e₂) ∧
      (∀ t ∈ Icc (-(1 / (5 * (g : ℝ)))) (1 / (5 * g)), ∀ s ∈ Icc (-1 : ℝ) 1,
        K 0 (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + t, 1 / (20 * g) + 1 / (1600 * g) * s⟩) ∧
      ∀ t ∈ Icc (-(1 / (5 * (g : ℝ)))) (1 / (5 * g)), ∀ s ∈ Icc (-1 : ℝ) 1,
        K 0 (t₂ + c₂ * t, e₂ * s) =
          ⟨neckCentre g + t, -(1 / (20 * g)) + 1 / (1600 * g) * s⟩ := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  obtain ⟨S, hS, hSpos, hSper, hSeq⟩ := SmoothReparam.exists_periodic_shear_of_eq_id
    (c := 0) (c' := 2 / 5) (d' := 3 / 5) contDiff_neckWindowShear fderiv_neckWindowShear_pos
    (by norm_num) (by norm_num)
    (fun s t h => neckWindowShear_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith) t)
    (fun s t h => neckWindowShear_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith) t)
  -- the change of parameter in the angle of the loop chart
  obtain ⟨T, hT⟩ : ∃ T : ℝ × ℝ → ℝ, T = fun p => S (2 * p.1, p.2) / 2 := ⟨_, rfl⟩
  have hTc : ContDiff ℝ ∞ T := by
    rw [hT]
    exact (hS.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).div_const 2
  have hThalf : ∀ s t, T (s + 1 / 2, t) = T (s, t) + 1 / 2 := by
    intro s t
    simp only [hT]
    rw [show 2 * (s + 1 / 2) = 2 * s + 1 by ring, hSper]
    ring
  have hTper : ∀ s t, T (s + 1, t) = T (s, t) + 1 := by
    intro s t
    have h := hThalf (s + 1 / 2) t
    rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring, hThalf] at h
    linarith
  have hTpos : ∀ s t, 0 < fderiv ℝ T (s, t) (1, 0) := by
    intro s t
    have hd : DifferentiableAt ℝ T (s, t) := hTc.differentiable (by simp) (s, t)
    have h1 : HasDerivAt (fun x => T (x, t)) (fderiv ℝ T (s, t) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t)) s hd.hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have hd2 : DifferentiableAt ℝ S (2 * s, t) := hS.differentiable (by simp) (2 * s, t)
    have h2 : HasDerivAt (fun y => S (y, t)) (fderiv ℝ S (2 * s, t) (1, 0)) (2 * s) :=
      HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, t)) (2 * s) hd2.hasFDerivAt
        ((hasDerivAt_id (2 * s)).prodMk (hasDerivAt_const (2 * s) t))
    have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have h4 : HasDerivAt (fun x => T (x, t)) (fderiv ℝ S (2 * s, t) (1, 0) * 2 / 2) s := by
      rw [hT]
      exact (h2.comp s h3).div_const 2
    rw [h1.unique h4]
    linarith [hSpos (2 * s) t]
  have key : ∀ u t : ℝ, |u - 1 / 2| ≤ 1 / 20 → dumbbellBand g (T (u / 2, t), t) =
      ⟨neckCentre g + -(12 * holeRadius g * (u - 1 / 2)), stripOrdinate t * holeRadius g⟩ := by
    intro u t hu
    have hmem : u ∈ Icc (0 : ℝ) (0 + 1) := by
      constructor <;> linarith [(abs_le.1 hu).1, (abs_le.1 hu).2]
    simp only [hT]
    rw [show 2 * (u / 2) = u by ring, hSeq u hmem t, neckWindowShear_of_abs_le hu t,
      dumbbellBand_neckWindowAngle hg0 hu t]
  have hwin : ∀ t ∈ Icc (-(1 / (5 * (g : ℝ)))) (1 / (5 * g)), (g : ℝ) / 4 * |t| ≤ 1 / 20 := by
    intro t ht
    have h1 : |t| ≤ 1 / (5 * (g : ℝ)) := abs_le.2 ht
    calc (g : ℝ) / 4 * |t| ≤ (g : ℝ) / 4 * (1 / (5 * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 20 := by field_simp; norm_num
  refine ⟨fun _ p => dumbbellBand g (T p, p.2), 1 / 4, -((g : ℝ) / 8), 1, 3 / 4, (g : ℝ) / 8, -1,
    (isBandFamily_dumbbellBand hg0).comp_lengthwise_shear (S := fun _ => T) (fun _ => hTc)
      (fun _ => hTper) (fun _ => hTpos),
    (bandSet_comp_lengthwise_shear (fun _ : Fin 1 => dumbbellBand g) (S := fun _ => T)
      (fun _ => hTc.continuous) (fun _ => hTper)).trans (bandSet_dumbbellBand hg0),
    fun _ p => (dumbbellBand_mem_sheetRegion hg _).1,
    fun _ p => (dumbbellBand_mem_sheetRegion hg _).2 0,
    (neg_ne_zero.2 (by positivity)), by norm_num, by positivity,
    by norm_num, ?_, ?_, ?_⟩
  · have : -((g : ℝ) / 8) * 1 * ((g : ℝ) / 8 * -1) = ((g : ℝ) / 8) ^ 2 := by ring
    rw [this]
    positivity
  · intro t ht s hs
    have hw : |(1 / 2 - (g : ℝ) / 4 * t) - 1 / 2| ≤ 1 / 20 := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by positivity)]
      exact hwin t ht
    have hc : bandClamp (1 * s) = 1 * s :=
      bandClamp_of_abs_le (by rw [one_mul]; exact abs_le.2 hs)
    show dumbbellBand g (T (1 / 4 + -((g : ℝ) / 8) * t, 1 * s), 1 * s) = _
    rw [show 1 / 4 + -((g : ℝ) / 8) * t = (1 / 2 - (g : ℝ) / 4 * t) / 2 by ring, key _ _ hw]
    apply Complex.ext
    · simp only [holeRadius]
      field_simp
      ring
    · simp only [stripOrdinate, hc, holeRadius]
      field_simp
  · intro t ht s hs
    have hw : |(1 / 2 + (g : ℝ) / 4 * t) - 1 / 2| ≤ 1 / 20 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
      exact hwin t ht
    have hc : bandClamp (-1 * s) = -1 * s :=
      bandClamp_of_abs_le (by rw [neg_one_mul, abs_neg]; exact abs_le.2 hs)
    show dumbbellBand g (T (3 / 4 + (g : ℝ) / 8 * t, -1 * s), -1 * s) = _
    rw [show 3 / 4 + (g : ℝ) / 8 * t = (1 / 2 + (g : ℝ) / 4 * t) / 2 + 1 / 2 by ring, hThalf,
      dumbbellBand_add_half, key _ _ hw]
    apply Complex.ext
    · simp only [holeRadius, Complex.sub_re, Complex.ofReal_re]
      field_simp
      ring
    · simp only [stripOrdinate, hc, holeRadius, Complex.sub_im, Complex.ofReal_im]
      field_simp
      ring

end Surface.StandardModel
