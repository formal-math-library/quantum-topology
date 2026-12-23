/-
The band with one full right-handed twist is the kink: the framing relation in `ℝ³`.
-/
import Canon.Lemmas.Skein.Kink.Coil
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.CoverGerm
import Canon.Lemmas.Skein.TurnBandIsotopy
import Canon.Lemmas.Skein.TwistedBand
import Canon.Lemmas.Skein.Framing

/-!
# The band with one full twist is the kink

The thin band along the horizontal circle of radius `2` whose field makes one full turn about
the circle (`Skein.Kink.twistRibbon`) is isotopic to the kink `Skein.Kink.kink`, the framed knot
with one crossing whose class in the skein module of `ℝ³` is `-A³` times the class of a trivial
framed knot.  The isotopy is made of five explicit pieces:

* the three deformations of `Canon.Lemmas.Skein.Kink.Coil`, from the circle with the turning
  field to the curl at distance `8 - 2 cos θ` from the third axis and polar angle `2θ + π`, with
  the field pointing to the axis;
* the ribbon of this curl is isotopic to the image of the spiral band
  `Skein.Kink.spiralBand` of the source of the exponential polar covering, which has the same
  core and leaves it to the same side (`Skein.Kink.isotopic_curveRibbon_spiralBand`);
* in the source of the covering the straight-line homotopy from the spiral band to the band of
  the kink is a family of germs of bands modulo the lattice
  (`Skein.Kink.isotopic_spiralBand_kink`): both cores are graphs over the same axis, half a turn
  apart their distances to the third axis differ in the same sense, and where these distances
  agree their heights are opposite.

## Main results

* `Skein.Kink.exists_pos_forall_isotopic_kink`: the thin ribbons along the circle with the field
  making one turn are framed knots isotopic to the kink.
* `Skein.SkeinModule.mk_twistBand_eq_neg_smul`: the framing relation `[L'] = -A³ [L]` in the
  skein module of `ℝ³` for the flat band `L` around a meridian of the torus chart and the band
  `L'` around the same meridian with one full right-handed twist, given by any smooth angle
  from `0` to `2π`; for the angle `Skein.twistAngle` these are two framed knots which
  `Skein.IsFramingTwist` relates.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink


/-! ### The spiral band -/

/-- The distance `8 - 2 cos (2π τ)` of the straightened curl from the third axis is positive. -/
theorem coilRadius_pos (τ : ℝ) : 0 < 8 - 2 * cos (2 * π * τ) := by
  linarith [cos_le_one (2 * π * τ)]

/-- The logarithm of the distance `8 - 2 cos (2π τ)` of the straightened curl from the third
axis, at the scale of the exponential polar covering. -/
def logRadius (τ : ℝ) : ℝ :=
  96 / π * Real.log (8 - 2 * cos (2 * π * τ))

/-- The logarithm of the distance from the third axis is smooth. -/
theorem contDiff_logRadius : ContDiff ℝ ∞ logRadius := by
  unfold logRadius
  have h : ContDiff ℝ ∞ fun τ : ℝ => 8 - 2 * cos (2 * π * τ) := by fun_prop
  exact contDiff_const.mul (h.log fun τ => (coilRadius_pos τ).ne')

/-- The logarithm of the distance from the third axis has period `1`. -/
theorem logRadius_add_one (τ : ℝ) : logRadius (τ + 1) = logRadius τ := by
  unfold logRadius
  have h : 2 * π * (τ + 1) = 2 * π * τ + 2 * π := by ring
  rw [h, cos_add_two_pi]

/-- The derivative of the logarithm of the distance from the third axis. -/
theorem hasDerivAt_logRadius (τ : ℝ) :
    HasDerivAt logRadius (384 * sin (2 * π * τ) / (8 - 2 * cos (2 * π * τ))) τ := by
  have h2 : HasDerivAt (fun t : ℝ => 8 - 2 * cos (2 * π * t))
      (2 * (2 * π * sin (2 * π * τ))) τ :=
    (((Knot.hasDerivAt_cos_mul (2 * π) τ).const_mul 2).const_sub 8).congr_deriv (by ring)
  have h3 := (h2.log (coilRadius_pos τ).ne').const_mul (96 / π)
  have hpi := pi_pos.ne'
  have hr := (coilRadius_pos τ).ne'
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- The derivative of the logarithm of the distance from the third axis is at most `64` in
absolute value. -/
theorem abs_deriv_logRadius_le (τ : ℝ) :
    |384 * sin (2 * π * τ) / (8 - 2 * cos (2 * π * τ))| ≤ 64 := by
  have hr := coilRadius_pos τ
  have hc := cos_le_one (2 * π * τ)
  have hs := abs_sin_le_one (2 * π * τ)
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 384)]
  nlinarith

/-- The spiral band in the source of the exponential polar covering: a band about the lift of
the straightened curl.  In the coordinates `u = x - y`, `v = x + y` the point `spiralBand (τ, s)`
has `v = 384 τ - 96`, `u = logRadius τ - s / 2` and the height `16 sin (2π τ)`. -/
def spiralBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(384 * q.1 - 96 + (logRadius q.1 - q.2 / 2)) / 2,
    (384 * q.1 - 96 - (logRadius q.1 - q.2 / 2)) / 2, 16 * sin (2 * π * q.1)]

/-- The first coordinate of a point of the spiral band. -/
theorem spiralBand_apply_zero (q : ℝ × ℝ) :
    spiralBand q 0 = (384 * q.1 - 96 + (logRadius q.1 - q.2 / 2)) / 2 := by
  simp [spiralBand]

/-- The second coordinate of a point of the spiral band. -/
theorem spiralBand_apply_one (q : ℝ × ℝ) :
    spiralBand q 1 = (384 * q.1 - 96 - (logRadius q.1 - q.2 / 2)) / 2 := by
  simp [spiralBand]

/-- The height of a point of the spiral band. -/
theorem spiralBand_apply_two (q : ℝ × ℝ) : spiralBand q 2 = 16 * sin (2 * π * q.1) := by
  simp [spiralBand]

/-- The spiral band is smooth. -/
theorem contDiff_spiralBand : ContDiff ℝ ∞ spiralBand := by
  rw [contDiff_euclidean]
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => logRadius q.1 := contDiff_logRadius.comp contDiff_fst
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, spiralBand_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, spiralBand_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, spiralBand_apply_two]
    fun_prop

/-- Running once through the spiral band translates by twice the generator of the lattice. -/
theorem spiralBand_add_one (τ s : ℝ) :
    spiralBand (τ + 1, s) - spiralBand (τ, s) = !₂[192, 192, 0] := by
  have h : 2 * π * (τ + 1) = 2 * π * τ + 2 * π := by ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, spiralBand_apply_zero, logRadius_add_one]
    simp
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, spiralBand_apply_one, logRadius_add_one]
    simp
    ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, spiralBand_apply_two, h, sin_add_two_pi]
    simp

/-- The vector `(192, 192, 0)` is in the lattice of the exponential polar covering. -/
theorem two_period_mem_lattice : (!₂[192, 192, 0] : EuclideanSpace ℝ (Fin 3)) ∈ lattice := by
  rw [mem_lattice_iff]
  exact ⟨2, by simp; norm_num, by simp; norm_num, by simp⟩

/-- The image of the spiral band under the exponential polar covering: the point at distance
`(8 - 2 cos (2π τ)) exp (-π s / 192)` from the third axis, at the polar angle `4π τ + π` and at
the height `16 sin (2π τ)`. -/
theorem cover_spiralBand (τ s : ℝ) :
    cover (spiralBand (τ, s)) =
      !₂[-((8 - 2 * cos (2 * π * τ)) * exp (-(π / 192 * s)) * cos (4 * π * τ)),
        -((8 - 2 * cos (2 * π * τ)) * exp (-(π / 192 * s)) * sin (4 * π * τ)),
        16 * sin (2 * π * τ)] := by
  have hpi := pi_pos.ne'
  have hr := coilRadius_pos τ
  have hU : π / 96 * (spiralBand (τ, s) 0 - spiralBand (τ, s) 1) =
      Real.log (8 - 2 * cos (2 * π * τ)) + -(π / 192 * s) := by
    rw [spiralBand_apply_zero, spiralBand_apply_one]
    unfold logRadius
    field_simp
    ring
  have hV : π / 96 * (spiralBand (τ, s) 0 + spiralBand (τ, s) 1) = 4 * π * τ - π := by
    rw [spiralBand_apply_zero, spiralBand_apply_one]
    field_simp
    ring
  unfold cover
  rw [hU, hV, exp_add, exp_log hr, cos_sub_pi, sin_sub_pi, spiralBand_apply_two]
  ext i
  fin_cases i <;> simp

/-- The coordinates `(v, u) = (x + y, x - y)` in the source of the exponential polar
covering. -/
def sumDiff (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 0 + p 1, p 0 - p 1)

/-- The coordinates `(x + y, x - y)` are differentiable. -/
theorem differentiable_sumDiff : Differentiable ℝ sumDiff := by
  have h0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 0 : ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have h1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℝ) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  exact (h0.add h1).prodMk (h0.sub h1)

/-- The coordinates `(x + y, x - y)` of a point of the spiral band. -/
theorem sumDiff_spiralBand (q : ℝ × ℝ) :
    sumDiff (spiralBand q) = (384 * q.1 - 96, logRadius q.1 - q.2 / 2) := by
  unfold sumDiff
  rw [spiralBand_apply_zero, spiralBand_apply_one]
  ext
  · simp only
    ring
  · simp only
    ring

/-- The differential of the spiral band is injective. -/
theorem injective_fderiv_spiralBand (τ s : ℝ) :
    Function.Injective (fderiv ℝ spiralBand (τ, s)) := by
  have hb : DifferentiableAt ℝ spiralBand (τ, s) := contDiff_spiralBand.differentiable (by simp) _
  refine injective_fderiv_of_comp (differentiable_sumDiff _) hb ?_
  have hcomp : sumDiff ∘ spiralBand =
      fun q : ℝ × ℝ => (384 * q.1 - 96, logRadius q.1 - q.2 / 2) := funext sumDiff_spiralBand
  rw [hcomp]
  have hl : Differentiable ℝ fun q : ℝ × ℝ => logRadius q.1 :=
    (contDiff_logRadius.comp contDiff_fst).differentiable (by simp)
  have hd : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (384 * q.1 - 96, logRadius q.1 - q.2 / 2)) (τ, s) := by
    have h1 : Differentiable ℝ fun q : ℝ × ℝ => 384 * q.1 - 96 := by fun_prop
    have h2 : Differentiable ℝ fun q : ℝ × ℝ => logRadius q.1 - q.2 / 2 := by fun_prop
    exact (h1.prodMk h2) _
  have hA : HasDerivAt (fun t : ℝ => (384 * t - 96, logRadius t - s / 2))
      (384, 384 * sin (2 * π * τ) / (8 - 2 * cos (2 * π * τ))) τ := by
    refine HasDerivAt.prodMk ?_ ((hasDerivAt_logRadius τ).sub_const _)
    simpa using ((hasDerivAt_id τ).const_mul 384).sub_const 96
  have hB : HasDerivAt (fun t : ℝ => (384 * τ - 96, logRadius τ - t / 2)) (0, -(1 / 2)) s := by
    refine (hasDerivAt_const s _).prodMk ?_
    simpa using ((hasDerivAt_id s).div_const 2).const_sub (logRadius τ)
  refine injective_fderiv_of_partials hd hA hB ?_
  simp only
  norm_num

/-- The logarithm of the distance from the third axis changes by at least `2/5` times the scale
`96 / π` between the nearest and the farthest point of the straightened curl. -/
theorem two_fifths_le_log : 2 / 5 ≤ Real.log 10 - Real.log 6 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 10)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith

/-- Two points of the spiral band differ by an element of the lattice only if they have the same
coordinate across the band and their coordinates along the band differ by an integer. -/
theorem spiralBand_sub_mem_lattice {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : spiralBand (τ, s) - spiralBand (τ', s') ∈ lattice) : s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff _).1 h
  simp only [PiLp.sub_apply, spiralBand_apply_zero, spiralBand_apply_one, spiralBand_apply_two]
    at h0 h1 h2
  have hV : τ = τ' + m / 2 := by linarith
  have hU : logRadius τ - s / 2 = logRadius τ' - s' / 2 := by linarith
  have hang : 2 * π * τ = 2 * π * τ' + m * π := by rw [hV]; ring
  rcases Int.even_or_odd m with hm | hm
  · obtain ⟨j, rfl⟩ := hm
    have hang' : 2 * π * τ = 2 * π * τ' + j * (2 * π) := by rw [hang]; push_cast; ring
    have hl : logRadius τ = logRadius τ' := by
      unfold logRadius
      rw [hang', cos_add_int_mul_two_pi]
    refine ⟨by linarith, -j, ?_⟩
    rw [hV]
    push_cast
    ring
  · exfalso
    have hsin : sin (2 * π * τ) = -sin (2 * π * τ') := by
      rw [hang, sin_add_int_mul_pi, hm.neg_one_zpow]
      ring
    have hcos : cos (2 * π * τ) = -cos (2 * π * τ') := by
      rw [hang, cos_add_int_mul_pi, hm.neg_one_zpow]
      ring
    have hs0 : sin (2 * π * τ') = 0 := by linarith
    have hc2 : cos (2 * π * τ') ^ 2 = 1 := by
      have := sin_sq_add_cos_sq (2 * π * τ')
      rw [hs0] at this
      linarith
    have hpi := pi_pos
    have hpi4 := pi_le_four
    have hlog := two_fifths_le_log
    have hs1 := abs_le.1 hs
    have hs2 := abs_le.1 hs'
    have key : 96 / π * (Real.log (8 - 2 * cos (2 * π * τ)) -
        Real.log (8 - 2 * cos (2 * π * τ'))) = (s - s') / 2 := by
      unfold logRadius at hU
      linarith
    have hscale : 24 ≤ 96 / π := by
      rw [le_div_iff₀ hpi]
      linarith
    rw [hcos] at key
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hc2) with hc | hc
    · rw [hc] at key
      norm_num at key
      nlinarith
    · rw [hc] at key
      norm_num at key
      nlinarith

/-- The spiral band is a family of bands modulo the lattice. -/
theorem isBandFamilyMod_spiralBand : IsBandFamilyMod lattice fun _ : Fin 1 => spiralBand :=
  ⟨fun _ => contDiff_spiralBand,
    fun _ τ s => by rw [spiralBand_add_one]; exact two_period_mem_lattice,
    fun _ τ s _ => injective_fderiv_spiralBand τ s,
    fun i j _ _ _ _ hs hs' h =>
      ⟨Subsingleton.elim i j, spiralBand_sub_mem_lattice hs hs' h⟩⟩

/-! ### From the ribbon of the straightened curl to the spiral band -/

/-- The core of the image of the spiral band is the straightened curl. -/
theorem cover_spiralBand_zero (τ : ℝ) :
    cover (spiralBand (τ, 0)) = straightCurve 1 (2 * π * τ) := by
  rw [cover_spiralBand]
  have h : 4 * π * τ = 2 * (2 * π * τ) := by ring
  ext i
  fin_cases i <;> simp [straightCurve, h]

/-- The derivative across the image of the spiral band, on its core: a positive multiple of the
field pointing to the third axis. -/
theorem hasDerivAt_cover_spiralBand (τ : ℝ) :
    HasDerivAt (fun t : ℝ => cover (spiralBand (τ, t)))
      ((π / 192) • straightField 1 (2 * π * τ)) 0 := by
  have he : HasDerivAt (fun t : ℝ => exp (-(π / 192 * t))) (-(π / 192)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(π / 192 * t)) (-(π / 192)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (π / 192)).neg).congr_deriv (by simp)
    exact h1.exp.congr_deriv (by simp)
  have hfun : (fun t : ℝ => cover (spiralBand (τ, t))) = fun t : ℝ =>
      (!₂[-((8 - 2 * cos (2 * π * τ)) * exp (-(π / 192 * t)) * cos (4 * π * τ)),
        -((8 - 2 * cos (2 * π * τ)) * exp (-(π / 192 * t)) * sin (4 * π * τ)),
        16 * sin (2 * π * τ)] : EuclideanSpace ℝ (Fin 3)) := funext fun t => cover_spiralBand τ t
  have h : 2 * (2 * π * τ) = 4 * π * τ := by ring
  have hval : (π / 192) • straightField 1 (2 * π * τ) =
      (!₂[-((8 - 2 * cos (2 * π * τ)) * -(π / 192) * cos (4 * π * τ)),
        -((8 - 2 * cos (2 * π * τ)) * -(π / 192) * sin (4 * π * τ)), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i
    · simp [straightField, h]
      ring
    · simp [straightField, h]
      ring
    · simp [straightField]
  rw [hfun, hval, Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (((he.const_mul (8 - 2 * cos (2 * π * τ))).mul_const (cos (4 * π * τ))).neg)
  · exact (((he.const_mul (8 - 2 * cos (2 * π * τ))).mul_const (sin (4 * π * τ))).neg)
  · exact hasDerivAt_const _ _

/-- The thin ribbon along the straightened curl in the direction of the third axis is isotopic to
the image of the spiral band under the exponential polar covering. -/
theorem isotopic_curveRibbon_spiralBand {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (curveBand (fun _ : Fin 1 => straightCurve 1) (fun _ => straightField 1) w))
    {K K' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = curveRibbon (straightCurve 1) (straightField 1) w)
    (hK' : (K' : Set (EuclideanSpace ℝ (Fin 3))) =
      cover '' bandSet (fun _ : Fin 1 => spiralBand)) : K.IsotopicB K' := by
  have hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun (_ : Fin 1) (p : ℝ × ℝ) => cover (spiralBand p)) :=
    isLatticeCover_cover.isBandFamily isBandFamilyMod_spiralBand
  have hc : ContDiff ℝ ∞ (straightCurve 1) :=
    contDiff_straightCurve.comp (f := fun θ : ℝ => ((1 : ℝ), θ)) (by fun_prop)
  have hv : ContDiff ℝ ∞ (straightField 1) :=
    contDiff_straightField.comp (f := fun θ : ℝ => ((1 : ℝ), θ)) (by fun_prop)
  have hL : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (curveBand (fun _ : Fin 1 => straightCurve 1) (fun _ => straightField 1) w) :=
    hK.trans (bandSet_curveBand_eq_curveRibbon _ _ hw).symm
  have hL' : (K' : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => cover (spiralBand p)) :=
    hK'.trans (bandSet_comp cover _).symm
  refine FramedLink.isotopic_of_core_eq hb hb' (fun _ s => ?_) (fun i s => ?_) hL hL'
  · rw [curveBand_zero_right, cover_spiralBand_zero]
  · refine ⟨π / (192 * w), by positivity, 0, ?_⟩
    have h1 : fderiv ℝ (fun p : ℝ × ℝ => cover (spiralBand p)) (s, 0) (0, 1) =
        (π / 192) • straightField 1 (2 * π * s) :=
      fderiv_apply_zero_one ((contDiff_cover.comp contDiff_spiralBand).differentiable
        (by simp) _) (hasDerivAt_cover_spiralBand s)
    have h2 : fderiv ℝ (curveBand (fun _ : Fin 1 => straightCurve 1)
        (fun _ => straightField 1) w i) (s, 0) (0, 1) = w • straightField 1 (2 * π * s) := by
      refine fderiv_apply_zero_one
        ((contDiff_curveBand (fun _ => hc) (fun _ => hv) w i).differentiable (by simp) _) ?_
      simp only [curveBand_apply]
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul w).smul_const
        (straightField 1 (2 * π * s))).const_add (straightCurve 1 (2 * π * s))
      simpa using h3
    rw [h1, h2, zero_smul, add_zero, smul_smul]
    congr 1
    field_simp

/-! ### From the spiral band to the band of the kink -/

/-- The zigzag vanishes only at the integer multiples of `192`. -/
theorem exists_int_of_zig_eq_zero {v : ℝ} (h : zig v = 0) : ∃ k : ℤ, v = 192 * k := by
  obtain ⟨k, -, hk, -⟩ := exists_int_of_abs_zig_lt (v := v) (by rw [h]; norm_num)
  rw [h] at hk
  have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h0 := (mul_eq_zero.1 hk.symm).resolve_left hne
  exact ⟨k, by linarith⟩

/-- The zigzag at `v` has the sign of `sin (π v / 192)`. -/
theorem zig_mul_sin_nonneg (v : ℝ) : 0 ≤ zig v * sin (π * v / 192) := by
  obtain ⟨k, hk, -⟩ := exists_int_zig v
  have h1 := zig_add_int (v - 192 * k) k
  rw [sub_add_cancel] at h1
  have h2 : sin (π * v / 192) = (-1) ^ k * sin (π * (v - 192 * k) / 192) := by
    have e : π * v / 192 = π * (v - 192 * k) / 192 + k * π := by ring
    rw [e, sin_add_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_zpow]
    norm_num
  have e : zig v * sin (π * v / 192) =
      zig (v - 192 * k) * sin (π * (v - 192 * k) / 192) := by
    rw [h1, h2]
    linear_combination (zig (v - 192 * k) * sin (π * (v - 192 * k) / 192)) * hsq
  rw [e]
  set r := v - 192 * k with hr
  have hr' := abs_le.1 hk
  have hz0 : zig 0 = 0 := zig_of_abs_le (by norm_num)
  have hpi := pi_pos
  rcases le_total 0 r with h0 | h0
  · have hz : 0 ≤ zig r := by
      have := monotoneOn_zig (a := 0) (b := r) ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr'.2⟩ h0
      rwa [hz0] at this
    have hs : 0 ≤ sin (π * r / 192) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [hr'.2])
    exact mul_nonneg hz hs
  · have hz : zig r ≤ 0 := by
      have := monotoneOn_zig (a := r) (b := 0) ⟨hr'.1, by linarith⟩ ⟨by norm_num, by norm_num⟩ h0
      rwa [hz0] at this
    have hs : sin (π * r / 192) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by
        rw [div_le_iff₀ (by norm_num), zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hpi.le h0) (by
        rw [le_div_iff₀ (by norm_num)]
        nlinarith [hr'.1])
    exact mul_nonneg_of_nonpos_of_nonpos hz hs

/-- Running once through the band of the kink translates by `(192, 192, 0)`. -/
theorem kinkBand_add_one_eq (τ s : ℝ) :
    kinkBand (τ + 1, s) - kinkBand (τ, s) = !₂[192, 192, 0] := by
  have hg := glide_add_one τ s
  have e : glide (τ, s) + 192 * ((2 : ℤ) : ℝ) = glide (τ + 1, s) := by
    rw [hg]
    push_cast
    ring
  have hz : zig (glide (τ + 1, s)) = zig (glide (τ, s)) := by
    have h := zig_add_int (glide (τ, s)) 2
    rw [e] at h
    rw [h]
    norm_num
  have hs : sgn (glide (τ + 1, s)) = sgn (glide (τ, s)) := by
    have h := sgn_add_int (glide (τ, s)) 2
    rw [e] at h
    rw [h]
    norm_num
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, kinkBand_apply_zero]
    rw [hz, hg]
    simp
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, kinkBand_apply_one]
    rw [hz, hg]
    simp
    ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, kinkBand_apply_two]
    rw [hz, hs]
    simp

/-- The band of the kink, run through from the parameter `-1/4`: its core starts at the point of
the kink nearest to the third axis on the side of the negative first coordinates, as does the
core of the spiral band. -/
def shiftedKinkBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  kinkBand (q.1 - 1 / 4, q.2)

/-- The shifted band of the kink is smooth. -/
theorem contDiff_shiftedKinkBand : ContDiff ℝ ∞ shiftedKinkBand :=
  contDiff_kinkBand.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- The shifted band of the kink sweeps out the same set as the band of the kink. -/
theorem bandSet_shiftedKinkBand :
    bandSet (fun _ : Fin 1 => shiftedKinkBand) = bandSet (fun _ : Fin 1 => kinkBand) := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s - 1 / 4, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s + 1 / 4, t, ht, by simp [shiftedKinkBand]⟩

/-- The shifted band of the kink is a family of bands modulo the lattice. -/
theorem isBandFamilyMod_shiftedKinkBand :
    IsBandFamilyMod lattice fun _ : Fin 1 => shiftedKinkBand := by
  obtain ⟨-, h2, h3, h4⟩ := isBandFamilyMod_kinkBand
  refine ⟨fun _ => contDiff_shiftedKinkBand, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩
  · have e : s + 1 - 1 / 4 = s - 1 / 4 + 1 := by ring
    show kinkBand (s + 1 - 1 / 4, t) - kinkBand (s - 1 / 4, t) ∈ lattice
    rw [e]
    exact h2 i _ t
  · have e : shiftedKinkBand = fun q : ℝ × ℝ => kinkBand (q - ((1 / 4 : ℝ), (0 : ℝ))) := by
      funext q
      have e1 : q - ((1 / 4 : ℝ), (0 : ℝ)) = (q.1 - 1 / 4, q.2) :=
        Prod.ext rfl (sub_zero q.2)
      rw [e1]
      rfl
    show Function.Injective (fderiv ℝ shiftedKinkBand (s, t))
    rw [e, fderiv_comp_sub]
    have e2 : ((s, t) : ℝ × ℝ) - ((1 / 4 : ℝ), (0 : ℝ)) = (s - 1 / 4, t) := by simp
    rw [e2]
    exact h3 i _ t ht
  · obtain ⟨hij, htt, k, hk⟩ := h4 i j (s - 1 / 4) t (s' - 1 / 4) t' ht ht' h
    exact ⟨hij, htt, k, by linarith⟩

/-- The maps of the strip joining the spiral band, for `u = 0`, to the shifted band of the kink,
for `u = 1`, along straight lines in the source of the exponential polar covering. -/
def curlFamily (u : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - u) • spiralBand q + u • shiftedKinkBand q

/-- The family joining the spiral band to the band of the kink is jointly smooth. -/
theorem contDiff_curlFamily_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => curlFamily p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).smul (contDiff_spiralBand.comp contDiff_snd)).add
    (contDiff_fst.smul (contDiff_shiftedKinkBand.comp contDiff_snd))

/-- Each map of the family joining the spiral band to the band of the kink is smooth. -/
theorem contDiff_curlFamily (u : ℝ) : ContDiff ℝ ∞ (curlFamily u) :=
  (contDiff_spiralBand.const_smul (1 - u)).add (contDiff_shiftedKinkBand.const_smul u)

/-- The family starts at the spiral band. -/
theorem curlFamily_zero : curlFamily 0 = spiralBand := by
  funext q
  simp [curlFamily]

/-- The family ends at the shifted band of the kink. -/
theorem curlFamily_one : curlFamily 1 = shiftedKinkBand := by
  funext q
  simp [curlFamily]

/-- Running once through a map of the family translates by `(192, 192, 0)`. -/
theorem curlFamily_add_one (u τ s : ℝ) :
    curlFamily u (τ + 1, s) - curlFamily u (τ, s) = !₂[192, 192, 0] := by
  have e : τ + 1 - 1 / 4 = τ - 1 / 4 + 1 := by ring
  have h1 := spiralBand_add_one τ s
  have h2 : shiftedKinkBand (τ + 1, s) - shiftedKinkBand (τ, s) = !₂[192, 192, 0] := by
    show kinkBand (τ + 1 - 1 / 4, s) - kinkBand (τ - 1 / 4, s) = _
    rw [e]
    exact kinkBand_add_one_eq _ s
  have e3 : curlFamily u (τ + 1, s) - curlFamily u (τ, s) =
      (1 - u) • (spiralBand (τ + 1, s) - spiralBand (τ, s)) +
        u • (shiftedKinkBand (τ + 1, s) - shiftedKinkBand (τ, s)) := by
    simp only [curlFamily]
    module
  rw [e3, h1, h2]
  module

/-- On the core the lengthwise coordinate of the shifted band of the kink is `384 τ - 96`. -/
theorem glide_sub_quarter (τ : ℝ) : glide (τ - 1 / 4, 0) = 384 * τ - 96 := by
  simp [glide]
  ring

/-- The coordinates `(x + y, x - y)` of a point of a map of the family. -/
theorem sumDiff_curlFamily (u : ℝ) (q : ℝ × ℝ) :
    sumDiff (curlFamily u q) =
      ((1 - u) * (384 * q.1 - 96) + u * glide (q.1 - 1 / 4, q.2),
        (1 - u) * (logRadius q.1 - q.2 / 2) + u * (zig (glide (q.1 - 1 / 4, q.2)) - q.2 / 2)) := by
  unfold sumDiff curlFamily shiftedKinkBand
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spiralBand_apply_zero,
    spiralBand_apply_one, kinkBand_apply_zero, kinkBand_apply_one]
  ext
  · simp only
    ring
  · simp only
    ring

/-- Along the cores the differential of each map of the family is injective. -/
theorem injective_fderiv_curlFamily {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    Function.Injective (fderiv ℝ (curlFamily u) (τ, 0)) := by
  have hb : DifferentiableAt ℝ (curlFamily u) (τ, 0) :=
    (contDiff_curlFamily u).differentiable (by simp) _
  refine injective_fderiv_of_comp (differentiable_sumDiff _) hb ?_
  have hcomp : sumDiff ∘ curlFamily u = fun q : ℝ × ℝ =>
      ((1 - u) * (384 * q.1 - 96) + u * glide (q.1 - 1 / 4, q.2),
        (1 - u) * (logRadius q.1 - q.2 / 2) + u * (zig (glide (q.1 - 1 / 4, q.2)) - q.2 / 2)) :=
    funext (sumDiff_curlFamily u)
  have hd : DifferentiableAt ℝ (sumDiff ∘ curlFamily u) (τ, 0) :=
    (differentiable_sumDiff _).comp _ hb
  rw [hcomp] at hd ⊢
  set ε := squareWave (4 * (τ - 1 / 4)) with hε
  set L := 384 * sin (2 * π * τ) / (8 - 2 * cos (2 * π * τ)) with hL
  have hg0 := glide_sub_quarter τ
  have hsg : sgn (384 * τ - 96) = ε := by
    rw [hε]
    unfold sgn
    congr 1
    ring
  have hA : HasDerivAt (fun t : ℝ => ((1 - u) * (384 * t - 96) + u * glide (t - 1 / 4, 0),
      (1 - u) * (logRadius t - 0 / 2) + u * (zig (glide (t - 1 / 4, 0)) - 0 / 2)))
      (384, (1 - u) * L + u * (ε * 384)) τ := by
    have hlin : HasDerivAt (fun t : ℝ => 384 * t - 96) 384 τ := by
      simpa using ((hasDerivAt_id τ).const_mul 384).sub_const 96
    have hgl : HasDerivAt (fun t : ℝ => glide (t - 1 / 4, 0)) 384 τ := by
      have e : (fun t : ℝ => glide (t - 1 / 4, 0)) = fun t : ℝ => 384 * t - 96 :=
        funext glide_sub_quarter
      rw [e]
      exact hlin
    have hz : HasDerivAt (fun t : ℝ => zig (glide (t - 1 / 4, 0))) (ε * 384) τ := by
      have h := (hasDerivAt_zig (glide (τ - 1 / 4, 0))).comp τ hgl
      rwa [hg0, hsg] at h
    have h1 : HasDerivAt (fun t : ℝ => (1 - u) * (384 * t - 96) + u * glide (t - 1 / 4, 0))
        384 τ :=
      ((hlin.const_mul (1 - u)).add (hgl.const_mul u)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (1 - u) * (logRadius t - 0 / 2) +
        u * (zig (glide (t - 1 / 4, 0)) - 0 / 2)) ((1 - u) * L + u * (ε * 384)) τ :=
      (((hasDerivAt_logRadius τ).sub_const _).const_mul (1 - u)).add
        ((hz.sub_const _).const_mul u)
    exact h1.prodMk h2
  have hB : HasDerivAt (fun t : ℝ => ((1 - u) * (384 * τ - 96) + u * glide (τ - 1 / 4, t),
      (1 - u) * (logRadius τ - t / 2) + u * (zig (glide (τ - 1 / 4, t)) - t / 2)))
      (u * (ε / 4), (1 - u) * -(1 / 2) + u * (ε * (ε / 4) - 1 / 2)) 0 := by
    have hgl : HasDerivAt (fun t : ℝ => glide (τ - 1 / 4, t)) (ε / 4) 0 :=
      hasDerivAt_glide_snd (τ - 1 / 4) 0
    have hz : HasDerivAt (fun t : ℝ => zig (glide (τ - 1 / 4, t))) (ε * (ε / 4)) 0 := by
      have h := (hasDerivAt_zig (glide (τ - 1 / 4, 0))).comp 0 hgl
      rwa [hg0, hsg] at h
    have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const 2
    have h1 : HasDerivAt (fun t : ℝ => (1 - u) * (384 * τ - 96) + u * glide (τ - 1 / 4, t))
        (u * (ε / 4)) 0 :=
      (hgl.const_mul u).const_add _
    have h2 : HasDerivAt (fun t : ℝ => (1 - u) * (logRadius τ - t / 2) +
        u * (zig (glide (τ - 1 / 4, t)) - t / 2))
        ((1 - u) * -(1 / 2) + u * (ε * (ε / 4) - 1 / 2)) 0 :=
      ((hhalf.const_sub _).const_mul (1 - u)).add ((hz.sub hhalf).const_mul u)
    exact h1.prodMk h2
  refine injective_fderiv_of_partials hd hA hB ?_
  simp only
  have hdet : 384 * ((1 - u) * -(1 / 2) + u * (ε * (ε / 4) - 1 / 2)) -
      ((1 - u) * L + u * (ε * 384)) * (u * (ε / 4)) =
      -192 + 96 * (u * (1 - u) * ε ^ 2) - u * (1 - u) * (ε * L) / 4 := by ring
  rw [hdet]
  have hε1 := abs_le.1 (abs_squareWave_le_one (4 * (τ - 1 / 4)))
  have hm0 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
  have hm1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have he0 : 0 ≤ ε ^ 2 := sq_nonneg _
  have he2 : ε ^ 2 ≤ 1 := by nlinarith
  have hx : |ε * L| ≤ 64 := by
    rw [abs_mul]
    calc |ε| * |L| ≤ 1 * 64 :=
          mul_le_mul (abs_squareWave_le_one _) (abs_deriv_logRadius_le τ) (abs_nonneg _)
            (by norm_num)
      _ = 64 := by norm_num
  have hx' := abs_le.1 hx
  have h1 : u * (1 - u) * ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : -(u * (1 - u) * (ε * L)) ≤ 16 := by nlinarith
  intro h
  linarith

/-- Two points of the core of a map of the family differ by an element of the lattice only if
their parameters differ by an integer: half a turn apart the spiral band and the band of the kink
are at distances from the third axis which differ in the same sense, and where these distances
agree the heights are opposite. -/
theorem curlFamily_sub_mem_lattice {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ τ' : ℝ}
    (h : curlFamily u (τ, 0) - curlFamily u (τ', 0) ∈ lattice) : ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff _).1 h
  simp only [curlFamily, shiftedKinkBand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, spiralBand_apply_zero, spiralBand_apply_one, spiralBand_apply_two,
    kinkBand_apply_zero, kinkBand_apply_one, kinkBand_apply_two, glide_sub_quarter] at h0 h1 h2
  have hV : τ = τ' + m / 2 := by linear_combination (h0 + h1) / 384
  have hU : (1 - u) * logRadius τ + u * zig (384 * τ - 96) =
      (1 - u) * logRadius τ' + u * zig (384 * τ' - 96) := by linear_combination h0 - h1
  have hH : (1 - u) * (16 * sin (2 * π * τ)) +
      u * (sgn (384 * τ - 96) * hill (zig (384 * τ - 96))) =
      (1 - u) * (16 * sin (2 * π * τ')) +
      u * (sgn (384 * τ' - 96) * hill (zig (384 * τ' - 96))) := by
    have e : ∀ x : ℝ, x - 0 / 4 = x := fun x => by ring
    simp only [e] at h2
    linarith
  rcases Int.even_or_odd m with hm | hm
  · obtain ⟨j, rfl⟩ := hm
    exact ⟨-j, by rw [hV]; push_cast; ring⟩
  · exfalso
    have hpi := pi_pos
    have hv : 384 * τ - 96 = 384 * τ' - 96 + 192 * m := by rw [hV]; ring
    have hang : 2 * π * τ = 2 * π * τ' + m * π := by rw [hV]; ring
    have hcos : cos (2 * π * τ) = -cos (2 * π * τ') := by
      rw [hang, cos_add_int_mul_pi, hm.neg_one_zpow]
      ring
    rw [hv, zig_add_int, hm.neg_one_zpow] at hU
    rw [hv, zig_add_int, sgn_add_int, hang, sin_add_int_mul_pi, hm.neg_one_zpow, neg_one_mul,
      neg_one_mul, neg_one_mul, hill_neg] at hH
    have hlr : logRadius τ = 96 / π * Real.log (8 + 2 * cos (2 * π * τ')) := by
      unfold logRadius
      rw [hcos]
      congr 2
      ring
    set v' := 384 * τ' - 96 with hv'
    set c := cos (2 * π * τ') with hc
    set z := zig v' with hz
    have hzc : z * c ≤ 0 := by
      have h3 := zig_mul_sin_nonneg v'
      have e : π * v' / 192 = 2 * π * τ' - π / 2 := by rw [hv']; ring
      rw [e, sin_sub_pi_div_two] at h3
      linarith
    have key : (1 - u) * (96 / π) * (Real.log (8 + 2 * c) - Real.log (8 - 2 * c)) =
        2 * u * z := by
      rw [hlr] at hU
      unfold logRadius at hU
      linear_combination hU
    have hc0 : c = 0 := by
      by_contra hne
      have hc1 := neg_one_le_cos (2 * π * τ')
      have hc2 := cos_le_one (2 * π * τ')
      have hpos : 0 < (Real.log (8 + 2 * c) - Real.log (8 - 2 * c)) * c := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : Real.log (8 + 2 * c) < Real.log (8 - 2 * c) :=
            Real.log_lt_log (by linarith) (by linarith)
          nlinarith
        · have : Real.log (8 - 2 * c) < Real.log (8 + 2 * c) :=
            Real.log_lt_log (by linarith) (by linarith)
          nlinarith
      have hscale : 0 < 96 / π := by positivity
      have h3 : (1 - u) * (96 / π * ((Real.log (8 + 2 * c) - Real.log (8 - 2 * c)) * c)) =
          2 * u * (z * c) := by linear_combination c * key
      have h4 : 0 < 96 / π * ((Real.log (8 + 2 * c) - Real.log (8 - 2 * c)) * c) :=
        mul_pos hscale hpos
      have hu1 : u = 1 := by
        by_contra hne1
        have h5 : 0 < 1 - u := by
          rcases lt_or_eq_of_le hu.2 with h6 | h6
          · linarith
          · exact absurd h6 hne1
        have h6 := mul_pos h5 h4
        have h7 : 2 * u * (z * c) ≤ 0 := by nlinarith [hu.1]
        linarith
      rw [hu1] at key
      have hz0 : z = 0 := by linarith
      obtain ⟨k, hk⟩ := exists_int_of_zig_eq_zero hz0
      apply hne
      have e : 2 * π * τ' = π / 2 + k * π := by
        have h8 : τ' = k / 2 + 1 / 4 := by linarith
        rw [h8]
        ring
      rw [hc, e, cos_add_int_mul_pi, cos_pi_div_two, mul_zero]
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hc0
    have hτ' : τ' = (2 * k + 1) / 4 := by
      have h5 : π * (2 * τ') = π * ((2 * k + 1) / 2) := by linarith
      have h6 := mul_left_cancel₀ hpi.ne' h5
      linarith
    have hv'k : v' = 192 * k := by
      rw [hv', hτ']
      ring
    have hz0 : z = 0 := by
      have h00 : zig 0 = 0 := zig_of_abs_le (by norm_num)
      have h5 := zig_add_int 0 k
      rw [zero_add, h00, mul_zero] at h5
      rw [hz, hv'k, h5]
    have hsg : sgn v' = (-1) ^ k := sgn_of_abs_sub_le (by rw [hv'k]; simp)
    have hsin : sin (2 * π * τ') = (-1) ^ k := by
      have e : 2 * π * τ' = π / 2 + k * π := by rw [hk]; ring
      rw [e, sin_add_int_mul_pi, sin_pi_div_two, mul_one]
    rw [hz0, hsg, hsin, hill_zero] at hH
    have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have h5 : (-1 : ℝ) ^ k * (32 * (1 - u) + 2 * u) = 0 := by linear_combination -hH
    rcases mul_eq_zero.1 h5 with h' | h'
    · exact hne h'
    · linarith [hu.1, hu.2]

/-- Each map of the family is a germ of a band modulo the lattice. -/
theorem isBandGermMod_curlFamily {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandGermMod lattice fun _ : Fin 1 => curlFamily u :=
  ⟨fun _ => contDiff_curlFamily u,
    fun _ s t => by rw [curlFamily_add_one]; exact two_period_mem_lattice,
    fun _ s => injective_fderiv_curlFamily hu s,
    fun i j _ _ h => ⟨Subsingleton.elim i j, curlFamily_sub_mem_lattice hu h⟩⟩

/-- The image of the spiral band under the exponential polar covering is isotopic to the
kink. -/
theorem isotopic_spiralBand_kink
    {K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      cover '' bandSet (fun _ : Fin 1 => spiralBand)) : K.IsotopicB kink := by
  have e0 : (fun _ : Fin 1 => curlFamily 0) = fun _ => spiralBand := by rw [curlFamily_zero]
  have e1 : (fun _ : Fin 1 => curlFamily 1) = fun _ => shiftedKinkBand := by rw [curlFamily_one]
  have h0 : IsBandFamilyMod lattice fun _ : Fin 1 => curlFamily 0 := by
    rw [e0]
    exact isBandFamilyMod_spiralBand
  have h1 : IsBandFamilyMod lattice fun _ : Fin 1 => curlFamily 1 := by
    rw [e1]
    exact isBandFamilyMod_shiftedKinkBand
  have hL : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      cover '' bandSet (fun _ : Fin 1 => curlFamily 0) := by rw [e0]; exact hK
  have hL' : (kink : Set (EuclideanSpace ℝ (Fin 3))) =
      cover '' bandSet (fun _ : Fin 1 => curlFamily 1) := by
    rw [e1, bandSet_shiftedKinkBand]
    rfl
  exact isLatticeCover_cover.isotopic_of_isBandGermMod (F := fun u (_ : Fin 1) => curlFamily u)
    (fun _ => contDiff_curlFamily_uncurry) (fun u hu => isBandGermMod_curlFamily hu) h0 h1 hL hL'

/-! ### The circle with a field making one turn is the kink -/

/-- The ribbon of half-width `w` along the circle of radius `2` in the plane of the first two
coordinates, in the direction of the field `-cos θ e_ρ + sin θ e_z`, where
`e_ρ = (cos θ, sin θ, 0)`: the field makes one full turn about the circle when the circle is run
through once, and each edge of the ribbon has linking number `1` with the circle run through in
the same sense. -/
def twistRibbon (w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ θ a : ℝ, |a| ≤ w ∧ (!₂[2 * cos θ, 2 * sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
    a • (!₂[-(cos θ * cos θ), -(cos θ * sin θ), sin θ] : EuclideanSpace ℝ (Fin 3)) = x}

/-- The ribbon along the circle with the field making one turn is the ribbon of the first curve
of the torus family with the field of the family. -/
theorem twistRibbon_eq (w : ℝ) : twistRibbon w = curveRibbon (coilCurve 0) turnField w := by
  rw [← curveRibbon_neg]
  have e1 : ∀ θ : ℝ, coilCurve 0 θ = !₂[2 * cos θ, 2 * sin θ, 0] := by
    intro θ
    ext i
    fin_cases i <;> simp [coilCurve]
  have e2 : ∀ θ : ℝ, -turnField θ = !₂[-(cos θ * cos θ), -(cos θ * sin θ), sin θ] := by
    intro θ
    ext i
    fin_cases i <;> simp [turnField]
  simp only [curveRibbon, e1, e2, twistRibbon]

/-- **The circle with a field making one turn is the kink.**  For every small enough `w > 0`
the ribbon of half-width `w` along the circle of radius `2` with the field making one full turn
about it is a framed knot in `ℝ³`, and this framed knot is isotopic to the kink. -/
theorem exists_pos_forall_isotopic_kink :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      (∃ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (K : Set (EuclideanSpace ℝ (Fin 3))) = twistRibbon w) ∧
      ∀ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (K : Set (EuclideanSpace ℝ (Fin 3))) = twistRibbon w → K.IsotopicB kink := by
  obtain ⟨ε₂, hε₂, H2⟩ := exists_pos_forall_isotopic_curveRibbon (C := coilCurve)
    (V := fun _ => turnField) contDiff_coilCurve (contDiff_turnField.comp contDiff_snd)
    coilCurve_periodic (fun _ => turnField_periodic)
    (fun u hu s t h => coilCurve_injective hu.1 h)
    (fun u _ t => linearIndependent_coilCurve u t)
  obtain ⟨ε₃, hε₃, H3⟩ := exists_pos_forall_isotopic_curveRibbon (C := fun _ => coilCurve 1)
    (V := switchField)
    (contDiff_coilCurve.comp (f := fun p : ℝ × ℝ => ((1 : ℝ), p.2)) (by fun_prop))
    contDiff_switchField (fun _ => coilCurve_periodic 1) switchField_periodic
    (fun _ _ s t h => coilCurve_injective zero_le_one h)
    (fun u hu t => linearIndependent_switchField hu t)
  obtain ⟨ε₄, hε₄, H4⟩ := exists_pos_forall_isotopic_curveRibbon (C := straightCurve)
    (V := straightField) contDiff_straightCurve contDiff_straightField straightCurve_periodic
    straightField_periodic (fun u _ s t h => straightCurve_injective u h)
    (fun u _ t => linearIndependent_straightCurve u t)
  refine ⟨min ε₂ (min ε₃ ε₄), lt_min hε₂ (lt_min hε₃ hε₄), fun w hw hwε => ?_⟩
  have hw2 : w ≤ ε₂ := hwε.trans (min_le_left _ _)
  have hw3 : w ≤ ε₃ := hwε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw4 : w ≤ ε₄ := hwε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hb1, hb2, I2⟩ := H2 w hw hw2
  obtain ⟨-, hb3, I3⟩ := H3 w hw hw3
  obtain ⟨-, hb4, I4⟩ := H4 w hw hw4
  refine ⟨⟨⟨bandSet (curveBand (fun _ : Fin 1 => coilCurve 0) (fun _ => turnField) w), 1, _,
    hb1, rfl⟩, (bandSet_curveBand_eq_curveRibbon _ _ hw).trans (twistRibbon_eq w).symm⟩,
    fun K hK => ?_⟩
  let K₂ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand (fun _ : Fin 1 => coilCurve 1) (fun _ => turnField) w), 1, _, hb2, rfl⟩
  have hK₂ : (K₂ : Set (EuclideanSpace ℝ (Fin 3))) = curveRibbon (coilCurve 1) turnField w :=
    bandSet_curveBand_eq_curveRibbon _ _ hw
  let K₃ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand (fun _ : Fin 1 => coilCurve 1) (fun _ => switchField 1) w), 1, _, hb3,
      rfl⟩
  have hK₃ : (K₃ : Set (EuclideanSpace ℝ (Fin 3))) = curveRibbon (coilCurve 1) (switchField 1) w :=
    bandSet_curveBand_eq_curveRibbon _ _ hw
  let K₄ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand (fun _ : Fin 1 => straightCurve 1) (fun _ => straightField 1) w), 1, _,
      hb4, rfl⟩
  have hK₄ : (K₄ : Set (EuclideanSpace ℝ (Fin 3))) =
      curveRibbon (straightCurve 1) (straightField 1) w := bandSet_curveBand_eq_curveRibbon _ _ hw
  have i2 : K.IsotopicB K₂ := I2 K K₂ (hK.trans (twistRibbon_eq w)) hK₂
  have i3 : K₂.IsotopicB K₃ := I3 K₂ K₃ (by rw [hK₂, switchField_zero]) hK₃
  have i4 : K₃.IsotopicB K₄ :=
    I4 K₃ K₄ (by rw [hK₃, straightCurve_zero, straightField_zero]) hK₄
  have i5 : K₄.IsotopicB (isLatticeCover_cover.link isBandFamilyMod_spiralBand) :=
    isotopic_curveRibbon_spiralBand hw hb4 hK₄ rfl
  have i6 : (isLatticeCover_cover.link isBandFamilyMod_spiralBand).IsotopicB kink :=
    isotopic_spiralBand_kink rfl
  exact Relation.EqvGen.trans _ _ _ i2 (Relation.EqvGen.trans _ _ _ i3
    (Relation.EqvGen.trans _ _ _ i4 (Relation.EqvGen.trans _ _ _ i5 i6)))

end Skein.Kink

namespace Skein.SkeinModule

open Skein.TorusChart Skein.HopfTriple Skein.Kink

/-- **The framing relation for an explicit right-handed twist.**  Let `ψ` be a smooth angle
equal to `0` before `-1` and to `2π` after `1`, let `L` be the flat band around a meridian of
the torus chart of `ℝ³` and `L'` the band around the same meridian whose cross-sections lie
along `(cos ψ, sin ψ)`, so that it makes one full right-handed turn about its core.  Then
`[L'] = -A³ [L]` in the Kauffman bracket skein module of `ℝ³`: the twisted band is isotopic to
the kink, whose class is computed from its skein triple, and the flat band is a trivial framed
knot.  For `ψ = Skein.twistAngle` these are two framed knots which `Skein.IsFramingTwist`
relates. -/
theorem mk_twistBand_eq_neg_smul (R : Type*) [CommRing R] (A : Rˣ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, t ≤ -1 → ψ t = 0) (h1 : ∀ t, 1 ≤ t → ψ t = 2 * π)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun _ : Fin 1 => torusChart ∘ turnCore (fun _ => 1) fun _ => 0))
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun _ : Fin 1 =>
      torusChart ∘ turnCore (fun t => Real.cos (ψ t)) fun t => Real.sin (ψ t))) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L' =
      -((A : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) := by
  obtain ⟨ε₁, hε₁, T1⟩ := exists_pos_isotopic_turnBand_uniform hψ h0 h1
  obtain ⟨ε₂, hε₂, T2⟩ := exists_pos_forall_isotopic_kink
  obtain ⟨⟨K, hK⟩, hiso⟩ := T2 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _)
  have h1 : L'.IsotopicB K := T1 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _) L' K hL' hK
  have h2 : L'.IsotopicB kink := Relation.EqvGen.trans _ _ _ h1 (hiso K hK)
  rw [SkeinModule.mk_eq_of_isotopic _ R A h2, mk_kink, mk_turnBand_flat R A hL, smul_neg, neg_neg,
    smul_smul]

end Skein.SkeinModule
