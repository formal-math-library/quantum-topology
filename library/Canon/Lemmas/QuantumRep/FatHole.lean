/-
The thickened punctured plane in a solid torus with a fat hole, and the flat unknot through the
hole.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.PuncturedDisc
import Canon.Lemmas.QuantumRep.Thickened
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Skein.FlatUnknot

/-!
# The punctured plane around a fat hole

The complement of the image of the standard map of the thickened punctured plane
`(ℂ ∖ 0) × ℝ` into `ℝ³` is a line, and no framed link passes through a line.  This file maps the
thickened punctured plane into `ℝ³` around a hole that is wide enough for a band: the tube map
`F (s, w) = ((3/2 + Re ρ w) cos s, (3/2 + Re ρ w) sin s, Im ρ w)`, with the radial map
`ρ w = 3 w / √(1 + 4 ‖w‖²)` of the plane onto the disc of radius `3/2`, wraps `ℝ × ℂ` around an
open solid torus of revolution, and `(z, t) ↦ F (arctan t, z (1 + 1/‖z‖) / 2)` sends the
thickened punctured plane into the part `‖w‖ > 1/2` of half of this solid torus.  The flat unknot,
the band of heights `[-1, 1]` over the circle of radius `3/2`, runs along the core of the tube,
inside `‖w‖ ≤ 1/√5`: it passes through the hole, and a meridian of the tube links it once.

## Main definitions

* `QuantumRep.fatRadial`: the radial map `ρ`.
* `QuantumRep.fatTube`: the tube map `F`.
* `QuantumRep.fatAxis`: the points of the tube over which the band of the flat unknot lies.
* `QuantumRep.fatChart`: a chart of the tube, a left inverse of `fatEmbedding`.
* `QuantumRep.fatEmbedding`: the map `(z, t) ↦ F (arctan t, fatCollar z)`.

## Main results

* `QuantumRep.fatTube_eq_imp`: the tube map is injective up to its period.
* `QuantumRep.neg_fatTube`: the point reflection of `ℝ³` reads the tube backwards.
* `QuantumRep.flatUnknotBand_eq_fatTube`: the band of the flat unknot in the tube.
* `QuantumRep.linkingIntegral_fatTube_meridian`: the meridian of the tube links the core once.
* `QuantumRep.preservesAt_fatEmbedding_or_neg`: `fatEmbedding` or its point reflection preserves
  orientation on the thickened punctured plane.
* `QuantumRep.exists_fatTube_embedding`: for every orientation of the plane, the tube map or its
  point reflection with all the properties used to pair the thickened punctured plane with the
  flat unknot.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantumRep

/-! ### The radial maps -/

/-- The radial map `w ↦ 3 w / √(1 + 4 ‖w‖²)` of the plane onto the open disc of radius `3/2`. -/
def fatRadial (w : ℂ) : ℂ := (3 / Real.sqrt (1 + 4 * ‖w‖ ^ 2)) • w

/-- The inverse `v ↦ v / √(9 - 4 ‖v‖²)` of `fatRadial`, on the open disc of radius `3/2`. -/
def fatRadialInv (v : ℂ) : ℂ := (1 / Real.sqrt (9 - 4 * ‖v‖ ^ 2)) • v

/-- The number `1 + 4 ‖w‖²` is positive. -/
theorem one_add_four_mul_sq_pos (w : ℂ) : 0 < 1 + 4 * ‖w‖ ^ 2 := by positivity

/-- The norm of `fatRadial w`. -/
theorem norm_fatRadial (w : ℂ) : ‖fatRadial w‖ = 3 * ‖w‖ / Real.sqrt (1 + 4 * ‖w‖ ^ 2) := by
  have h : 0 < Real.sqrt (1 + 4 * ‖w‖ ^ 2) := Real.sqrt_pos.2 (one_add_four_mul_sq_pos w)
  rw [fatRadial, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- The square of the norm of `fatRadial w`. -/
theorem norm_fatRadial_sq (w : ℂ) : ‖fatRadial w‖ ^ 2 = 9 * ‖w‖ ^ 2 / (1 + 4 * ‖w‖ ^ 2) := by
  rw [norm_fatRadial, div_pow, Real.sq_sqrt (one_add_four_mul_sq_pos w).le]
  ring

/-- The map `fatRadial` takes its values in the open disc of radius `3/2`. -/
theorem norm_fatRadial_lt (w : ℂ) : ‖fatRadial w‖ < 3 / 2 := by
  have h := one_add_four_mul_sq_pos w
  have h2 : ‖fatRadial w‖ ^ 2 < (3 / 2) ^ 2 := by
    rw [norm_fatRadial_sq, div_lt_iff₀ h]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2

/-- The map `fatRadialInv` undoes `fatRadial`. -/
theorem fatRadialInv_fatRadial (w : ℂ) : fatRadialInv (fatRadial w) = w := by
  have h := one_add_four_mul_sq_pos w
  have hs : 0 < Real.sqrt (1 + 4 * ‖w‖ ^ 2) := Real.sqrt_pos.2 h
  have h9 : 9 - 4 * ‖fatRadial w‖ ^ 2 = (3 / Real.sqrt (1 + 4 * ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_fatRadial_sq, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [fatRadialInv, h9, Real.sqrt_sq (by positivity), fatRadial, smul_smul]
  have : 1 / (3 / Real.sqrt (1 + 4 * ‖w‖ ^ 2)) * (3 / Real.sqrt (1 + 4 * ‖w‖ ^ 2)) = 1 := by
    field_simp
  rw [this, one_smul]

/-- The inverse `w ↦ w (2 - 1 / ‖w‖)` of `fatCollar`. -/
def fatCollarInv (w : ℂ) : ℂ := (2 - 1 / ‖w‖) • w

/-- The map `fatCollarInv` undoes `fatCollar`. -/
theorem fatCollarInv_fatCollar {z : ℂ} (hz : z ≠ 0) : fatCollarInv (fatCollar z) = z := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [fatCollarInv, norm_fatCollar hz, fatCollar, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  have : (2 - 1 / ((‖z‖ + 1) / 2)) * ((1 + ‖z‖⁻¹) / 2) = 1 := by
    field_simp
    ring
  rw [this, Complex.ofReal_one, one_mul]

/-! ### The solid torus with a fat hole -/

/-- The tube map `F (s, w) = ((3/2 + Re ρ w) cos s, (3/2 + Re ρ w) sin s, Im ρ w)`, with
`ρ = fatRadial`: it wraps `ℝ × ℂ` around the open solid torus of revolution of the circle of
radius `3/2` in the plane of the first two coordinates. -/
def fatTube (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 2 + (fatRadial p.2).re) * Real.cos p.1, (3 / 2 + (fatRadial p.2).re) * Real.sin p.1,
    (fatRadial p.2).im]

/-- The first coordinate of the tube map. -/
theorem fatTube_apply_zero (p : ℝ × ℂ) :
    fatTube p 0 = (3 / 2 + (fatRadial p.2).re) * Real.cos p.1 := rfl

/-- The second coordinate of the tube map. -/
theorem fatTube_apply_one (p : ℝ × ℂ) :
    fatTube p 1 = (3 / 2 + (fatRadial p.2).re) * Real.sin p.1 := rfl

/-- The third coordinate of the tube map. -/
theorem fatTube_apply_two (p : ℝ × ℂ) : fatTube p 2 = (fatRadial p.2).im := rfl

/-- The distance `3/2 + Re ρ w` of a point of the tube to the axis is positive. -/
theorem fatTube_radius_pos (w : ℂ) : 0 < 3 / 2 + (fatRadial w).re := by
  have h1 := norm_fatRadial_lt w
  have h2 : |(fatRadial w).re| ≤ ‖fatRadial w‖ := Complex.abs_re_le_norm _
  have h3 := neg_abs_le (fatRadial w).re
  linarith

/-- The tube map has period `2π` in its first variable. -/
theorem fatTube_add_two_pi (s : ℝ) (w : ℂ) : fatTube (s + 2 * Real.pi, w) = fatTube (s, w) := by
  simp only [fatTube, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The tube map is injective up to the period `2π` of its first variable. -/
theorem fatTube_eq_imp {s t : ℝ} {w w' : ℂ} (h : fatTube (s, w) = fatTube (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  change (3 / 2 + (fatRadial w).re) * Real.cos s = (3 / 2 + (fatRadial w').re) * Real.cos t at h0
  change (3 / 2 + (fatRadial w).re) * Real.sin s = (3 / 2 + (fatRadial w').re) * Real.sin t at h1
  change (fatRadial w).im = (fatRadial w').im at h2
  have ha := fatTube_radius_pos w
  have ha' := fatTube_radius_pos w'
  have hsq : (3 / 2 + (fatRadial w).re) ^ 2 = (3 / 2 + (fatRadial w').re) ^ 2 := by
    have e1 := Real.cos_sq_add_sin_sq s
    have e2 := Real.cos_sq_add_sin_sq t
    calc (3 / 2 + (fatRadial w).re) ^ 2
        = ((3 / 2 + (fatRadial w).re) * Real.cos s) ^ 2 +
          ((3 / 2 + (fatRadial w).re) * Real.sin s) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
      _ = ((3 / 2 + (fatRadial w').re) * Real.cos t) ^ 2 +
          ((3 / 2 + (fatRadial w').re) * Real.sin t) ^ 2 := by rw [h0, h1]
      _ = (3 / 2 + (fatRadial w').re) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
  have hrad : 3 / 2 + (fatRadial w).re = 3 / 2 + (fatRadial w').re :=
    (sq_eq_sq₀ ha.le ha'.le).1 hsq
  have hρ : fatRadial w = fatRadial w' := Complex.ext (by linarith) h2
  refine ⟨by rw [← fatRadialInv_fatRadial w, hρ, fatRadialInv_fatRadial], ?_⟩
  rw [hrad] at h0 h1
  have hc : Real.cos s = Real.cos t := mul_left_cancel₀ ha'.ne' h0
  have hs : Real.sin s = Real.sin t := mul_left_cancel₀ ha'.ne' h1
  have hexp : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨n, ?_⟩
  have h3 : ((s - t : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [sub_mul, hn]
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3

/-- The point reflection of `ℝ³` reads the tube backwards: `-F (s, w) = F (s + π, conj w)`. -/
theorem neg_fatTube (s : ℝ) (w : ℂ) :
    -fatTube (s, w) = fatTube (s + Real.pi, (starRingEnd ℂ) w) := by
  have hρ : fatRadial ((starRingEnd ℂ) w) = (starRingEnd ℂ) (fatRadial w) := by
    rw [fatRadial, fatRadial, RCLike.norm_conj, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
  ext i
  fin_cases i
  · change -((3 / 2 + (fatRadial w).re) * Real.cos s) =
      (3 / 2 + (fatRadial ((starRingEnd ℂ) w)).re) * Real.cos (s + Real.pi)
    rw [hρ, Real.cos_add_pi, Complex.conj_re]
    ring
  · change -((3 / 2 + (fatRadial w).re) * Real.sin s) =
      (3 / 2 + (fatRadial ((starRingEnd ℂ) w)).re) * Real.sin (s + Real.pi)
    rw [hρ, Real.sin_add_pi, Complex.conj_re]
    ring
  · change -(fatRadial w).im = (fatRadial ((starRingEnd ℂ) w)).im
    rw [hρ, Complex.conj_im]

/-- The point of the plane that `fatRadial` sends to `h i`, for `|h| < 3/2`. -/
def fatAxis (h : ℝ) : ℂ := (h / Real.sqrt (9 - 4 * h ^ 2)) • Complex.I

/-- The map `fatRadial` sends `fatAxis h` to `h i`, for `|h| ≤ 1`. -/
theorem fatRadial_fatAxis {h : ℝ} (hh : |h| ≤ 1) : fatRadial (fatAxis h) = h • Complex.I := by
  have h9 : 0 < 9 - 4 * h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hs : 0 < Real.sqrt (9 - 4 * h ^ 2) := Real.sqrt_pos.2 h9
  have hn : ‖fatAxis h‖ ^ 2 = h ^ 2 / (9 - 4 * h ^ 2) := by
    rw [fatAxis, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt h9.le]
  have h1 : 1 + 4 * ‖fatAxis h‖ ^ 2 = (3 / Real.sqrt (9 - 4 * h ^ 2)) ^ 2 := by
    rw [hn, div_pow, Real.sq_sqrt h9.le]
    field_simp
    ring
  rw [fatRadial, h1, Real.sqrt_sq (by positivity), fatAxis, smul_smul]
  congr 1
  field_simp

/-- The norm of `fatAxis h` is at most `1 / √5`, for `|h| ≤ 1`. -/
theorem norm_fatAxis_sq_le {h : ℝ} (hh : |h| ≤ 1) : ‖fatAxis h‖ ^ 2 ≤ 1 / 5 := by
  have h2 : h ^ 2 ≤ 1 := by nlinarith [sq_abs h, abs_nonneg h]
  have h9 : 0 < 9 - 4 * h ^ 2 := by linarith
  rw [fatAxis, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt h9.le, div_le_div_iff₀ h9 (by norm_num)]
  linarith

/-- **The flat unknot in the tube.**  The band of the flat unknot is the image under the tube
map of the segment `fatAxis h`, `|h| ≤ 1`, of the imaginary axis, run once around the tube. -/
theorem flatUnknotBand_eq_fatTube (i : Fin 1) (u : ℝ) {h : ℝ} (hh : |h| ≤ 1) :
    Skein.flatUnknotBand i (u, h) = fatTube (2 * Real.pi * u, fatAxis h) := by
  ext k
  fin_cases k
  · change 3 / 2 * Real.cos (2 * Real.pi * u) =
      (3 / 2 + (fatRadial (fatAxis h)).re) * Real.cos (2 * Real.pi * u)
    rw [fatRadial_fatAxis hh]
    simp
  · change 3 / 2 * Real.sin (2 * Real.pi * u) =
      (3 / 2 + (fatRadial (fatAxis h)).re) * Real.sin (2 * Real.pi * u)
    rw [fatRadial_fatAxis hh]
    simp
  · change h = (fatRadial (fatAxis h)).im
    rw [fatRadial_fatAxis hh]
    simp

/-- The tube map sends the points `w` with `‖w‖ > 1/2` outside the band of the flat unknot, and
so does its point reflection. -/
theorem fatTube_notMem_bandSet_flatUnknotBand (s : ℝ) {w : ℂ} (hw : 1 / 2 < ‖w‖) :
    fatTube (s, w) ∉ Skein.bandSet Skein.flatUnknotBand ∧
      -fatTube (s, w) ∉ Skein.bandSet Skein.flatUnknotBand := by
  have key : ¬ (((3 / 2 + (fatRadial w).re) ^ 2 = 9 / 4) ∧ |(fatRadial w).im| ≤ 1) := by
    rintro ⟨h1, h2⟩
    have ha := fatTube_radius_pos w
    have hre : (fatRadial w).re = 0 := by
      have : 3 / 2 + (fatRadial w).re = 3 / 2 :=
        (sq_eq_sq₀ ha.le (by norm_num)).1 (by rw [h1]; norm_num)
      linarith
    have hn : ‖fatRadial w‖ ^ 2 = (fatRadial w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
      ring
    have h3 : ‖fatRadial w‖ ^ 2 ≤ 1 := by
      rw [hn]
      nlinarith [sq_abs (fatRadial w).im, abs_nonneg (fatRadial w).im]
    have h4 := one_add_four_mul_sq_pos w
    rw [norm_fatRadial_sq, div_le_one h4] at h3
    nlinarith [norm_nonneg w]
  rw [Skein.bandSet_flatUnknotBand]
  constructor
  · rintro ⟨h1, h2⟩
    refine key ⟨?_, h2⟩
    have e : (fatTube (s, w)).ofLp 0 ^ 2 + (fatTube (s, w)).ofLp 1 ^ 2 =
        (3 / 2 + (fatRadial w).re) ^ 2 := by
      change ((3 / 2 + (fatRadial w).re) * Real.cos s) ^ 2 +
        ((3 / 2 + (fatRadial w).re) * Real.sin s) ^ 2 = _
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    rw [← e]
    exact h1
  · rintro ⟨h1, h2⟩
    refine key ⟨?_, ?_⟩
    · have e : (-fatTube (s, w)).ofLp 0 ^ 2 + (-fatTube (s, w)).ofLp 1 ^ 2 =
          (3 / 2 + (fatRadial w).re) ^ 2 := by
        change (-((3 / 2 + (fatRadial w).re) * Real.cos s)) ^ 2 +
          (-((3 / 2 + (fatRadial w).re) * Real.sin s)) ^ 2 = _
        rw [neg_sq, neg_sq, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      rw [← e]
      exact h1
    · have e : (-fatTube (s, w)).ofLp 2 = -(fatRadial w).im := rfl
      rw [e, abs_neg] at h2
      exact h2

/-! ### Smoothness, and a chart of the tube -/

/-- The map `fatRadial` is smooth. -/
theorem contDiff_fatRadial : ContDiff ℝ ∞ fatRadial := by
  unfold fatRadial
  have h1 : ContDiff ℝ ∞ fun w : ℂ => 1 + 4 * ‖w‖ ^ 2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have h2 : ContDiff ℝ ∞ fun w : ℂ => Real.sqrt (1 + 4 * ‖w‖ ^ 2) :=
    h1.sqrt fun w => (one_add_four_mul_sq_pos w).ne'
  exact (contDiff_const.div h2 fun w =>
    (Real.sqrt_pos.2 (one_add_four_mul_sq_pos w)).ne').smul contDiff_id

/-- The tube map is smooth. -/
theorem contDiff_fatTube : ContDiff ℝ ∞ fatTube := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => 3 / 2 + (fatRadial p.2).re :=
    contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_fatRadial.comp contDiff_snd))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hre.mul (Real.contDiff_cos.comp contDiff_fst)
  · exact hre.mul (Real.contDiff_sin.comp contDiff_fst)
  · exact Complex.imCLM.contDiff.comp (contDiff_fatRadial.comp contDiff_snd)

/-- A chart of the tube: it recovers `(fatCollarInv w, tan s)` from `fatTube (s, w)`. -/
def fatChart (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (fatCollarInv (fatRadialInv (Complex.equivRealProdCLM.symm
    (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 3 / 2, p 2))), p 1 / p 0)

/-- The chart on the tube. -/
theorem fatChart_fatTube (s : ℝ) (w : ℂ) :
    fatChart (fatTube (s, w)) = (fatCollarInv w, Real.tan s) := by
  have ha := fatTube_radius_pos w
  have h1 : Real.sqrt (fatTube (s, w) 0 ^ 2 + fatTube (s, w) 1 ^ 2) =
      3 / 2 + (fatRadial w).re := by
    rw [fatTube_apply_zero, fatTube_apply_one, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq ha.le]
  have h2 : Complex.equivRealProdCLM.symm
      (Real.sqrt (fatTube (s, w) 0 ^ 2 + fatTube (s, w) 1 ^ 2) - 3 / 2, fatTube (s, w) 2) =
      fatRadial w := by
    rw [h1, fatTube_apply_two]
    apply Complex.ext <;> simp
  rw [fatChart, h2, fatRadialInv_fatRadial, fatTube_apply_zero, fatTube_apply_one,
    Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ ha.ne']

/-- The chart is smooth at the points `fatTube (s, w)` with `cos s > 0` and `w ≠ 0`. -/
theorem contDiffAt_fatChart {s : ℝ} (hs : 0 < Real.cos s) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ fatChart (fatTube (s, w)) := by
  have ha := fatTube_radius_pos w
  set p := fatTube (s, w) with hp
  have hp0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 0) p :=
    (contDiff_euclidean.1 contDiff_id (0 : Fin 3)).contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 1) p :=
    (contDiff_euclidean.1 contDiff_id (1 : Fin 3)).contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) p :=
    (contDiff_euclidean.1 contDiff_id (2 : Fin 3)).contDiffAt
  have hsq : p 0 ^ 2 + p 1 ^ 2 = (3 / 2 + (fatRadial w).re) ^ 2 := by
    rw [hp, fatTube_apply_zero, fatTube_apply_one, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one]
  have hpos : p 0 ≠ 0 := by
    rw [hp, fatTube_apply_zero]
    exact (mul_pos ha hs).ne'
  -- the point of the cross-section
  set v : EuclideanSpace ℝ (Fin 3) → ℂ := fun q => Complex.equivRealProdCLM.symm
    (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 3 / 2, q 2) with hv
  have hvp : v p = fatRadial w := by
    simp only [hv]
    rw [hsq, Real.sqrt_sq ha.le, hp, fatTube_apply_two]
    apply Complex.ext <;> simp
  have hvc : ContDiffAt ℝ ∞ v p := by
    have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
        Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 3 / 2) p :=
      (((hp0.pow 2).add (hp1.pow 2)).sqrt (by rw [hsq]; positivity)).sub contDiffAt_const
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (h1.prodMk hp2)
  -- the inverse of `fatRadial` at `fatRadial w`
  have hRinv : ContDiffAt ℝ ∞ fatRadialInv (v p) := by
    rw [hvp]
    unfold fatRadialInv
    have h9 : 0 < 9 - 4 * ‖fatRadial w‖ ^ 2 := by
      have := norm_fatRadial_lt w
      nlinarith [norm_nonneg (fatRadial w)]
    have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => 9 - 4 * ‖u‖ ^ 2) (fatRadial w) :=
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
    exact (contDiffAt_const.div (h1.sqrt h9.ne') (Real.sqrt_pos.2 h9).ne').smul contDiffAt_id
  -- the inverse of `fatCollar` at `w`
  have hCinv : ContDiffAt ℝ ∞ fatCollarInv (fatRadialInv (v p)) := by
    rw [hvp, fatRadialInv_fatRadial]
    unfold fatCollarInv
    exact (contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_norm ℝ hw)
      (norm_ne_zero_iff.2 hw))).smul contDiffAt_id
  have h1 : ContDiffAt ℝ ∞ (fatCollarInv ∘ fatRadialInv ∘ v) p :=
    ContDiffAt.comp p hCinv (ContDiffAt.comp p hRinv hvc)
  exact h1.prodMk (hp1.div hp0 hpos)

/-- The map `fatCollar` is smooth away from the origin. -/
theorem contDiffAt_fatCollar {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ fatCollar z := by
  unfold fatCollar
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (1 + ‖u‖⁻¹) / 2) z :=
    (contDiffAt_const.add ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz))).div_const 2
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z h1).mul contDiffAt_id

/-! ### The thickened punctured plane in the tube -/

/-- A differentiable map between real vector spaces of the same finite dimension that has a
differentiable left inverse near a point has a bijective derivative at that point. -/
theorem bijective_fderiv_of_eventually_leftInverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : E → F} {g : F → E} {x : E}
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) (hdim : finrank ℝ E = finrank ℝ F)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Bijective (fderiv ℝ f x) := by
  have hcomp : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hg hf]
    have h : g ∘ f =ᶠ[𝓝 x] id := hgf
    rw [h.fderiv_eq, fderiv_id]
  have hinj : Injective (fderiv ℝ f x) := by
    intro v w hvw
    have h2 : ∀ u : E, fderiv ℝ g (f x) (fderiv ℝ f x u) = u := fun u =>
      congrArg (fun L : E →L[ℝ] E => L u) hcomp
    rw [← h2 v, hvw, h2 w]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F)) hdim).1 hinj⟩

/-- The map `(z, t) ↦ F (arctan t, fatCollar z)` of the thickened plane into the tube; on the
thickened punctured plane it is an embedding around the hole `‖w‖ ≤ 1/2` of the tube. -/
def fatEmbedding (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fatTube (Real.arctan q.2, fatCollar q.1)

/-- The map `fatEmbedding` is smooth on the thickened punctured plane. -/
theorem contDiffAt_fatEmbedding {q : ℂ × ℝ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ fatEmbedding q :=
  contDiff_fatTube.contDiffAt.comp q
    ((Real.contDiff_arctan.contDiffAt.comp q contDiffAt_snd).prodMk
      ((contDiffAt_fatCollar hq).comp q contDiffAt_fst))

/-- The chart undoes `fatEmbedding` on the thickened punctured plane. -/
theorem fatChart_fatEmbedding {q : ℂ × ℝ} (hq : q.1 ≠ 0) : fatChart (fatEmbedding q) = q := by
  rw [fatEmbedding, fatChart_fatTube, fatCollarInv_fatCollar hq, Real.tan_arctan]

/-- The derivative of `fatEmbedding` is bijective on the thickened punctured plane. -/
theorem bijective_fderiv_fatEmbedding {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    Bijective (fderiv ℝ fatEmbedding q) := by
  have hopen : IsOpen {p : ℂ × ℝ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hdim : finrank ℝ (ℂ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
      finrank_euclideanSpace_fin]
  have hw : fatCollar q.1 ≠ 0 := by
    rw [← norm_pos_iff]
    linarith [half_lt_norm_fatCollar hq]
  refine bijective_fderiv_of_eventually_leftInverse (g := fatChart) ?_ hdim
    ((contDiffAt_fatEmbedding hq).differentiableAt (by simp))
    ((contDiffAt_fatChart (Real.cos_arctan_pos q.2) hw).differentiableAt (by simp))
  filter_upwards [hopen.mem_nhds hq] with p hp
  exact fatChart_fatEmbedding hp

/-- **The orientation of the tube.**  For every orientation of the plane, the map
`fatEmbedding` preserves orientation at all points of the thickened punctured plane, or its
point reflection does: the thickened punctured plane is connected. -/
theorem preservesAt_fatEmbedding_or_neg (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    (∀ q : ℂ × ℝ, q.1 ≠ 0 → (o.prod Manifold3.realLine).PreservesAt
        (Manifold.Orientation.euclidean 3) fatEmbedding q) ∨
      ∀ q : ℂ × ℝ, q.1 ≠ 0 → (o.prod Manifold3.realLine).PreservesAt
        (Manifold.Orientation.euclidean 3) (fun p => -fatEmbedding p) q := by
  set U : Set (ℂ × ℝ) := {p | p.1 ≠ 0} with hU
  have hopen : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hpc : IsPreconnected U := by
    have h1 : IsPreconnected (({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℝ)) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected.prod
          isPreconnected_univ
    have h2 : U = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℝ) := by
      ext p
      simp [hU]
    rw [h2]
    exact h1
  have hsmooth : ∀ q ∈ U, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fatEmbedding q := by
    intro q hq
    have h := (contDiffAt_fatEmbedding hq).contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hon : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 fatEmbedding U := fun q hq =>
    ((hsmooth q hq).of_le (by simp)).contMDiffWithinAt
  have hmf : ∀ q : ℂ × ℝ, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) fatEmbedding q =
      fderiv ℝ fatEmbedding q := by
    intro q
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hbij : ∀ q ∈ U, Bijective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) fatEmbedding q) := by
    intro q hq
    rw [hmf q]
    exact bijective_fderiv_fatEmbedding hq
  have hx₀ : ((1 : ℂ), (0 : ℝ)) ∈ U := by simp [hU]
  rcases Manifold.Orientation.preservesAt_or_neg (o.prod Manifold3.realLine)
    (Manifold.Orientation.euclidean 3) (hbij _ hx₀) with h | h
  · exact Or.inl fun q hq => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      hopen hpc hon hbij hx₀ h hq
  · refine Or.inr fun q hq => ?_
    have hq' : (o.prod Manifold3.realLine).PreservesAt (-(Manifold.Orientation.euclidean 3))
        fatEmbedding q := Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      hopen hpc hon hbij hx₀ h hq
    have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
      contDiff_neg.contMDiff
    exact Manifold.Orientation.PreservesAt.comp (preserves_neg_euclidean_three (fatEmbedding q))
      hq' (hneg.mdifferentiableAt (by simp)) ((hsmooth q hq).mdifferentiableAt (by simp))

/-! ### The meridian of the tube -/

/-- The derivative of a differentiable map of `ℝ × ℂ` into `ℝ³` at the origin in the direction
`v`, in coordinates, is the derivative of the map along the line `ε ↦ ε v`. -/
theorem coords3_fderiv_eq_of_hasDerivAt {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F (0, 0)) (v : ℝ × ℂ) {d : ℝ × ℝ × ℝ}
    (h : HasDerivAt (fun ε : ℝ => Knot.coords3 (F (ε • v))) d 0) :
    Knot.coords3 (fderiv ℝ F (0, 0) v) = d := by
  have hγ : HasDerivAt (fun ε : ℝ => ε • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hFd : HasFDerivAt F (fderiv ℝ F (0, 0)) ((fun ε : ℝ => ε • v) 0) := by
    simp only [zero_smul]
    exact hF.hasFDerivAt
  exact (Knot.coords3.hasFDerivAt.comp_hasDerivAt 0 (hFd.comp_hasDerivAt 0 hγ)).unique h

/-- The derivative of `ε ↦ 3 ε / √(1 + 4 ε²)` at `0` is `3`. -/
theorem hasDerivAt_three_mul_div_sqrt :
    HasDerivAt (fun ε : ℝ => 3 * ε / Real.sqrt (1 + 4 * ε ^ 2)) 3 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => 1 + 4 * ε ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_add 1
  have h2 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + 4 * ε ^ 2)) 0 0 := by
    simpa using h1.sqrt (by norm_num)
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_mul 3).fun_div h2 (by norm_num)
  simpa using h3

/-- The derivative of the tube map at the origin along the core is `(0, 3/2, 0)`. -/
theorem coords3_fderiv_fatTube_one_zero :
    Knot.coords3 (fderiv ℝ fatTube (0, 0) (1, 0)) = (0, 3 / 2, 0) := by
  refine coords3_fderiv_eq_of_hasDerivAt
    ((contDiff_fatTube.differentiable (by simp)) _) _ ?_
  have e : (fun ε : ℝ => Knot.coords3 (fatTube (ε • ((1 : ℝ), (0 : ℂ))))) =
      fun ε : ℝ => (3 / 2 * Real.cos ε, 3 / 2 * Real.sin ε, (0 : ℝ)) := by
    funext ε
    simp [Knot.coords3_apply, fatTube_apply_zero, fatTube_apply_one, fatTube_apply_two, fatRadial]
  rw [e]
  have hc : HasDerivAt (fun ε : ℝ => 3 / 2 * Real.cos ε) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul (3 / 2 : ℝ)
  have hs : HasDerivAt (fun ε : ℝ => 3 / 2 * Real.sin ε) (3 / 2) 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul (3 / 2 : ℝ)
  exact hc.prodMk (hs.prodMk (hasDerivAt_const 0 0))

/-- The derivative of the tube map at the origin in the real direction of the disc is
`(3, 0, 0)`. -/
theorem coords3_fderiv_fatTube_zero_one :
    Knot.coords3 (fderiv ℝ fatTube (0, 0) (0, 1)) = (3, 0, 0) := by
  refine coords3_fderiv_eq_of_hasDerivAt
    ((contDiff_fatTube.differentiable (by simp)) _) _ ?_
  have e : (fun ε : ℝ => Knot.coords3 (fatTube (ε • ((0 : ℝ), (1 : ℂ))))) =
      fun ε : ℝ => (3 / 2 + 3 * ε / Real.sqrt (1 + 4 * ε ^ 2), (0 : ℝ), (0 : ℝ)) := by
    funext ε
    simp [Knot.coords3_apply, fatTube_apply_zero, fatTube_apply_one, fatTube_apply_two, fatRadial]
    ring
  rw [e]
  have h := hasDerivAt_three_mul_div_sqrt.const_add (3 / 2)
  exact h.prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 0))

/-- The derivative of the tube map at the origin in the imaginary direction of the disc is
`(0, 0, 3)`. -/
theorem coords3_fderiv_fatTube_zero_I :
    Knot.coords3 (fderiv ℝ fatTube (0, 0) (0, Complex.I)) = (0, 0, 3) := by
  refine coords3_fderiv_eq_of_hasDerivAt
    ((contDiff_fatTube.differentiable (by simp)) _) _ ?_
  have e : (fun ε : ℝ => Knot.coords3 (fatTube (ε • ((0 : ℝ), Complex.I)))) =
      fun ε : ℝ => ((3 / 2 : ℝ), (0 : ℝ), 3 * ε / Real.sqrt (1 + 4 * ε ^ 2)) := by
    funext ε
    simp [Knot.coords3_apply, fatTube_apply_zero, fatTube_apply_one, fatTube_apply_two, fatRadial]
    ring
  rw [e]
  exact (hasDerivAt_const 0 _).prodMk
    ((hasDerivAt_const 0 0).prodMk hasDerivAt_three_mul_div_sqrt)

/-- The meridian `θ ↦ F (0, e^{iθ})` of the tube links its core `s ↦ F (s, 0)` once: the Gauss
linking integral is `-4π`. -/
theorem linkingIntegral_fatTube_meridian :
    Knot.linkingIntegral (fun s => fatTube (s, 0))
      (fun θ => fatTube (0, Complex.exp (θ * Complex.I))) = -(4 * Real.pi) := by
  have hD : GaussLinking.det3 (Knot.coords3 (fderiv ℝ fatTube (0, 0) (1, 0)))
      (Knot.coords3 (fderiv ℝ fatTube (0, 0) (0, 1)))
      (Knot.coords3 (fderiv ℝ fatTube (0, 0) (0, Complex.I))) = -(27 / 2) := by
    rw [coords3_fderiv_fatTube_one_zero, coords3_fderiv_fatTube_zero_one,
      coords3_fderiv_fatTube_zero_I]
    norm_num [GaussLinking.det3]
  have h := Knot.linkingIntegral_core_meridian (contDiff_fatTube.of_le ENat.LEInfty.out)
    fatTube_add_two_pi (fun s t w w' h => fatTube_eq_imp h) (by rw [hD]; norm_num)
  rw [h, hD, Real.sign_of_neg (by norm_num)]
  ring

/-- The meridian of the reflected tube links its core once: the Gauss linking integral is
`4π`. -/
theorem linkingIntegral_neg_fatTube_meridian :
    Knot.linkingIntegral (fun s => -fatTube (s, 0))
      (fun θ => -fatTube (0, Complex.exp (θ * Complex.I))) = 4 * Real.pi := by
  have hd : fderiv ℝ (fun p => -fatTube p) (0, 0) = -fderiv ℝ fatTube (0, 0) := fderiv_fun_neg
  have hD : GaussLinking.det3 (Knot.coords3 (fderiv ℝ (fun p => -fatTube p) (0, 0) (1, 0)))
      (Knot.coords3 (fderiv ℝ (fun p => -fatTube p) (0, 0) (0, 1)))
      (Knot.coords3 (fderiv ℝ (fun p => -fatTube p) (0, 0) (0, Complex.I))) = 27 / 2 := by
    rw [hd]
    simp only [neg_apply, map_neg]
    rw [coords3_fderiv_fatTube_one_zero, coords3_fderiv_fatTube_zero_one,
      coords3_fderiv_fatTube_zero_I]
    norm_num [GaussLinking.det3]
  have h := Knot.linkingIntegral_core_meridian (F := fun p => -fatTube p)
    (contDiff_fatTube.neg.of_le ENat.LEInfty.out)
    (fun s w => by rw [fatTube_add_two_pi]) (fun s t w w' h => fatTube_eq_imp (neg_injective h))
    (by rw [hD]; norm_num)
  rw [h, hD, Real.sign_of_pos (by norm_num)]
  ring

/-! ### The embedding of the thickened punctured plane -/

/-- The norm of `fatAxis 1` is less than `1/2`. -/
theorem norm_fatAxis_one_lt : ‖fatAxis 1‖ < 1 / 2 := by
  have h := norm_fatAxis_sq_le (h := 1) (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  linarith

/-- A point of the punctured plane is not the origin. -/
theorem coe_punctured_singleton_ne_zero (z : punctured ({0} : Set ℂ)) : (z : ℂ) ≠ 0 := by
  have h := z.2
  rw [mem_punctured, closure_singleton] at h
  exact h

/-- **The thickened punctured plane around a fat hole, with the flat unknot through the hole.**
For every orientation `o` of the plane there is a tube map `G : ℝ × ℂ → ℝ³`, the map `fatTube`
or its point reflection, such that: `G` is smooth, has period `2π` in its first variable and is
injective up to that period; the meridian `θ ↦ G (0, e^{iθ})` links the core `s ↦ G (s, 0)` once;
the edge at height `1` of the band of the flat unknot is a longitude `x ↦ G (x + c, w₁)` of the
tube with `‖w₁‖ < 1/2`; and the map `(z, t) ↦ G (arctan t, fatCollar z)` of the thickened
punctured plane is smooth, injective and orientation preserving, and misses the band of the flat
unknot. -/
theorem exists_fatTube_embedding (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
      (∀ (s : ℝ) (w : ℂ), G (s + 2 * Real.pi, w) = G (s, w)) ∧
      (∀ (s t : ℝ) (w w' : ℂ), G (s, w) = G (t, w') →
        w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (Knot.linkingIntegral (fun s => G (s, 0))
          (fun θ => G (0, Complex.exp (θ * Complex.I))) = 4 * Real.pi ∨
        Knot.linkingIntegral (fun s => G (s, 0))
          (fun θ => G (0, Complex.exp (θ * Complex.I))) = -(4 * Real.pi)) ∧
      (∃ (c : ℝ) (w₁ : ℂ), ‖w₁‖ < 1 / 2 ∧
        ∀ x : ℝ, Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1) = G (x + c, w₁)) ∧
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun q : punctured ({0} : Set ℂ) × ℝ => G (Real.arctan q.2, fatCollar q.1)) ∧
      Injective (fun q : punctured ({0} : Set ℂ) × ℝ => G (Real.arctan q.2, fatCollar q.1)) ∧
      (Skein.thickenedOrientation (o.restrictOpens (punctured ({0} : Set ℂ)))).Preserves
        (Manifold.Orientation.euclidean 3)
        (fun q : punctured ({0} : Set ℂ) × ℝ => G (Real.arctan q.2, fatCollar q.1)) ∧
      Disjoint (range fun q : punctured ({0} : Set ℂ) × ℝ => G (Real.arctan q.2, fatCollar q.1))
        (Skein.bandSet Skein.flatUnknotBand) := by
  set ι : punctured ({0} : Set ℂ) × ℝ → ℂ × ℝ :=
    Prod.map (Subtype.val : punctured ({0} : Set ℂ) → ℂ) (id : ℝ → ℝ) with hιdef
  have hι : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ ι :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured ({0} : Set ℂ)))).Preserves
      (o.prod Manifold3.realLine) ι :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured ({0} : Set ℂ)))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  have hne : ∀ q : punctured ({0} : Set ℂ) × ℝ, (ι q).1 ≠ 0 := fun q =>
    coe_punctured_singleton_ne_zero q.1
  have hsmooth : ∀ q : ℂ × ℝ, q.1 ≠ 0 →
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fatEmbedding q := by
    intro q hq
    have h := (contDiffAt_fatEmbedding hq).contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
    contDiff_neg.contMDiff
  have hinj : Injective (fatEmbedding ∘ ι) := by
    intro q q' h
    have h' : ι q = ι q' := by
      rw [← fatChart_fatEmbedding (hne q), ← fatChart_fatEmbedding (hne q')]
      exact congrArg fatChart h
    exact (Subtype.val_injective.prodMap injective_id) h'
  have hflat : ∀ x : ℝ, Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1) =
      fatTube (x, fatAxis 1) := by
    intro x
    rw [flatUnknotBand_eq_fatTube 0 _ (by norm_num : |(1 : ℝ)| ≤ 1),
      mul_inv_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)]
  rcases preservesAt_fatEmbedding_or_neg o with hpres | hpres
  · refine ⟨fatTube, contDiff_fatTube, fatTube_add_two_pi, fun s t w w' h => fatTube_eq_imp h,
      Or.inr linkingIntegral_fatTube_meridian,
      ⟨0, fatAxis 1, norm_fatAxis_one_lt, fun x => by rw [add_zero, hflat]⟩, ?_, hinj, ?_, ?_⟩
    · exact fun q => (hsmooth (ι q) (hne q)).comp q (hι q)
    · exact fun q => (hpres (ι q) (hne q)).comp (hιo q)
        ((hsmooth (ι q) (hne q)).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
    · rw [Set.disjoint_left]
      rintro x ⟨q, rfl⟩
      exact (fatTube_notMem_bandSet_flatUnknotBand (Real.arctan q.2)
        (half_lt_norm_fatCollar (hne q))).1
  · refine ⟨fun p => -fatTube p, contDiff_fatTube.neg,
      fun s w => congrArg Neg.neg (fatTube_add_two_pi s w),
      fun s t w w' h => fatTube_eq_imp (neg_injective h),
      Or.inl linkingIntegral_neg_fatTube_meridian,
      ⟨Real.pi, (starRingEnd ℂ) (fatAxis 1), by rw [RCLike.norm_conj]; exact norm_fatAxis_one_lt,
        fun x => ?_⟩, ?_, fun q q' h => hinj (neg_injective h), ?_, ?_⟩
    · rw [hflat]
      change fatTube (x, fatAxis 1) = -fatTube (x + Real.pi, (starRingEnd ℂ) (fatAxis 1))
      rw [neg_fatTube, Complex.conj_conj, add_assoc, ← two_mul, fatTube_add_two_pi]
    · exact fun q => (hneg _).comp q ((hsmooth (ι q) (hne q)).comp q (hι q))
    · exact fun q => (hpres (ι q) (hne q)).comp (hιo q)
        ((hneg _).mdifferentiableAt (by simp) |>.comp _
          ((hsmooth (ι q) (hne q)).mdifferentiableAt (by simp)))
        ((hι q).mdifferentiableAt (by simp))
    · rw [Set.disjoint_left]
      rintro x ⟨q, rfl⟩
      exact (fatTube_notMem_bandSet_flatUnknotBand (Real.arctan q.2)
        (half_lt_norm_fatCollar (hne q))).2

end QuantumRep
