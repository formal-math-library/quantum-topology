/-
The profiles of the change of scale of the two smoothings of a crossing in a picture chart.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Analysis.SmoothWave

/-!
# Profiles of the change of scale of a smoothing

In a picture chart of the box, with the coordinates `(ξ, θ, ζ)`, the standard smoothings of a
crossing have the profile `Skein.smoothAbs` at the scale `1` and lie in the plane `θ = 0`.  They
are changed to the smoothings with a round profile `m` at a scale `u ≤ 1`, which are the
crossing outside the square of half side `2 u`, by two shears along coordinates of the chart: a
scaling of the coordinate across the smoothing, and a shear of the depth `θ`.  This file
contains the functions of one and two variables from which the two shears are made, and the
field of the second one, which is the same for the two smoothings.

## Main definitions

* `Skein.Bigon.scaleCut`, `Skein.Bigon.depthCut`: the cut-offs across and in the depth.
* `Skein.Bigon.scaleRatio u m`: the ratio of the round profile at the scale `u` to the standard
  profile.
* `Skein.Bigon.scaleDepth u`: the depth of the smoothings at the scale `u`.
* `Skein.Bigon.depthField u`: the field of the shear of the depth.

## Main statements

* `Skein.Bigon.fderiv_depthField_gt`, `Skein.Bigon.fderiv_depthField_depth`: the shear of the
  depth is increasing along the depth, and a translation near the plane `θ = 0`.
* `Skein.Bigon.image_depthField_throughCore`, `Skein.Bigon.image_depthField_turnCore`: it gives
  the smoothings in the plane `θ = 0` the depth `scaleDepth u`.
* `Skein.Bigon.crossCore_iff_throughCore`, `Skein.Bigon.crossCore_iff_turnCore`: outside the
  square of half side `2 u` the smoothings at the scale `u` with this depth are the crossing.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

/-! ### The cut-off across -/

/-- The cut-off across: `1` for `|x| ≤ 7/4`, `0` for `|x| ≥ 9/4`, decreasing in `|x|`. -/
def scaleCut (x : ℝ) : ℝ :=
  Real.smoothTransition ((81 / 16 - x * x) / 2)

/-- The cut-off across is smooth. -/
theorem contDiff_scaleCut : ContDiff ℝ ∞ scaleCut :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const 2)

/-- The cut-off across is nonnegative. -/
theorem scaleCut_nonneg (x : ℝ) : 0 ≤ scaleCut x :=
  Real.smoothTransition.nonneg _

/-- The cut-off across is at most `1`. -/
theorem scaleCut_le_one (x : ℝ) : scaleCut x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off across is `1` for `|x| ≤ 7/4`. -/
theorem scaleCut_of_abs_le {x : ℝ} (h : |x| ≤ 7 / 4) : scaleCut x = 1 := by
  have h2 : x * x ≤ 49 / 16 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg x]
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off across is `0` for `|x| ≥ 9/4`. -/
theorem scaleCut_of_le_abs {x : ℝ} (h : 9 / 4 ≤ |x|) : scaleCut x = 0 := by
  have h2 : 81 / 16 ≤ x * x := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg x]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the cut-off across. -/
theorem hasDerivAt_scaleCut (x : ℝ) :
    HasDerivAt scaleCut (deriv Real.smoothTransition ((81 / 16 - x * x) / 2) * -x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (81 / 16 - x * x) / 2) (-x) x := by
    have h : HasDerivAt (fun x : ℝ => x * x) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    exact ((h.const_sub (81 / 16 : ℝ)).div_const 2).congr_deriv (by ring)
  exact (Real.hasDerivAt_smoothTransition _).comp x h1

/-- The cut-off across decreases away from the origin. -/
theorem mul_deriv_scaleCut_nonpos (x : ℝ) : x * deriv scaleCut x ≤ 0 := by
  rw [(hasDerivAt_scaleCut x).deriv]
  have h1 := Real.deriv_smoothTransition_nonneg ((81 / 16 - x * x) / 2)
  nlinarith [mul_nonneg h1 (mul_self_nonneg x)]

/-! ### The cut-off in the depth -/

/-- The cut-off in the depth: `1` for `|θ| ≤ 1`, `0` for `|θ| ≥ 5`, of slope less than `1`. -/
def depthCut (θ : ℝ) : ℝ :=
  Real.smoothTransition ((25 - θ * θ) / 22)

/-- The cut-off in the depth is smooth. -/
theorem contDiff_depthCut : ContDiff ℝ ∞ depthCut :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const 22)

/-- The cut-off in the depth is nonnegative. -/
theorem depthCut_nonneg (θ : ℝ) : 0 ≤ depthCut θ :=
  Real.smoothTransition.nonneg _

/-- The cut-off in the depth is at most `1`. -/
theorem depthCut_le_one (θ : ℝ) : depthCut θ ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off in the depth is `1` for `|θ| ≤ 1`. -/
theorem depthCut_of_abs_le {θ : ℝ} (h : |θ| ≤ 1) : depthCut θ = 1 := by
  have h2 : θ * θ ≤ 1 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg θ]
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off in the depth is `0` for `|θ| ≥ 5`. -/
theorem depthCut_of_le_abs {θ : ℝ} (h : 5 ≤ |θ|) : depthCut θ = 0 := by
  have h2 : 25 ≤ θ * θ := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg θ]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the cut-off in the depth. -/
theorem hasDerivAt_depthCut (θ : ℝ) :
    HasDerivAt depthCut (deriv Real.smoothTransition ((25 - θ * θ) / 22) * (-θ / 11)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (25 - θ * θ) / 22) (-θ / 11) θ := by
    have h : HasDerivAt (fun θ : ℝ => θ * θ) (1 * θ + θ * 1) θ :=
      (hasDerivAt_id' θ).mul (hasDerivAt_id' θ)
    exact ((h.const_sub (25 : ℝ)).div_const 22).congr_deriv (by ring)
  exact (Real.hasDerivAt_smoothTransition _).comp θ h1

/-- The cut-off in the depth is constant near the plane `θ = 0`. -/
theorem deriv_depthCut_of_abs_lt {θ : ℝ} (h : |θ| < 1) : deriv depthCut θ = 0 := by
  have h2 : θ * θ ≤ 1 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg θ]
  rw [(hasDerivAt_depthCut θ).deriv, Real.deriv_smoothTransition_of_one_le (by linarith),
    zero_mul]

/-- The slope of the cut-off in the depth is less than `1`. -/
theorem abs_deriv_depthCut_lt (θ : ℝ) : |deriv depthCut θ| < 1 := by
  rw [(hasDerivAt_depthCut θ).deriv]
  rcases le_or_gt 5 |θ| with h | h
  · have h2 : 25 ≤ θ * θ := by
      rw [← abs_mul_abs_self]
      nlinarith [abs_nonneg θ]
    rw [Real.deriv_smoothTransition_of_nonpos (by linarith), zero_mul, abs_zero]
    exact one_pos
  · have h1 := Real.deriv_smoothTransition_nonneg ((25 - θ * θ) / 22)
    have h2 := Real.deriv_smoothTransition_le_two ((25 - θ * θ) / 22)
    rw [abs_mul, abs_of_nonneg h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 11)]
    have h3 : |θ| / 11 ≤ 5 / 11 := by linarith
    have h4 : 0 ≤ |θ| / 11 := by positivity
    nlinarith

variable {u : ℝ} {m : ℝ → ℝ}

/-! ### The round profile -/

/-- A round profile increases on the half line of the nonnegative numbers. -/
theorem IsRoundAbs.strictMonoOn (hm : IsRoundAbs m) : StrictMonoOn m (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hm.1.continuous.continuousOn fun x hx =>
    hm.2.2.2.1 x (by rwa [interior_Ici] at hx)

/-- A round profile at a point is its value at the absolute value of the point. -/
theorem IsRoundAbs.apply_abs (hm : IsRoundAbs m) (v : ℝ) : m |v| = m v := by
  rcases abs_cases v with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, hm.2.1]

/-- A round profile is positive. -/
theorem IsRoundAbs.pos (hm : IsRoundAbs m) (v : ℝ) : 0 < m v := by
  rw [← hm.apply_abs v]
  exact hm.2.2.2.2.1.trans_le
    (hm.strictMonoOn.monotoneOn (mem_Ici.2 le_rfl) (abs_nonneg v) (abs_nonneg v))

/-- A round profile is at most `1` on `[-1, 1]`. -/
theorem IsRoundAbs.le_one (hm : IsRoundAbs m) {v : ℝ} (hv : |v| ≤ 1) : m v ≤ 1 := by
  rw [← hm.apply_abs v]
  have h1 : m 1 = 1 := by
    rw [hm.2.2.1 1 (by norm_num), abs_one]
  rw [← h1]
  exact hm.strictMonoOn.monotoneOn (abs_nonneg v) (by norm_num : (1 : ℝ) ∈ Ici (0 : ℝ)) hv

/-- A round profile at the scale `u` is the absolute value from `u` on. -/
theorem IsRoundAbs.mul_div (hm : IsRoundAbs m) (hu : 0 < u) {z : ℝ} (hz : u ≤ |z|) :
    u * m (z / u) = |z| := by
  have h1 : 1 ≤ |z / u| := by
    rw [abs_div, abs_of_pos hu, le_div_iff₀ hu]
    linarith
  rw [hm.2.2.1 _ h1, abs_div, abs_of_pos hu]
  field_simp

/-- A round profile at the scale `u` stays in the square of half side `2 u` over `[-2 u, 2 u]`. -/
theorem IsRoundAbs.mul_div_le (hm : IsRoundAbs m) (hu : 0 < u) {z : ℝ} (hz : |z| ≤ 2 * u) :
    u * m (z / u) ≤ 2 * u := by
  rcases le_or_gt u |z| with h | h
  · rw [hm.mul_div hu h]
    exact hz
  · have h1 : |z / u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu, div_le_one hu]
      exact h.le
    nlinarith [hm.le_one h1]

/-! ### The ratio of the profiles -/

/-- The ratio of the round profile `m` at the scale `u` to the standard profile. -/
def scaleRatio (u : ℝ) (m : ℝ → ℝ) (z : ℝ) : ℝ :=
  u * m (z / u) / smoothAbs z

/-- The ratio of the profiles is smooth. -/
theorem contDiff_scaleRatio (hm : IsRoundAbs m) : ContDiff ℝ ∞ (scaleRatio u m) :=
  (contDiff_const.mul (hm.1.comp (contDiff_id.div_const u))).div contDiff_smoothAbs fun z =>
    (smoothAbs_pos z).ne'

/-- The ratio of the profiles is positive. -/
theorem scaleRatio_pos (hm : IsRoundAbs m) (hu : 0 < u) (z : ℝ) : 0 < scaleRatio u m z :=
  div_pos (mul_pos hu (hm.pos _)) (smoothAbs_pos z)

/-- The ratio of the profiles is at most `1` for a scale `u ≤ 1`. -/
theorem scaleRatio_le_one (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) (z : ℝ) :
    scaleRatio u m z ≤ 1 := by
  rw [scaleRatio, div_le_one (smoothAbs_pos z)]
  rcases le_or_gt u |z| with h | h
  · rw [hm.mul_div hu.1 h]
    exact abs_le_smoothAbs z
  · have h1 : |z / u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu.1, div_le_one hu.1]
      exact h.le
    nlinarith [hm.le_one h1, one_le_smoothAbs z, hu.1, hu.2]

/-- The ratio of the profiles is `1` where the standard profile is the absolute value. -/
theorem scaleRatio_of_two_le (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) {z : ℝ}
    (hz : 2 ≤ z * z) : scaleRatio u m z = 1 := by
  have h1 : 1 ≤ |z| := by
    rw [← abs_mul_abs_self] at hz
    nlinarith [abs_nonneg z]
  rw [scaleRatio, smoothAbs_eq_abs hz, hm.mul_div hu.1 (hu.2.trans h1)]
  exact div_self (by linarith [h1] : |z| ≠ 0)

/-- The ratio of the profiles, times the standard profile, is the round profile at the scale
`u`. -/
theorem scaleRatio_mul_smoothAbs (u : ℝ) (m : ℝ → ℝ) (z : ℝ) :
    scaleRatio u m z * smoothAbs z = u * m (z / u) :=
  div_mul_cancel₀ _ (smoothAbs_pos z).ne'

/-- Where the standard profile is not the absolute value it is less than `7/4`: there the
cut-off across is `1`. -/
theorem smoothAbs_lt_of_mul_self_lt {z : ℝ} (hz : z * z < 2) : smoothAbs z < 7 / 4 := by
  by_contra hcon
  have h1 := smoothAbs_mul_self z
  have h2 := Real.smoothTransition.le_one (2 - z * z)
  nlinarith [not_lt.1 hcon]

/-! ### The depth -/

/-- The depth of the two smoothings at the scale `u`, a function of `(ξ, ζ)`: on the diagonals
`|ξ| = |ζ| ≥ u` it is the depth of the crossing. -/
def scaleDepth (u : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(scaleCut p.1 * (2 * Real.smoothTransition ((p.1 * p.2 / (u * u) + 1) / 2) - 1) * hill p.2)

/-- The depth is smooth. -/
theorem contDiff_scaleDepth (u : ℝ) : ContDiff ℝ ∞ (scaleDepth u) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * p.2 / (u * u) + 1) / 2 :=
    (((contDiff_fst.mul contDiff_snd).div_const (u * u)).add contDiff_const).div_const 2
  exact (((contDiff_scaleCut.comp contDiff_fst).mul
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp h1)).sub contDiff_const)).mul
      (contDiff_hill.comp contDiff_snd)).neg

/-- The depth is at most `1` in absolute value. -/
theorem abs_scaleDepth_le (u : ℝ) (p : ℝ × ℝ) : |scaleDepth u p| ≤ 1 := by
  have h1 : |scaleCut p.1| ≤ 1 := abs_le.2 ⟨by linarith [scaleCut_nonneg p.1], scaleCut_le_one _⟩
  have h2 : |2 * Real.smoothTransition ((p.1 * p.2 / (u * u) + 1) / 2) - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((p.1 * p.2 / (u * u) + 1) / 2)],
      by linarith [Real.smoothTransition.le_one ((p.1 * p.2 / (u * u) + 1) / 2)]⟩
  have h3 : |hill p.2| ≤ 1 := abs_le.2 ⟨by linarith [hill_nonneg p.2], hill_le_one _⟩
  rw [scaleDepth, abs_neg, abs_mul, abs_mul]
  calc |scaleCut p.1| * |2 * Real.smoothTransition ((p.1 * p.2 / (u * u) + 1) / 2) - 1| *
        |hill p.2| ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _)
          (by norm_num)
    _ = 1 := by norm_num

/-- The depth vanishes outside the rectangle `|ξ| < 9/4`, `|ζ| < 1`. -/
theorem scaleDepth_ne_zero {p : ℝ × ℝ} (h : scaleDepth u p ≠ 0) : |p.1| < 9 / 4 ∧ |p.2| < 1 := by
  constructor
  · by_contra hcon
    exact h (by rw [scaleDepth, scaleCut_of_le_abs (not_lt.1 hcon), zero_mul, zero_mul, neg_zero])
  · by_contra hcon
    exact h (by rw [scaleDepth, hill_of_one_le (not_lt.1 hcon), mul_zero, neg_zero])

/-- The cut-off across does not change the hill: where the hill does not vanish, the cut-off
is `1`. -/
theorem scaleCut_mul_hill {x z : ℝ} (hxz : |x| = |z|) : scaleCut x * hill z = hill z := by
  rcases le_or_gt 1 |z| with h | h
  · rw [hill_of_one_le h, mul_zero]
  · rw [scaleCut_of_abs_le (by linarith), one_mul]

/-- On the diagonal `ξ = ζ` the depth is the one of the lower ribbon of the crossing. -/
theorem scaleDepth_diag (hu : 0 < u) {z : ℝ} (hz : u ≤ |z|) : scaleDepth u (z, z) = -hill z := by
  have h1 : 1 ≤ z * z / (u * u) := by
    rw [le_div_iff₀ (mul_pos hu hu), ← abs_mul_abs_self z]
    nlinarith [abs_nonneg z]
  rw [scaleDepth]
  dsimp only
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  rw [show scaleCut z * (2 * 1 - 1) * hill z = scaleCut z * hill z by ring,
    scaleCut_mul_hill rfl]

/-- On the diagonal `ξ = -ζ` the depth is the one of the upper ribbon of the crossing. -/
theorem scaleDepth_antidiag (hu : 0 < u) {z : ℝ} (hz : u ≤ |z|) :
    scaleDepth u (-z, z) = hill z := by
  have h1 : 1 ≤ z * z / (u * u) := by
    rw [le_div_iff₀ (mul_pos hu hu), ← abs_mul_abs_self z]
    nlinarith [abs_nonneg z]
  have h2 : -z * z / (u * u) = -(z * z / (u * u)) := by ring
  rw [scaleDepth]
  dsimp only
  rw [h2, Real.smoothTransition.zero_of_nonpos (by linarith)]
  rw [show -(scaleCut (-z) * (2 * 0 - 1) * hill z) = scaleCut (-z) * hill z by ring,
    scaleCut_mul_hill (abs_neg z)]

/-! ### The shear of the depth -/

/-- The field of the second shear of both smoothings, along the depth `θ`. -/
def depthField (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  depthCut q.2.1 * scaleDepth u (q.1, q.2.2)

/-- The field of the shear of the depth is smooth. -/
theorem contDiff_depthField (u : ℝ) : ContDiff ℝ ∞ (depthField u) :=
  (contDiff_depthCut.comp (contDiff_fst.comp contDiff_snd)).mul
    ((contDiff_scaleDepth u).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- The field of the shear of the depth vanishes outside a box of the chart. -/
theorem depthField_support (q : ℝ × ℝ × ℝ) (hq : depthField u q ≠ 0) :
    |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ 5 ∧ |q.2.2| ≤ 5 / 2 := by
  have h1 : scaleDepth u (q.1, q.2.2) ≠ 0 := fun h => hq (by rw [depthField, h, mul_zero])
  have h2 : |q.2.1| ≤ 5 := by
    by_contra hcon
    exact hq (by rw [depthField, depthCut_of_le_abs (not_le.1 hcon).le, zero_mul])
  obtain ⟨h3, h4⟩ := scaleDepth_ne_zero h1
  exact ⟨by linarith, h2, by linarith⟩

/-- The derivative of the field of the shear of the depth along the depth. -/
theorem fderiv_depthField (u : ℝ) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (depthField u) q (0, 1, 0) = deriv depthCut q.2.1 * scaleDepth u (q.1, q.2.2) := by
  have hd : DifferentiableAt ℝ (depthField u) q :=
    (contDiff_depthField u).differentiable (by simp) q
  have h1 : (fun t : ℝ => depthField u (q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) =
      fun t => depthCut (q.2.1 + t) * scaleDepth u (q.1, q.2.2) := by
    funext t
    simp [depthField]
  have h2 : HasDerivAt (fun t : ℝ => depthCut (q.2.1 + t) * scaleDepth u (q.1, q.2.2))
      (deriv depthCut q.2.1 * scaleDepth u (q.1, q.2.2)) 0 := by
    have h3 : HasDerivAt depthCut (deriv depthCut q.2.1) (q.2.1 + 0) := by
      rw [add_zero]
      exact (contDiff_depthCut.differentiable (by simp) _).hasDerivAt
    exact (h3.comp_const_add q.2.1 0).mul_const _
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv, h1, h2.deriv]

/-- The shear of the depth is increasing along the depth. -/
theorem fderiv_depthField_gt (u : ℝ) (q : ℝ × ℝ × ℝ) :
    -1 < fderiv ℝ (depthField u) q (0, 1, 0) := by
  rw [fderiv_depthField]
  have h1 := abs_deriv_depthCut_lt q.2.1
  have h2 := abs_scaleDepth_le u (q.1, q.2.2)
  have h3 : |deriv depthCut q.2.1 * scaleDepth u (q.1, q.2.2)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (deriv depthCut q.2.1), abs_nonneg (scaleDepth u (q.1, q.2.2))]
  exact (abs_lt.1 h3).1

/-- The shear of the depth is a translation along the depth near the plane `θ = 0`. -/
theorem fderiv_depthField_depth (u : ℝ) {q : ℝ × ℝ × ℝ} (hq : q.2.1 = 0) :
    fderiv ℝ (depthField u) q (0, 1, 0) = 0 := by
  rw [fderiv_depthField, hq, deriv_depthCut_of_abs_lt (by norm_num), zero_mul]

/-- The shear of the depth gives the `A`-smoothing in the plane `θ = 0` the depth
`scaleDepth u`. -/
theorem image_depthField_throughCore (u : ℝ) (m : ℝ → ℝ) :
    (fun q : ℝ × ℝ × ℝ => q + depthField u q • ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ''
      throughCore m u (fun _ => 0) = throughCore m u (scaleDepth u) := by
  have h0 : depthCut 0 = 1 := depthCut_of_abs_le (by norm_num)
  ext y
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq2' : q.2.1 = 0 := hq2
    refine ⟨by simpa using hq1, ?_⟩
    simp [depthField, hq2', h0]
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y.1, 0, y.2.2), ⟨hy1, rfl⟩, ?_⟩
    have hy2' : y.2.1 = scaleDepth u (y.1, y.2.2) := hy2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [depthField, h0, hy2']
    · simp

/-- The shear of the depth gives the `B`-smoothing in the plane `θ = 0` the depth
`scaleDepth u`. -/
theorem image_depthField_turnCore (u : ℝ) (m : ℝ → ℝ) :
    (fun q : ℝ × ℝ × ℝ => q + depthField u q • ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ''
      turnCore m u (fun _ => 0) = turnCore m u (scaleDepth u) := by
  have h0 : depthCut 0 = 1 := depthCut_of_abs_le (by norm_num)
  ext y
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq2' : q.2.1 = 0 := hq2
    refine ⟨by simpa using hq1, ?_⟩
    simp [depthField, hq2', h0]
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y.1, 0, y.2.2), ⟨hy1, rfl⟩, ?_⟩
    have hy2' : y.2.1 = scaleDepth u (y.1, y.2.2) := hy2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [depthField, h0, hy2']
    · simp

/-! ### The smoothings at a small scale and the crossing -/

/-- Off the square of half side `2 u` the `A`-smoothing at the scale `u` with the depth
`scaleDepth u` is the crossing. -/
theorem crossCore_iff_throughCore (hm : IsRoundAbs m) (hu : 0 < u) {y : ℝ × ℝ × ℝ}
    (hy : ¬(|y.1| ≤ 2 * u ∧ |y.2.2| ≤ 2 * u)) :
    y ∈ crossCore ↔ y ∈ throughCore m u (scaleDepth u) := by
  obtain ⟨ξ, θ, ζ⟩ := y
  show (ξ = -ζ ∧ θ = hill ζ) ∨ (ξ = ζ ∧ θ = -hill ζ) ↔
    |ξ| = u * m (ζ / u) ∧ θ = scaleDepth u (ξ, ζ)
  rcases le_or_gt |ζ| (2 * u) with hζ | hζ
  · have hξ : 2 * u < |ξ| := by
      by_contra hcon
      exact hy ⟨not_lt.1 hcon, hζ⟩
    constructor
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [abs_neg] at hξ
        linarith
      · linarith
    · rintro ⟨h1, -⟩
      linarith [hm.mul_div_le hu hζ]
  · have hζu : u ≤ |ζ| := by linarith
    rw [hm.mul_div hu hζu]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨abs_neg ζ, (scaleDepth_antidiag hu hζu).symm⟩
      · exact ⟨rfl, (scaleDepth_diag hu hζu).symm⟩
    · rintro ⟨h1, h2⟩
      rcases abs_eq_abs.1 h1 with rfl | rfl
      · exact Or.inr ⟨rfl, h2.trans (scaleDepth_diag hu hζu)⟩
      · exact Or.inl ⟨rfl, h2.trans (scaleDepth_antidiag hu hζu)⟩

/-- Off the square of half side `2 u` the `B`-smoothing at the scale `u` with the depth
`scaleDepth u` is the crossing. -/
theorem crossCore_iff_turnCore (hm : IsRoundAbs m) (hu : 0 < u) {y : ℝ × ℝ × ℝ}
    (hy : ¬(|y.1| ≤ 2 * u ∧ |y.2.2| ≤ 2 * u)) :
    y ∈ crossCore ↔ y ∈ turnCore m u (scaleDepth u) := by
  obtain ⟨ξ, θ, ζ⟩ := y
  show (ξ = -ζ ∧ θ = hill ζ) ∨ (ξ = ζ ∧ θ = -hill ζ) ↔
    |ζ| = u * m (ξ / u) ∧ θ = scaleDepth u (ξ, ζ)
  rcases le_or_gt |ξ| (2 * u) with hξ | hξ
  · have hζ : 2 * u < |ζ| := by
      by_contra hcon
      exact hy ⟨hξ, not_lt.1 hcon⟩
    constructor
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [abs_neg] at hξ
        linarith
      · linarith
    · rintro ⟨h1, -⟩
      linarith [hm.mul_div_le hu hξ]
  · have hξu : u ≤ |ξ| := by linarith
    rw [hm.mul_div hu hξu]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [abs_neg] at hξu
        exact ⟨(abs_neg ζ).symm, (scaleDepth_antidiag hu hξu).symm⟩
      · exact ⟨rfl, (scaleDepth_diag hu hξu).symm⟩
    · rintro ⟨h1, h2⟩
      have hζu : u ≤ |ζ| := h1 ▸ hξu
      rcases abs_eq_abs.1 h1 with rfl | rfl
      · exact Or.inr ⟨rfl, h2.trans (scaleDepth_diag hu hζu)⟩
      · have h3 := scaleDepth_antidiag hu hζu
        rw [neg_neg] at h3
        exact Or.inl ⟨(neg_neg ξ).symm, h2.trans h3⟩

end Skein.Bigon
