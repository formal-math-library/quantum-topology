/-
The cylinder: an automorphism that straightens the cones over the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.CylAut
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Rescale
import Canon.Lemmas.Analysis.SmoothWave

/-!
# Straightening the cones over the framed points

Near the wall of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1`, away from the plane `y = 0` and from
the two faces, the segment from a point `q` of the wall to the centre is carried to the chord
through `q` parallel to the second coordinate axis by the map

`(x, y, z) ↦ (x / λ, y, 1/2 + (z - 1/2) / λ)`, with `λ = √(x² + y²)`,

which moves every point along its ray from the point `(0, y, 1/2)` in its plane `y = const`.
Cutting `λ - 1` off away from the wall, near `y = 0` and near the faces gives automorphisms
`coneToChord y₀ h d τ` of the cylinder, `0 ≤ τ ≤ 1`, from the identity at `τ = 0` to a map which
carries the cones to the depth `d` over the part `|y| ≥ y₀`, `|z - 1/2| ≤ 1/2 - 2 h` of the wall to
the chords.

## Main results

* `isCylAut_coneToChord`: the maps are automorphisms of the cylinder.
* `contDiff_coneToChord`: they depend smoothly on `τ`.
* `coneToChord_of_wall`: they fix the wall.
* `coneToChord_coneArc`: the map at `τ = 1` carries the cones to the chords.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The projection -/

/-- The projection of `ℝ³` along the second coordinate axis onto the plane of the other two. -/
def projXZ : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 -
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The coordinates of the projection. -/
theorem projXZ_apply (v : E3) :
    projXZ v 0 = v 0 ∧ projXZ v 1 = 0 ∧ projXZ v 2 = v 2 := by
  simp [projXZ]

/-- The projection is a projection. -/
theorem projXZ_projXZ (v : E3) : projXZ (projXZ v) = projXZ v := by
  obtain ⟨h0, h1, h2⟩ := projXZ_apply v
  obtain ⟨g0, g1, g2⟩ := projXZ_apply (projXZ v)
  ext i
  fin_cases i
  · exact g0
  · exact g1.trans h1.symm
  · exact g2

/-- The coordinates of the rescaling along the projection about the centre of the cylinder. -/
theorem rescale_apply (lam : E3 → ℝ) (p : E3) :
    Rescale.rescale projXZ ctr lam p 0 = p 0 * (lam p)⁻¹ ∧
    Rescale.rescale projXZ ctr lam p 1 = p 1 ∧
    Rescale.rescale projXZ ctr lam p 2 = 1 / 2 + (p 2 - 1 / 2) * (lam p)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := projXZ_apply (p - ctr)
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  refine ⟨?_, ?_, ?_⟩
  · simp only [Rescale.rescale, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, PiLp.sub_apply,
      c0]
    ring
  · simp only [Rescale.rescale, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1]
    ring
  · simp only [Rescale.rescale, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2, PiLp.sub_apply,
      c2]
    ring

/-- The coordinates of the point at the parameter `κ` of the ray through `p`. -/
theorem ray_apply (p : E3) (κ : ℝ) :
    Rescale.ray projXZ ctr p κ 0 = κ * p 0 ∧ Rescale.ray projXZ ctr p κ 1 = p 1 ∧
    Rescale.ray projXZ ctr p κ 2 = 1 / 2 + κ * (p 2 - 1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := projXZ_apply (p - ctr)
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  refine ⟨?_, ?_, ?_⟩
  · simp only [Rescale.ray, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, c0]
    ring
  · simp only [Rescale.ray, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1]
    ring
  · simp only [Rescale.ray, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h2, c2]
    ring

/-! ## The cut-off functions -/

/-- The radial cut-off: `1` where `|r - 1| ≤ d`, `0` where `|r - 1| ≥ √2 d`. -/
def radialCut (d r : ℝ) : ℝ := Real.smoothTransition (2 - (r - 1) / d * ((r - 1) / d))

/-- The radial profile: `r - 1` where `|r - 1| ≤ d`, cut off to `0` where `|r - 1| ≥ √2 d`. -/
def radialProfile (d r : ℝ) : ℝ := radialCut d r * (r - 1)

/-- The cut-off in the second coordinate: `1` where `|y| ≥ y₀ / 4`, `0` where `|y| ≤ y₀ / 8`. -/
def cutY (y₀ y : ℝ) : ℝ := 1 - Real.smoothTransition (2 - 8 * y / y₀ * (8 * y / y₀))

/-- The cut-off in the third coordinate: `1` where `|z - 1/2| ≤ 1/2 - 2 h`, `0` where
`|z - 1/2| ≥ 1/2 - h`. -/
def cutZ (h z : ℝ) : ℝ :=
  Real.smoothTransition (((1 / 2 - h) ^ 2 - (z - 1 / 2) ^ 2) / (h * (1 - 3 * h)))

/-- The radial cut-off takes its values in `[0, 1]`. -/
theorem radialCut_mem (d r : ℝ) : radialCut d r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The radial cut-off is `1` near the radius `1`. -/
theorem radialCut_eq_one {d r : ℝ} (hd : 0 < d) (h : |r - 1| ≤ d) : radialCut d r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : |(r - 1) / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact h
  have h2 : (r - 1) / d * ((r - 1) / d) ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact mul_le_one₀ h1 (abs_nonneg _) h1
  linarith

/-- Where the radial cut-off does not vanish the radius is within `2 d` of `1`. -/
theorem abs_sub_one_lt_of_radialCut_ne_zero {d r : ℝ} (hd : 0 < d) (h : radialCut d r ≠ 0) :
    |r - 1| < 2 * d := by
  by_contra hcon
  rw [not_lt] at hcon
  apply h
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 2 ≤ |(r - 1) / d| := by
    rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]
    exact hcon
  have h2 : 4 ≤ (r - 1) / d * ((r - 1) / d) := by
    rw [← abs_mul_abs_self]
    nlinarith
  linarith

/-- The radial profile is smooth. -/
theorem contDiff_radialProfile (d : ℝ) : ContDiff ℝ ∞ (radialProfile d) := by
  unfold radialProfile radialCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

/-- **The slope of the radial profile is at most the radial cut-off.** -/
theorem deriv_radialProfile_le {d : ℝ} (hd : 0 < d) (r : ℝ) :
    deriv (radialProfile d) r ≤ radialCut d r := by
  have h1 : HasDerivAt (fun r : ℝ => 2 - (r - 1) / d * ((r - 1) / d))
      (-(2 * ((r - 1) / d) / d)) r := by
    have h2 : HasDerivAt (fun r : ℝ => (r - 1) / d) (1 / d) r :=
      ((hasDerivAt_id r).sub_const 1).div_const d
    have h3 := (h2.mul h2).const_sub 2
    have h3' : -(1 / d * ((r - 1) / d) + (r - 1) / d * (1 / d)) = -(2 * ((r - 1) / d) / d) := by
      ring
    rw [h3'] at h3
    exact h3
  have h4 : HasDerivAt (radialCut d)
      (deriv Real.smoothTransition (2 - (r - 1) / d * ((r - 1) / d)) *
        -(2 * ((r - 1) / d) / d)) r :=
    (Real.hasDerivAt_smoothTransition _).comp r h1
  have h5 : HasDerivAt (radialProfile d)
      (deriv Real.smoothTransition (2 - (r - 1) / d * ((r - 1) / d)) *
        -(2 * ((r - 1) / d) / d) * (r - 1) + radialCut d r * 1) r :=
    h4.mul ((hasDerivAt_id r).sub_const 1)
  rw [h5.deriv]
  have h6 := Real.deriv_smoothTransition_nonneg (2 - (r - 1) / d * ((r - 1) / d))
  have h7 : 0 ≤ 2 * ((r - 1) / d) / d * (r - 1) := by
    have : 2 * ((r - 1) / d) / d * (r - 1) = 2 * ((r - 1) / d) ^ 2 := by
      field_simp
    rw [this]
    positivity
  nlinarith

/-- The cut-off in the second coordinate takes its values in `[0, 1]`. -/
theorem cutY_mem (y₀ y : ℝ) : cutY y₀ y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The cut-off in the second coordinate is `1` away from `0`. -/
theorem cutY_eq_one {y₀ y : ℝ} (hy₀ : 0 < y₀) (h : y₀ / 4 ≤ |y|) : cutY y₀ y = 1 := by
  have h1 : 2 ≤ |8 * y / y₀| := by
    rw [abs_div, abs_of_pos hy₀, le_div_iff₀ hy₀, abs_mul]
    norm_num
    linarith
  have h2 : 4 ≤ 8 * y / y₀ * (8 * y / y₀) := by
    rw [← abs_mul_abs_self]
    nlinarith
  unfold cutY
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- Where the cut-off in the second coordinate does not vanish, the coordinate is away from
`0`. -/
theorem lt_abs_of_cutY_ne_zero {y₀ y : ℝ} (hy₀ : 0 < y₀) (h : cutY y₀ y ≠ 0) : y₀ / 8 < |y| := by
  by_contra hcon
  rw [not_lt] at hcon
  apply h
  have h1 : |8 * y / y₀| ≤ 1 := by
    rw [abs_div, abs_of_pos hy₀, div_le_one hy₀, abs_mul]
    norm_num
    linarith
  have h2 : 8 * y / y₀ * (8 * y / y₀) ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact mul_le_one₀ h1 (abs_nonneg _) h1
  unfold cutY
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The cut-off in the third coordinate takes its values in `[0, 1]`. -/
theorem cutZ_mem (h z : ℝ) : cutZ h z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off in the third coordinate is `1` away from the faces. -/
theorem cutZ_eq_one {h z : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) (hz : |z - 1 / 2| ≤ 1 / 2 - 2 * h) :
    cutZ h z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hc : 0 < h * (1 - 3 * h) := mul_pos h0 (by linarith)
  rw [le_div_iff₀ hc]
  have h2 : (z - 1 / 2) ^ 2 ≤ (1 / 2 - 2 * h) ^ 2 := by
    rw [← sq_abs (z - 1 / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  nlinarith

/-- Where the cut-off in the third coordinate does not vanish, the coordinate is away from the
faces. -/
theorem abs_lt_of_cutZ_ne_zero {h z : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) (hz : cutZ h z ≠ 0) :
    |z - 1 / 2| < 1 / 2 - h := by
  by_contra hcon
  rw [not_lt] at hcon
  apply hz
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hc : 0 < h * (1 - 3 * h) := mul_pos h0 (by linarith)
  have h2 : (1 / 2 - h) ^ 2 ≤ (z - 1 / 2) ^ 2 := by
    rw [← sq_abs (z - 1 / 2)]
    exact pow_le_pow_left₀ (by linarith) hcon 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le

/-- The cut-off in the third coordinate is smooth. -/
theorem contDiff_cutZ (h : ℝ) : ContDiff ℝ ∞ (cutZ h) := by
  unfold cutZ
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off in the second coordinate is smooth. -/
theorem contDiff_cutY (y₀ : ℝ) : ContDiff ℝ ∞ (cutY y₀) := by
  unfold cutY
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- **The slope of the cut-off in the third coordinate**, times the distance from the middle
height, lies between `-15 / (2 h (1 - 3 h))` and `0`. -/
theorem mul_deriv_cutZ_mem {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) (z : ℝ) :
    (z - 1 / 2) * deriv (cutZ h) z ∈ Icc (-(15 / (2 * (h * (1 - 3 * h))))) 0 := by
  have hc : 0 < h * (1 - 3 * h) := mul_pos h0 (by linarith)
  set A : ℝ := ((1 / 2 - h) ^ 2 - (z - 1 / 2) ^ 2) / (h * (1 - 3 * h)) with hA
  have h2 : HasDerivAt (fun z : ℝ => ((1 / 2 - h) ^ 2 - (z - 1 / 2) ^ 2) / (h * (1 - 3 * h)))
      (-(2 * (z - 1 / 2)) / (h * (1 - 3 * h))) z := by
    have h3 : HasDerivAt (fun z : ℝ => (z - 1 / 2) ^ 2) (2 * (z - 1 / 2)) z := by
      have h3' := ((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).pow 2
      have h3'' : (2 : ℕ) * (id z - 1 / 2) ^ (2 - 1) * 1 = 2 * (z - 1 / 2) := by
        simp
      rw [h3''] at h3'
      exact h3'
    exact (h3.const_sub _).div_const _
  have h4 : HasDerivAt (cutZ h)
      (deriv Real.smoothTransition A * (-(2 * (z - 1 / 2)) / (h * (1 - 3 * h)))) z :=
    (Real.hasDerivAt_smoothTransition _).comp z h2
  rw [h4.deriv]
  have h5 := Real.deriv_smoothTransition_nonneg A
  have h6 := Real.deriv_smoothTransition_le A
  have h7 : (z - 1 / 2) * (deriv Real.smoothTransition A *
      (-(2 * (z - 1 / 2)) / (h * (1 - 3 * h)))) =
      -(deriv Real.smoothTransition A * (2 * (z - 1 / 2) ^ 2 / (h * (1 - 3 * h)))) := by
    field_simp
  rw [h7]
  by_cases hz : (1 / 2 - h) ^ 2 ≤ (z - 1 / 2) ^ 2
  · have hA0 : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    rw [Real.deriv_smoothTransition_of_nonpos hA0, zero_mul, neg_zero]
    exact ⟨by rw [neg_nonpos]; positivity, le_rfl⟩
  · rw [not_le] at hz
    have h8 : 0 ≤ 2 * (z - 1 / 2) ^ 2 / (h * (1 - 3 * h)) := by positivity
    have h9 : 2 * (z - 1 / 2) ^ 2 / (h * (1 - 3 * h)) ≤ 1 / (2 * (h * (1 - 3 * h))) := by
      rw [div_le_div_iff₀ hc (by positivity)]
      nlinarith
    refine ⟨?_, by rw [neg_nonpos]; positivity⟩
    rw [neg_le_neg_iff]
    calc deriv Real.smoothTransition A * (2 * (z - 1 / 2) ^ 2 / (h * (1 - 3 * h)))
        ≤ 15 * (1 / (2 * (h * (1 - 3 * h)))) := mul_le_mul h6 h9 h8 (by norm_num)
      _ = 15 / (2 * (h * (1 - 3 * h))) := by ring

/-- The radial profile is at most `2 d` in absolute value. -/
theorem abs_radialProfile_le {d : ℝ} (hd : 0 < d) (r : ℝ) : |radialProfile d r| ≤ 2 * d := by
  unfold radialProfile
  by_cases hK : radialCut d r = 0
  · rw [hK, zero_mul, abs_zero]
    positivity
  · have h1 := abs_sub_one_lt_of_radialCut_ne_zero hd hK
    have h2 := radialCut_mem d r
    rw [abs_mul, abs_of_nonneg h2.1]
    calc radialCut d r * |r - 1| ≤ 1 * |r - 1| :=
          mul_le_mul_of_nonneg_right h2.2 (abs_nonneg _)
      _ ≤ 2 * d := by linarith

/-! ## The factor -/

/-- The radius: the distance from the third coordinate axis. -/
def rad (p : E3) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

/-- The radius is nonnegative. -/
theorem rad_nonneg (p : E3) : 0 ≤ rad p := Real.sqrt_nonneg _

/-- The square of the radius. -/
theorem rad_sq (p : E3) : rad p ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The profile of the straightening: the radial profile, cut off near the plane `y = 0` and near
the two faces of the cylinder. -/
def coneToChordProfile (y₀ h d : ℝ) (p : E3) : ℝ :=
  radialProfile d (rad p) * cutY y₀ (p 1) * cutZ h (p 2)

/-- The factor of the straightening at the time `τ`. -/
def coneToChordFactor (y₀ h d τ : ℝ) (p : E3) : ℝ := 1 + τ * coneToChordProfile y₀ h d p

/-- The straightening at the time `τ`: the rescaling by the factor, in the planes `y = const`,
about the points `(0, y, 1/2)`. -/
def coneToChord (y₀ h d τ : ℝ) : E3 → E3 :=
  Rescale.rescale projXZ ctr (coneToChordFactor y₀ h d τ)

/-- Near the third coordinate axis the profile vanishes. -/
theorem coneToChordProfile_of_lt {y₀ h d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4) {p : E3}
    (hp : p 0 ^ 2 + p 1 ^ 2 < 1 / 4) : coneToChordProfile y₀ h d p = 0 := by
  have h1 : rad p < 1 / 2 := by
    unfold rad
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h2 : radialCut d (rad p) = 0 := by
    by_contra hne
    have h3 := abs_sub_one_lt_of_radialCut_ne_zero hd0 hne
    rw [abs_lt] at h3
    linarith [h3.1]
  simp [coneToChordProfile, radialProfile, h2]

/-- The profile is smooth. -/
theorem contDiff_coneToChordProfile (y₀ h : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4) :
    ContDiff ℝ ∞ (coneToChordProfile y₀ h d) := by
  have hc0 : ContDiff ℝ ∞ fun p : E3 => p 0 := by fun_prop
  have hc1 : ContDiff ℝ ∞ fun p : E3 => p 1 := by fun_prop
  have hc2 : ContDiff ℝ ∞ fun p : E3 => p 2 := by fun_prop
  have hq : ContDiff ℝ ∞ fun p : E3 => p 0 ^ 2 + p 1 ^ 2 := (hc0.pow 2).add (hc1.pow 2)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 < 1 / 4
  · -- near the axis the profile vanishes
    have hU : {q : E3 | q 0 ^ 2 + q 1 ^ 2 < 1 / 4} ∈ 𝓝 p :=
      (isOpen_lt hq.continuous continuous_const).mem_nhds hp
    have hev : coneToChordProfile y₀ h d =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU] with q hq
      exact coneToChordProfile_of_lt hd0 hd hq
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
      intro h0
      rw [h0] at hp
      norm_num at hp
    have hrad : ContDiffAt ℝ ∞ rad p := (Real.contDiffAt_sqrt hne).comp p hq.contDiffAt
    exact (((contDiff_radialProfile d).contDiffAt.comp p hrad).mul
      ((contDiff_cutY y₀).contDiffAt.comp p hc1.contDiffAt)).mul
      ((contDiff_cutZ h).contDiffAt.comp p hc2.contDiffAt)

/-- The profile is at most `2 d` in absolute value. -/
theorem abs_coneToChordProfile_le (y₀ h : ℝ) {d : ℝ} (hd : 0 < d) (p : E3) :
    |coneToChordProfile y₀ h d p| ≤ 2 * d := by
  unfold coneToChordProfile
  have h1 := abs_radialProfile_le hd (rad p)
  have h2 := cutY_mem y₀ (p 1)
  have h3 := cutZ_mem h (p 2)
  rw [abs_mul, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg h3.1]
  calc |radialProfile d (rad p)| * cutY y₀ (p 1) * cutZ h (p 2)
      ≤ 2 * d * 1 * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2.2 h2.1 (by positivity)) h3.2 h3.1 (by positivity)
    _ = 2 * d := by ring

/-- The factor is positive for times in `[0, 1]`. -/
theorem coneToChordFactor_pos (y₀ h : ℝ) {d τ : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (p : E3) : 0 < coneToChordFactor y₀ h d τ p := by
  have h1 := abs_le.1 (abs_coneToChordProfile_le y₀ h hd0 p)
  unfold coneToChordFactor
  nlinarith [hτ.1, hτ.2, h1.1, h1.2]

/-- Where the profile does not vanish, the point is close to the wall and away from the plane
`y = 0` and from the faces. -/
theorem of_coneToChordProfile_ne_zero {y₀ h d : ℝ} (hy₀ : 0 < y₀) (h0 : 0 < h) (h1 : h < 1 / 4)
    (hd0 : 0 < d) {p : E3} (hp : coneToChordProfile y₀ h d p ≠ 0) :
    |rad p - 1| < 2 * d ∧ y₀ / 8 < |p 1| ∧ |p 2 - 1 / 2| < 1 / 2 - h := by
  unfold coneToChordProfile radialProfile at hp
  refine ⟨abs_sub_one_lt_of_radialCut_ne_zero hd0 fun h2 => hp (by simp [h2]),
    lt_abs_of_cutY_ne_zero hy₀ fun h2 => hp (by simp [h2]),
    abs_lt_of_cutZ_ne_zero h0 h1 fun h2 => hp (by simp [h2])⟩

/-- Far away the factor is `1`. -/
theorem coneToChordFactor_of_le_norm {y₀ h d : ℝ} (hy₀ : 0 < y₀) (h0 : 0 < h) (h1 : h < 1 / 4)
    (hd0 : 0 < d) (hd : d ≤ 1 / 4) (τ : ℝ) {p : E3} (hp : 3 ≤ ‖p‖) :
    coneToChordFactor y₀ h d τ p = 1 := by
  have h2 : coneToChordProfile y₀ h d p = 0 := by
    by_contra hne
    obtain ⟨g1, -, g3⟩ := of_coneToChordProfile_ne_zero hy₀ h0 h1 hd0 hne
    rw [abs_lt] at g1 g3
    have hr := rad_sq p
    have hr0 := rad_nonneg p
    have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have h3 : ‖p‖ ^ 2 < 9 := by
      rw [hn, ← hr]
      nlinarith [g1.1, g1.2, g3.1, g3.2]
    nlinarith [norm_nonneg p]
  simp [coneToChordFactor, h2]

/-- The factor is smooth, jointly with the time. -/
theorem contDiff_coneToChordFactor (y₀ h : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4) :
    ContDiff ℝ ∞ fun x : ℝ × E3 => coneToChordFactor y₀ h d x.1 x.2 := by
  unfold coneToChordFactor
  exact contDiff_const.add
    (contDiff_fst.mul ((contDiff_coneToChordProfile y₀ h hd0 hd).comp contDiff_snd))

/-! ## The derivative of the factor along the rays -/

/-- **The inequality of the straightening.**  The derivative of the factor along a ray is less
than the factor: in the notation of the proof, `K`, `Ω`, `Z` are the three cut-offs, `ψ'` is the
slope of the radial profile and `W` the slope of the cut-off in the third coordinate. -/
theorem coneToChord_ineq {y₀ h d τ x y z r K ψ' Ω Z W : ℝ} (hy₀ : 0 < y₀) (hy₁ : y₀ ≤ 1)
    (h0 : 0 < h) (h1 : h < 1 / 4) (hd0 : 0 < d) (hsmall : 1440 * d < h * (1 - 3 * h) * y₀ ^ 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hr : r ^ 2 = x ^ 2 + y ^ 2) (hr0 : 0 < r) (hK : K ∈ Icc (0 : ℝ) 1)
    (hKr : K ≠ 0 → |r - 1| < 2 * d) (hψ : ψ' ≤ K) (hΩ : Ω ∈ Icc (0 : ℝ) 1)
    (hΩy : Ω ≠ 0 → y₀ / 8 < |y|) (hZ : Z ∈ Icc (0 : ℝ) 1)
    (hW : (z - 1 / 2) * W ∈ Icc (-(15 / (2 * (h * (1 - 3 * h))))) 0) :
    τ * (ψ' * (x ^ 2 / r) * Ω * Z + K * (r - 1) * Ω * (W * (z - 1 / 2))) <
      1 + τ * (K * (r - 1) * Ω * Z) := by
  have hc : 0 < h * (1 - 3 * h) := mul_pos h0 (by linarith)
  have hd : d ≤ 1 / 4 := by
    have : h * (1 - 3 * h) * y₀ ^ 2 ≤ 1 := by
      have h2 : h * (1 - 3 * h) ≤ 1 := by nlinarith
      have h3 : y₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg y₀]
    linarith
  have hT : 0 ≤ x ^ 2 / r * Z := mul_nonneg (div_nonneg (sq_nonneg x) hr0.le) hZ.1
  -- the slope of the radial profile is replaced by the cut-off
  have e1 : τ * (ψ' * (x ^ 2 / r) * Ω * Z + K * (r - 1) * Ω * (W * (z - 1 / 2))) -
      τ * (K * (r - 1) * Ω * Z) ≤
      τ * Ω * K * (Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W)) := by
    have h2 : τ * Ω * (ψ' * (x ^ 2 / r * Z)) ≤ τ * Ω * (K * (x ^ 2 / r * Z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ hT) (mul_nonneg hτ.1 hΩ.1)
    have h3 : τ * (ψ' * (x ^ 2 / r) * Ω * Z + K * (r - 1) * Ω * (W * (z - 1 / 2))) -
        τ * (K * (r - 1) * Ω * Z) - τ * Ω * K * (Z * (x ^ 2 / r - r + 1) +
          (r - 1) * ((z - 1 / 2) * W)) =
        τ * Ω * (ψ' * (x ^ 2 / r * Z)) - τ * Ω * (K * (x ^ 2 / r * Z)) := by
      ring
    linarith
  -- the main estimate
  have e2 : τ * Ω * K * (Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W)) < 1 := by
    have hc1 : 0 ≤ τ * Ω * K := mul_nonneg (mul_nonneg hτ.1 hΩ.1) hK.1
    have hc2 : τ * Ω * K ≤ 1 := by
      have : τ * Ω ≤ 1 := mul_le_one₀ hτ.2 hΩ.1 hΩ.2
      exact mul_le_one₀ this hK.1 hK.2
    by_cases hKΩ : K = 0 ∨ Ω = 0
    · have : τ * Ω * K = 0 := by
        rcases hKΩ with hk | hk <;> simp [hk]
      rw [this, zero_mul]
      exact one_pos
    · rw [not_or] at hKΩ
      have hr1 := abs_lt.1 (hKr hKΩ.1)
      have hy := hΩy hKΩ.2
      have hy2 : y₀ ^ 2 / 64 < y ^ 2 := by
        have : (y₀ / 8) ^ 2 < |y| ^ 2 := pow_lt_pow_left₀ hy (by positivity) (by norm_num)
        rw [sq_abs] at this
        linarith
      have hyr : y₀ ^ 2 / 96 < y ^ 2 / r := by
        rw [lt_div_iff₀ hr0]
        nlinarith [sq_nonneg y₀]
      have hx : x ^ 2 / r - r + 1 = 1 - y ^ 2 / r := by
        have : x ^ 2 = r ^ 2 - y ^ 2 := by linarith
        rw [this]
        field_simp
        ring
      have hB1 : Z * (x ^ 2 / r - r + 1) ≤ 1 - y₀ ^ 2 / 96 := by
        rw [hx]
        by_cases hs : 0 ≤ 1 - y ^ 2 / r
        · calc Z * (1 - y ^ 2 / r) ≤ 1 * (1 - y ^ 2 / r) := mul_le_mul_of_nonneg_right hZ.2 hs
            _ ≤ 1 - y₀ ^ 2 / 96 := by linarith
        · rw [not_le] at hs
          have : Z * (1 - y ^ 2 / r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZ.1 hs.le
          nlinarith [sq_nonneg y₀]
      have hB2 : (r - 1) * ((z - 1 / 2) * W) ≤ 15 * d / (h * (1 - 3 * h)) := by
        have h4 : |(r - 1) * ((z - 1 / 2) * W)| ≤ 2 * d * (15 / (2 * (h * (1 - 3 * h)))) := by
          rw [abs_mul]
          refine mul_le_mul (abs_lt.2 hr1).le (abs_le.2 ⟨hW.1, hW.2.trans (by positivity)⟩)
            (abs_nonneg _) (by positivity)
        have h5 : 2 * d * (15 / (2 * (h * (1 - 3 * h)))) = 15 * d / (h * (1 - 3 * h)) := by
          field_simp
        rw [h5] at h4
        exact (le_abs_self _).trans h4
      have hB3 : 15 * d / (h * (1 - 3 * h)) < y₀ ^ 2 / 96 := by
        rw [div_lt_iff₀ hc]
        nlinarith
      have hB : Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W) < 1 := by linarith
      by_cases hs : Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W) ≤ 0
      · have := mul_nonpos_of_nonneg_of_nonpos hc1 hs
        linarith
      · rw [not_le] at hs
        calc τ * Ω * K * (Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W))
            ≤ 1 * (Z * (x ^ 2 / r - r + 1) + (r - 1) * ((z - 1 / 2) * W)) :=
              mul_le_mul_of_nonneg_right hc2 hs.le
          _ < 1 := by linarith
  linarith

/-- The factor at a fixed time is smooth. -/
theorem contDiff_coneToChordFactor_apply (y₀ h : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4)
    (τ : ℝ) : ContDiff ℝ ∞ (coneToChordFactor y₀ h d τ) :=
  (contDiff_coneToChordFactor y₀ h hd0 hd).comp (contDiff_const.prodMk contDiff_id)

/-- The smallness of the depth gives `d ≤ 1 / 4`. -/
theorem le_half_of_small {y₀ h d : ℝ} (hy₀ : 0 < y₀) (hy₁ : y₀ ≤ 1) (h0 : 0 < h)
    (h1 : h < 1 / 4) (hsmall : 1440 * d < h * (1 - 3 * h) * y₀ ^ 2) : d ≤ h / 2 := by
  have h2 : h * (1 - 3 * h) * y₀ ^ 2 ≤ h := by
    have h3 : y₀ ^ 2 ≤ 1 := by nlinarith
    have h4 : h * (1 - 3 * h) ≤ h := by nlinarith
    have h5 : 0 ≤ h * (1 - 3 * h) := mul_nonneg h0.le (by linarith)
    nlinarith [sq_nonneg y₀]
  linarith

/-- **The derivative of the factor along the rays is less than the factor.** -/
theorem fderiv_coneToChordFactor_lt {y₀ h d τ : ℝ} (hy₀ : 0 < y₀) (hy₁ : y₀ ≤ 1) (h0 : 0 < h)
    (h1 : h < 1 / 4) (hd0 : 0 < d) (hsmall : 1440 * d < h * (1 - 3 * h) * y₀ ^ 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (p : E3) :
    fderiv ℝ (coneToChordFactor y₀ h d τ) p (projXZ (p - ctr)) < coneToChordFactor y₀ h d τ p := by
  have hd : d ≤ 1 / 4 := by
    have := le_half_of_small hy₀ hy₁ h0 h1 hsmall
    linarith
  have hsm := contDiff_coneToChordFactor_apply y₀ h hd0 hd τ
  have hdiff : Differentiable ℝ (coneToChordFactor y₀ h d τ) := hsm.differentiable (by simp)
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 < 1 / 4
  · -- near the axis the factor is `1`
    have hq : Continuous fun q : E3 => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
    have hU : {q : E3 | q 0 ^ 2 + q 1 ^ 2 < 1 / 4} ∈ 𝓝 p :=
      (isOpen_lt hq continuous_const).mem_nhds hp
    have hev : coneToChordFactor y₀ h d τ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hU] with q hq
      simp [coneToChordFactor, coneToChordProfile_of_lt hd0 hd hq]
    rw [hev.fderiv_eq, hev.self_of_nhds]
    simp
  · rw [not_lt] at hp
    have hr0 : 0 < rad p := by
      unfold rad
      exact Real.sqrt_pos.2 (by linarith)
    have hrsq := rad_sq p
    -- the derivative along the ray, in two ways
    have hray := Rescale.hasDerivAt_lam_ray (P := projXZ) (c := ctr) hdiff p 1
    rw [Rescale.ray_one] at hray
    have hfun : (fun κ : ℝ => coneToChordFactor y₀ h d τ (Rescale.ray projXZ ctr p κ)) =
        fun κ : ℝ => 1 + τ * (radialProfile d (Real.sqrt ((κ * p 0) ^ 2 + p 1 ^ 2)) *
          cutY y₀ (p 1) * cutZ h (1 / 2 + κ * (p 2 - 1 / 2))) := by
      funext κ
      obtain ⟨e0, e1, e2⟩ := ray_apply p κ
      simp only [coneToChordFactor, coneToChordProfile, rad, e0, e1, e2]
    have hin : HasDerivAt (fun κ : ℝ => (κ * p 0) ^ 2 + p 1 ^ 2) (2 * p 0 ^ 2) 1 := by
      have h2 := (((hasDerivAt_id (1 : ℝ)).mul_const (p 0)).pow 2).add_const (p 1 ^ 2)
      have h3 : (2 : ℕ) * (id (1 : ℝ) * p 0) ^ (2 - 1) * (1 * p 0) = 2 * p 0 ^ 2 := by
        simp
        ring
      rw [h3] at h2
      exact h2
    have hne : (fun κ : ℝ => (κ * p 0) ^ 2 + p 1 ^ 2) 1 ≠ 0 := by
      simp only [one_mul]
      linarith
    have hsq : HasDerivAt (fun κ : ℝ => Real.sqrt ((κ * p 0) ^ 2 + p 1 ^ 2))
        (p 0 ^ 2 / rad p) 1 := by
      have h2 := hin.sqrt hne
      have h3 : 2 * p 0 ^ 2 / (2 * Real.sqrt ((fun κ : ℝ => (κ * p 0) ^ 2 + p 1 ^ 2) 1)) =
          p 0 ^ 2 / rad p := by
        simp only [one_mul, rad]
        field_simp
      rw [h3] at h2
      exact h2
    have hprof : HasDerivAt (fun κ : ℝ => radialProfile d (Real.sqrt ((κ * p 0) ^ 2 + p 1 ^ 2)))
        (deriv (radialProfile d) (rad p) * (p 0 ^ 2 / rad p)) 1 := by
      have h2 : HasDerivAt (radialProfile d) (deriv (radialProfile d) (rad p))
          (Real.sqrt ((1 * p 0) ^ 2 + p 1 ^ 2)) := by
        rw [one_mul]
        exact ((contDiff_radialProfile d).differentiable (by simp) _).hasDerivAt
      exact HasDerivAt.comp (h₂ := radialProfile d)
        (h := fun κ : ℝ => Real.sqrt ((κ * p 0) ^ 2 + p 1 ^ 2)) 1 h2 hsq
    have hz : HasDerivAt (fun κ : ℝ => cutZ h (1 / 2 + κ * (p 2 - 1 / 2)))
        (deriv (cutZ h) (p 2) * (p 2 - 1 / 2)) 1 := by
      have h2 : HasDerivAt (fun κ : ℝ => 1 / 2 + κ * (p 2 - 1 / 2)) (p 2 - 1 / 2) 1 := by
        have h3 := ((hasDerivAt_id (1 : ℝ)).mul_const (p 2 - 1 / 2)).const_add (1 / 2)
        rw [one_mul] at h3
        exact h3
      have h4 : HasDerivAt (cutZ h) (deriv (cutZ h) (p 2)) (1 / 2 + 1 * (p 2 - 1 / 2)) := by
        have h5 : (1 : ℝ) / 2 + 1 * (p 2 - 1 / 2) = p 2 := by ring
        rw [h5]
        exact ((contDiff_cutZ h).differentiable (by simp) _).hasDerivAt
      exact HasDerivAt.comp (h₂ := cutZ h) (h := fun κ : ℝ => 1 / 2 + κ * (p 2 - 1 / 2)) 1 h4 h2
    have hcomp : HasDerivAt
        (fun κ : ℝ => coneToChordFactor y₀ h d τ (Rescale.ray projXZ ctr p κ))
        (τ * (deriv (radialProfile d) (rad p) * (p 0 ^ 2 / rad p) * cutY y₀ (p 1) * cutZ h (p 2) +
          radialCut d (rad p) * (rad p - 1) * cutY y₀ (p 1) *
            (deriv (cutZ h) (p 2) * (p 2 - 1 / 2)))) 1 := by
      rw [hfun]
      have h2 := (((hprof.mul_const (cutY y₀ (p 1))).mul hz).const_mul τ).const_add 1
      have h3 : Real.sqrt ((1 * p 0) ^ 2 + p 1 ^ 2) = rad p := by
        rw [one_mul]
        rfl
      have h4 : (1 : ℝ) / 2 + 1 * (p 2 - 1 / 2) = p 2 := by ring
      simp only [h3, h4] at h2
      exact h2
    rw [hray.unique hcomp]
    have key := coneToChord_ineq (x := p 0) (y := p 1) (z := p 2) (r := rad p)
      (K := radialCut d (rad p)) (ψ' := deriv (radialProfile d) (rad p))
      (Ω := cutY y₀ (p 1)) (Z := cutZ h (p 2)) (W := deriv (cutZ h) (p 2)) hy₀ hy₁ h0 h1 hd0
      hsmall hτ hrsq hr0 (radialCut_mem d _) (abs_sub_one_lt_of_radialCut_ne_zero hd0)
      (deriv_radialProfile_le hd0 _) (cutY_mem y₀ _) (lt_abs_of_cutY_ne_zero hy₀)
      (cutZ_mem h _) (mul_deriv_cutZ_mem h0 h1 _)
    simpa only [coneToChordFactor, coneToChordProfile, radialProfile] using key

/-! ## The straightening is an automorphism of the cylinder -/

/-- The coordinates of the straightening. -/
theorem coneToChord_apply (y₀ h d τ : ℝ) (p : E3) :
    coneToChord y₀ h d τ p 0 = p 0 * (coneToChordFactor y₀ h d τ p)⁻¹ ∧
    coneToChord y₀ h d τ p 1 = p 1 ∧
    coneToChord y₀ h d τ p 2 = 1 / 2 + (p 2 - 1 / 2) * (coneToChordFactor y₀ h d τ p)⁻¹ :=
  rescale_apply _ p

/-- Where the factor is `1` the straightening fixes the point. -/
theorem coneToChord_of_factor_eq_one {y₀ h d τ : ℝ} {p : E3}
    (hp : coneToChordFactor y₀ h d τ p = 1) : coneToChord y₀ h d τ p = p :=
  Rescale.rescale_of_eq_one hp

/-- The straightening at the time `0` is the identity. -/
theorem coneToChord_zero (y₀ h d : ℝ) (p : E3) : coneToChord y₀ h d 0 p = p :=
  coneToChord_of_factor_eq_one (by simp [coneToChordFactor])

/-- The factor is `1 + χ (r - 1)` with a coefficient `χ` in `[0, 1]`. -/
theorem exists_coneToChordFactor_eq (y₀ h d : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (p : E3) :
    ∃ χ ∈ Icc (0 : ℝ) 1, coneToChordFactor y₀ h d τ p = 1 + χ * (rad p - 1) := by
  have hK := radialCut_mem d (rad p)
  have hΩ := cutY_mem y₀ (p 1)
  have hZ := cutZ_mem h (p 2)
  refine ⟨τ * (radialCut d (rad p) * cutY y₀ (p 1) * cutZ h (p 2)), ⟨?_, ?_⟩, ?_⟩
  · exact mul_nonneg hτ.1 (mul_nonneg (mul_nonneg hK.1 hΩ.1) hZ.1)
  · exact mul_le_one₀ hτ.2 (mul_nonneg (mul_nonneg hK.1 hΩ.1) hZ.1)
      (mul_le_one₀ (mul_le_one₀ hK.2 hΩ.1 hΩ.2) hZ.1 hZ.2)
  · simp only [coneToChordFactor, coneToChordProfile, radialProfile]
    ring

/-- **The straightening maps the cylinder onto itself.** -/
theorem coneToChord_mem_cyl {y₀ h d τ : ℝ} (hy₀ : 0 < y₀) (h0 : 0 < h) (h1 : h < 1 / 4)
    (hd0 : 0 < d) (hdh : d ≤ h / 2) (hτ : τ ∈ Icc (0 : ℝ) 1) (p : E3) :
    coneToChord y₀ h d τ p ∈ cyl ↔ p ∈ cyl := by
  have hd : d ≤ 1 / 4 := by linarith
  obtain ⟨e0, e1, e2⟩ := coneToChord_apply y₀ h d τ p
  have hpos := coneToChordFactor_pos y₀ h hd0 hd hτ p
  obtain ⟨χ, hχ, hlam⟩ := exists_coneToChordFactor_eq y₀ h d hτ p
  have hr := rad_sq p
  have hr0 := rad_nonneg p
  by_cases hone : coneToChordFactor y₀ h d τ p = 1
  · rw [coneToChord_of_factor_eq_one hone]
  -- the factor is not `1`: the point is in the support of the profile
  have hprof : coneToChordProfile y₀ h d p ≠ 0 := by
    intro h2
    exact hone (by simp [coneToChordFactor, h2])
  obtain ⟨g1, g2, g3⟩ := of_coneToChordProfile_ne_zero hy₀ h0 h1 hd0 hprof
  rw [abs_lt] at g1 g3
  have hmem : ∀ q : E3, q ∈ cyl ↔ q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1 := fun q => Iff.rfl
  rw [hmem, hmem, e0, e1, e2]
  generalize coneToChordFactor y₀ h d τ p = lam at hpos hlam hone
  have hinv : (p 0 * lam⁻¹) ^ 2 = p 0 ^ 2 / lam ^ 2 := by
    rw [mul_pow, inv_pow, div_eq_mul_inv]
  rw [hinv]
  have hz2 : 0 ≤ p 2 ∧ p 2 ≤ 1 := ⟨by linarith [g3.1], by linarith [g3.2]⟩
  constructor
  · rintro ⟨c1, -, -⟩
    refine ⟨?_, hz2.1, hz2.2⟩
    -- outside the wall the point stays outside
    by_contra hcon
    rw [not_le] at hcon
    have hr1 : 1 < rad p := by
      by_contra hc
      rw [not_lt] at hc
      have : rad p ^ 2 ≤ 1 := pow_le_one₀ hr0 hc
      linarith
    have hl1 : 1 ≤ lam := by
      have : 0 ≤ χ * (rad p - 1) := mul_nonneg hχ.1 (by linarith)
      linarith
    have hl2 : lam ≤ rad p := by
      have h3 : 0 ≤ (1 - χ) * (rad p - 1) := mul_nonneg (by linarith [hχ.2]) (by linarith)
      have h4 : rad p - (1 + χ * (rad p - 1)) = (1 - χ) * (rad p - 1) := by ring
      linarith
    have hy : 0 < p 1 ^ 2 := by
      have : 0 < |p 1| := lt_trans (by positivity) g2
      have h3 : 0 < |p 1| ^ 2 := by positivity
      rwa [sq_abs] at h3
    have hl3 : 1 < lam := by
      rcases eq_or_lt_of_le hl1 with h4 | h4
      · exact absurd h4.symm hone
      · exact h4
    have h5 : p 0 ^ 2 / lam ^ 2 ≤ 1 - p 1 ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h5
    have h6 : 0 < p 1 ^ 2 * (lam ^ 2 - 1) := mul_pos hy (by nlinarith)
    have h7 : lam ^ 2 ≤ rad p ^ 2 := pow_le_pow_left₀ (by linarith) hl2 2
    nlinarith
  · rintro ⟨c1, -, -⟩
    have hr1 : rad p ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      have : 1 < rad p ^ 2 := one_lt_pow₀ hc two_ne_zero
      linarith
    have hl1 : lam ≤ 1 := by
      have : χ * (rad p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hχ.1 (by linarith)
      linarith
    have hl2 : rad p ≤ lam := by
      have h3 : 0 ≤ (1 - χ) * (1 - rad p) := mul_nonneg (by linarith [hχ.2]) (by linarith)
      have h4 : 1 + χ * (rad p - 1) - rad p = (1 - χ) * (1 - rad p) := by ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have h5 : p 0 ^ 2 / lam ^ 2 ≤ 1 - p 1 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h6 : 0 ≤ p 1 ^ 2 * (1 - lam ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
        have h7 : rad p ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hr0 hl2 2
        nlinarith
      linarith
    · have h6 : -(lam / 2) ≤ p 2 - 1 / 2 := by linarith [g3.1, g1.1]
      have h7 : -(1 / 2) ≤ (p 2 - 1 / 2) * lam⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith
      linarith
    · have h6 : p 2 - 1 / 2 ≤ lam / 2 := by linarith [g3.2, g1.1]
      have h7 : (p 2 - 1 / 2) * lam⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        linarith
      linarith

/-- **The straightening is an automorphism of the cylinder**, for every time in `[0, 1]`. -/
theorem isCylAut_coneToChord {y₀ h d τ : ℝ} (hy₀ : 0 < y₀) (hy₁ : y₀ ≤ 1) (h0 : 0 < h)
    (h1 : h < 1 / 4) (hd0 : 0 < d) (hsmall : 1440 * d < h * (1 - 3 * h) * y₀ ^ 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : IsCylAut (coneToChord y₀ h d τ) := by
  have hdh := le_half_of_small hy₀ hy₁ h0 h1 hsmall
  have hd : d ≤ 1 / 4 := by linarith
  have hsm := contDiff_coneToChordFactor_apply y₀ h hd0 hd τ
  have hdiff : Differentiable ℝ (coneToChordFactor y₀ h d τ) := hsm.differentiable (by simp)
  have hpos := coneToChordFactor_pos y₀ h hd0 hd hτ
  have hcond := fderiv_coneToChordFactor_lt hy₀ hy₁ h0 h1 hd0 hsmall hτ
  refine ⟨?_, ⟨Rescale.injective projXZ_projXZ hpos hdiff hcond,
    Rescale.surjective projXZ_projXZ hpos hsm.continuous
      fun p hp => coneToChordFactor_of_le_norm hy₀ h0 h1 hd0 hd τ hp⟩,
    Rescale.injective_fderiv projXZ_projXZ hpos hdiff hcond,
    coneToChord_mem_cyl hy₀ h0 h1 hd0 hdh hτ, ?_⟩
  · have h2 := Rescale.contDiff (P := projXZ) (c := ctr) (Q := ℝ)
      (lam := fun _ => coneToChordFactor y₀ h d τ) (fun _ p => (hpos p).ne')
      (hsm.comp contDiff_snd)
    exact h2.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  · refine ⟨0, ?_⟩
    have hq : Continuous fun q : E3 => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
    have hU : {q : E3 | q 0 ^ 2 + q 1 ^ 2 < 1 / 4} ∈ 𝓝 (0 : E3) :=
      (isOpen_lt hq continuous_const).mem_nhds (by simp)
    filter_upwards [hU] with q hq
    exact coneToChord_of_factor_eq_one
      (by simp [coneToChordFactor, coneToChordProfile_of_lt hd0 hd hq])

/-- The straightening depends smoothly on the time, run through by the smooth transition. -/
theorem contDiff_coneToChord (y₀ h : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4) :
    ContDiff ℝ ∞ fun x : ℝ × E3 => coneToChord y₀ h d (Real.smoothTransition x.1) x.2 := by
  refine Rescale.contDiff (P := projXZ) (c := ctr) (Q := ℝ)
    (lam := fun u => coneToChordFactor y₀ h d (Real.smoothTransition u)) (fun u p => ?_) ?_
  · exact (coneToChordFactor_pos y₀ h hd0 hd
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ p).ne'
  · exact (contDiff_coneToChordFactor y₀ h hd0 hd).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- The straightening fixes the wall of the cylinder. -/
theorem coneToChord_of_wall (y₀ h d τ : ℝ) {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    coneToChord y₀ h d τ p = p := by
  refine coneToChord_of_factor_eq_one ?_
  have h1 : rad p = 1 := by
    unfold rad
    rw [hp, Real.sqrt_one]
  simp [coneToChordFactor, coneToChordProfile, radialProfile, h1]

/-- **The straightening at the time `1` carries cones to chords**: the point at depth `s ≤ d` of
the segment from a point `q` of the wall to the centre is carried to the point at depth `s` of
the chord through `q`, if `q` is away from the plane `y = 0` and from the faces. -/
theorem coneToChord_coneArc {y₀ h d : ℝ} (hy₀ : 0 < y₀) (h0 : 0 < h) (h1 : h < 1 / 4) (hd0 : 0 < d)
    (hd : d ≤ 1 / 4) {q : E3} (hq : q 0 ^ 2 + q 1 ^ 2 = 1) (hqy : y₀ ≤ |q 1|)
    (hqz : |q 2 - 1 / 2| ≤ 1 / 2 - 2 * h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) d) :
    coneToChord y₀ h d 1 (coneArc q s) = chordPoint s q := by
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have k0 : coneArc q s 0 = (1 - s) * q 0 := by
    simp [coneArc, c0]
  have k1 : coneArc q s 1 = (1 - s) * q 1 := by
    simp [coneArc, c1]
  have k2 : coneArc q s 2 = 1 / 2 + (1 - s) * (q 2 - 1 / 2) := by
    simp [coneArc, c2]
  have hrad : rad (coneArc q s) = 1 - s := by
    unfold rad
    rw [k0, k1]
    have : ((1 - s) * q 0) ^ 2 + ((1 - s) * q 1) ^ 2 = (1 - s) ^ 2 := by
      have : ((1 - s) * q 0) ^ 2 + ((1 - s) * q 1) ^ 2 = (1 - s) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) := by
        ring
      rw [this, hq, mul_one]
    rw [this, Real.sqrt_sq hs1.le]
  have hK : radialCut d (rad (coneArc q s)) = 1 := by
    rw [hrad]
    refine radialCut_eq_one hd0 ?_
    have : 1 - s - 1 = -s := by ring
    rw [this, abs_neg, abs_of_nonneg hs.1]
    exact hs.2
  have hΩ : cutY y₀ (coneArc q s 1) = 1 := by
    rw [k1]
    refine cutY_eq_one hy₀ ?_
    rw [abs_mul, abs_of_pos hs1]
    nlinarith [hs.2, abs_nonneg (q 1)]
  have hZ : cutZ h (coneArc q s 2) = 1 := by
    rw [k2]
    refine cutZ_eq_one h0 h1 ?_
    have : (1 : ℝ) / 2 + (1 - s) * (q 2 - 1 / 2) - 1 / 2 = (1 - s) * (q 2 - 1 / 2) := by ring
    rw [this, abs_mul, abs_of_pos hs1]
    have h3 : (1 - s) * |q 2 - 1 / 2| ≤ 1 * |q 2 - 1 / 2| :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)
    linarith
  have hlam : coneToChordFactor y₀ h d 1 (coneArc q s) = 1 - s := by
    rw [coneToChordFactor, coneToChordProfile, radialProfile, hK, hΩ, hZ, hrad]
    ring
  obtain ⟨e0, e1, e2⟩ := coneToChord_apply y₀ h d 1 (coneArc q s)
  have g0 : chordPoint s q 0 = q 0 := by simp [chordPoint]
  have g1 : chordPoint s q 1 = (1 - s) * q 1 := by simp [chordPoint]
  have g2 : chordPoint s q 2 = q 2 := by simp [chordPoint]
  ext i
  fin_cases i
  · show coneToChord y₀ h d 1 (coneArc q s) 0 = chordPoint s q 0
    rw [e0, g0, hlam, k0]
    field_simp
  · show coneToChord y₀ h d 1 (coneArc q s) 1 = chordPoint s q 1
    rw [e1, g1, k1]
  · show coneToChord y₀ h d 1 (coneArc q s) 2 = chordPoint s q 2
    rw [e2, g2, hlam, k2]
    field_simp
    ring

end RelKauffmanCylinder

end Skein
