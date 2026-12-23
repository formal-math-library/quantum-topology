/-
A coordinate box of the neighbourhood of the standard handlebody round the hole `0`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeStrands

/-!
# A coordinate box round the hole `0`

The neighbourhood `Surface.StandardModel.handleSet g ε` of the standard handlebody of genus `g`
is a thickening, with interval fibres, of a planar domain.  This file describes the part of it
over a ring round the hole `0`, cut along a ray, as the image of a coordinate box.

In the plane the ring is the region between the circle of radius `11ρ/10` about the centre of
the hole `0` and the closed curve with a straight side at the distance `31ρ/10`, with the
columns rescaled by the column factor of the bridge; the rescaling turns the rays from the
centre into the horizontal lines across the bridge, and the ring is cut along the ray which
becomes the line at the height `y₀`.  The coordinates are the angle `σ` in full turns, the
radial parameter `t ∈ (0, 1)` and the height divided by the half-height of the neighbourhood.

## Main definitions and statements

* `Surface.StandardModel.ringPoint`, `Surface.StandardModel.ringChart`,
  `Surface.StandardModel.ringCoord`: the point of the plane, the chart and its inverse.
* `Surface.StandardModel.contDiffOn_ringChart`, `Surface.StandardModel.contDiffOn_ringCoord`,
  `Surface.StandardModel.ringCoord_ringChart`, `Surface.StandardModel.ringChart_mem_handleSet`.
* `Surface.StandardModel.mem_image_ringChart`: the points of the neighbourhood over the cut
  ring are the points of the image of the box.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ} {ε y₀ : ℝ}

/-! ### The ring in the plane -/

/-- The polar radius of the outer curve of the ring round the hole `0`: the circle of radius
`19ρ/10` with a straight side at the distance `31ρ/10` towards the bridge. -/
def ringOuter (g : ℕ) (σ : ℝ) : ℝ :=
  bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) σ

/-- The polar radius of the point of the ring with the angle `σ` and the radial parameter `t`:
it runs from `11ρ/10` at `t = 0` to the outer curve at `t = 1`. -/
def ringRad (g : ℕ) (σ t : ℝ) : ℝ :=
  11 / 10 * holeRadius g + t * (ringOuter g σ - 11 / 10 * holeRadius g)

/-- The point of the plane with the angle `σ` and the radial parameter `t` about the centre of
the hole `0`, with the columns rescaled by the column factor of the bridge. -/
def ringPoint (g : ℕ) (σ t : ℝ) : ℂ :=
  (colScale (bridgeFactor g) 1 ((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ, 0)).1

/-- The outer curve of the ring is at least `19ρ/10` from the centre of the hole. -/
theorem le_ringOuter (hg : 0 < g) (σ : ℝ) : 19 / 10 * holeRadius g ≤ ringOuter g σ := by
  have hρ := holeRadius_pos hg
  exact le_bulge abs_one (by positivity) (by linarith) σ

/-- The outer curve of the ring is smooth. -/
theorem contDiff_ringOuter (g : ℕ) : ContDiff ℝ ∞ (ringOuter g) :=
  contDiff_bulge 1 _ _

/-- The outer curve of the ring is a function of the angle. -/
theorem ringOuter_add_intCast (g : ℕ) (σ : ℝ) (k : ℤ) : ringOuter g (σ + k) = ringOuter g σ := by
  have h : Function.Periodic (ringOuter g) 1 := fun s => bulge_add_one 1 _ _ s
  have h2 := h.int_mul k σ
  rwa [mul_one] at h2

/-- The points of the unit circle are a function of the angle. -/
theorem curve_add_intCast (σ : ℝ) (k : ℤ) : curve (σ + k) = curve σ := by
  have h2 := periodic_curve.int_mul k σ
  rwa [mul_one] at h2

/-- For a radial parameter in `(0, 1)` the polar radius lies between `11ρ/10` and the outer
curve. -/
theorem ringRad_mem (hg : 0 < g) (σ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    11 / 10 * holeRadius g < ringRad g σ t ∧ ringRad g σ t < ringOuter g σ := by
  have hρ := holeRadius_pos hg
  have h := le_ringOuter hg σ
  unfold ringRad
  constructor <;> nlinarith

/-- The first coordinate of a point of the ring. -/
theorem ringPoint_re (g : ℕ) (σ t : ℝ) :
    (ringPoint g σ t).re = sideCentre g 1 + ringRad g σ t * Real.cos (2 * Real.pi * σ) := by
  show ((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ).re = _
  rw [re_add_mul_curve]

/-- The points of the ring lie on the side of the hole `0` of the line at the distance `31ρ/10`
from its centre. -/
theorem ringPoint_re_lt (hg : 0 < g) (σ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (ringPoint g σ t).re < sideCentre g 1 + 31 / 10 * holeRadius g := by
  have hρ := holeRadius_pos hg
  obtain ⟨h1, h2⟩ := ringRad_mem hg σ ht0 ht1
  have h3 : ringOuter g σ * (1 * Real.cos (2 * Real.pi * σ)) ≤ 31 / 10 * holeRadius g :=
    bulge_mul_le abs_one (by positivity) (by linarith) σ
  rw [one_mul] at h3
  rw [ringPoint_re]
  rcases le_or_gt (Real.cos (2 * Real.pi * σ)) 0 with hC | hC
  · nlinarith
  · nlinarith

/-- The points of the ring lie in the region of the sheets. -/
theorem ringPoint_mem_sheetRegion (hg : 2 ≤ g) (σ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ringPoint g σ t ∈ sheetRegion g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨h1, h2⟩ := ringRad_mem hg0 σ ht0 ht1
  have h3 : (sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ ∈ sheetRegion g :=
    sideCentre_add_mem_sheetRegion hg abs_one (by positivity) (by linarith) (by linarith) le_rfl
      (by linarith) h2
  have h4 : |((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ).im| ≤
      10 / 7 * (31 / 10 * holeRadius g) :=
    abs_im_sideCentre_add_le (g := g) (e := 1) (by positivity) (by linarith) (by linarith) h2.le
  exact (isColFactor_bridgeFactor hg0).colScale_mem_sheetDomain hg 1
    (p := ((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ, 0)) h3 (by
      show |((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ).im| ≤ 5 * holeRadius g
      linarith)

/-- The point of the ring is a smooth function of the angle and the radial parameter. -/
theorem contDiff_ringPoint (hg : 0 < g) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ringPoint g (p 0) (p 1) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hrad : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ringRad g (p 0) (p 1) :=
    contDiff_const.add (h1.mul (((contDiff_ringOuter g).comp h0).sub contDiff_const))
  have hw : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      (sideCentre g 1 : ℂ) + (ringRad g (p 0) (p 1) : ℂ) * curve (p 0) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hrad).mul (contDiff_curve.comp h0))
  exact contDiff_fst.comp ((isColFactor_bridgeFactor hg).contDiff_colScale.comp
    (contDiff_const.prodMk (hw.prodMk contDiff_const)))

/-! ### The chart -/

/-- The half-height of the neighbourhood of the standard handlebody over a point of the plane:
the neighbourhood is the set of the points whose height has absolute value less than it. -/
def handleHeight (g : ℕ) (ε : ℝ) (v : ℂ) : ℝ :=
  √(profile g v.re v.im + ε * handleWeight g !₂[v.re, v.im, 0])

/-- **The chart of the ring round the hole `0`**: the point with the coordinates `(σ, t, λ)`
lies over the point of the ring with the angle `σ` and the radial parameter `t`, at the height
`λ` times the half-height of the neighbourhood. -/
def ringChart (g : ℕ) (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(ringPoint g (p 0) (p 1)).re, (ringPoint g (p 0) (p 1)).im,
    p 2 * handleHeight g ε (ringPoint g (p 0) (p 1))]

/-- The function under the root of the half-height is positive over the region of the
sheets. -/
theorem handleHeight_arg_pos (hg : 2 ≤ g) (hε : 0 < ε) {v : ℂ} (hv : v ∈ sheetRegion g) :
    0 < profile g v.re v.im + ε * handleWeight g !₂[v.re, v.im, 0] := by
  have h1 : 0 < profile g v.re v.im := mem_sheetRegion.1 hv
  have h2 := handleWeight_pos hg !₂[v.re, v.im, 0]
  positivity

/-- The projection to the plane of a point of the chart. -/
theorem planeProj_ringChart (g : ℕ) (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj (ringChart g ε p) = ringPoint g (p 0) (p 1) :=
  Complex.ext rfl rfl

/-- A point of the neighbourhood over a point of the region of the sheets is the point at a
height of absolute value less than the half-height. -/
theorem mem_handleSet_iff_sq_lt (g : ℕ) (ε : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ handleSet g ε ↔ q 2 ^ 2 <
      profile g (planeProj q).re (planeProj q).im +
        ε * handleWeight g !₂[(planeProj q).re, (planeProj q).im, 0] := by
  have h : handleWeight g !₂[(planeProj q).re, (planeProj q).im, 0] = handleWeight g q :=
    handleWeight_congr rfl rfl
  rw [h]
  show q 2 ^ 2 - profile g (q 0) (q 1) < ε * handleWeight g q ↔
    q 2 ^ 2 < profile g (q 0) (q 1) + ε * handleWeight g q
  constructor <;> intro h <;> linarith

/-- The chart takes its values in the neighbourhood of the standard handlebody. -/
theorem ringChart_mem_handleSet (hg : 2 ≤ g) (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : 0 < p 1) (h1 : p 1 < 1) (h2 : |p 2| < 1) : ringChart g ε p ∈ handleSet g ε := by
  have hpos := handleHeight_arg_pos hg hε (ringPoint_mem_sheetRegion hg (p 0) h0 h1)
  rw [mem_handleSet_iff_sq_lt, planeProj_ringChart]
  show (p 2 * handleHeight g ε (ringPoint g (p 0) (p 1))) ^ 2 < _
  unfold handleHeight
  rw [mul_pow, Real.sq_sqrt hpos.le]
  have h3 : p 2 ^ 2 < 1 := by
    have := abs_lt.1 h2
    nlinarith
  nlinarith

/-- The points of the chart lie on the side of the hole `0` of the plane at the distance
`31ρ/10` from its centre. -/
theorem ringChart_apply_zero_lt (hg : 0 < g) (ε : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : 0 < p 1) (h1 : p 1 < 1) :
    ringChart g ε p 0 < sideCentre g 1 + 31 / 10 * holeRadius g :=
  ringPoint_re_lt hg (p 0) h0 h1

/-- The half-height of the neighbourhood is smooth over the region of the sheets. -/
theorem contDiffOn_handleHeight (hg : 2 ≤ g) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (handleHeight g ε) (sheetRegion g : Set ℂ) := by
  have hre : ContDiff ℝ ∞ fun v : ℂ => v.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun v : ℂ => v.im := Complex.imCLM.contDiff
  have hpt : ContDiff ℝ ∞ fun v : ℂ => (!₂[v.re, v.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hre
    · exact him
    · exact contDiff_const
  have hS : ContDiff ℝ ∞ fun v : ℂ =>
      profile g v.re v.im + ε * handleWeight g !₂[v.re, v.im, 0] :=
    (contDiff_profile_complex g).add (contDiff_const.mul ((contDiff_handleWeight hg).comp hpt))
  exact hS.contDiffOn.sqrt fun v hv => (handleHeight_arg_pos hg hε hv).ne'

/-- The chart is smooth where the radial parameter lies in `(0, 1)`. -/
theorem contDiffOn_ringChart (hg : 2 ≤ g) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (ringChart g ε) {p | 0 < p 1 ∧ p 1 < 1} := by
  have hg0 : 0 < g := by omega
  have hP := (contDiff_ringPoint (g := g) hg0).contDiffOn (s := {p | 0 < p 1 ∧ p 1 < 1})
  have hH : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
      handleHeight g ε (ringPoint g (p 0) (p 1))) {p | 0 < p 1 ∧ p 1 < 1} :=
    (contDiffOn_handleHeight hg hε).comp hP fun p hp =>
      ringPoint_mem_sheetRegion hg (p 0) hp.1 hp.2
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp_contDiffOn hP
  · exact Complex.imCLM.contDiff.comp_contDiffOn hP
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).mul hH

/-! ### The coordinates -/

/-- The cut of the ring: the angle, in full turns, of the ray from the centre of the hole `0`
which the rescaling of the columns turns, across the bridge, into the horizontal line at the
height `y₀`. -/
def ringCut (g : ℕ) (y₀ : ℝ) : ℝ :=
  Real.arctan (y₀ / (2 * holeRadius g)) / (2 * Real.pi)

/-- The vector from the centre of the hole `0` to the point `v` of the plane, with the
rescaling of the columns undone, turned so that the cut of the ring is the negative real
axis. -/
def ringArm (g : ℕ) (y₀ : ℝ) (v : ℂ) : ℂ :=
  -(((colScaleSymm (bridgeFactor g) 1 (v, 0)).1 - (sideCentre g 1 : ℂ)) * curve (-ringCut g y₀))

/-- The angle of a point of the plane off the cut of the ring, in full turns, between the angle
of the cut and one turn more. -/
def ringAngle (g : ℕ) (y₀ : ℝ) (v : ℂ) : ℝ :=
  ringCut g y₀ + 1 / 2 + (Complex.log (ringArm g y₀ v)).im / (2 * Real.pi)

/-- **The coordinates of the ring round the hole `0`**: the angle, the radial parameter and the
height divided by the half-height of the neighbourhood. -/
def ringCoord (g : ℕ) (ε y₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ringAngle g y₀ (planeProj q),
    (‖ringArm g y₀ (planeProj q)‖ - 11 / 10 * holeRadius g) /
      (ringOuter g (ringAngle g y₀ (planeProj q)) - 11 / 10 * holeRadius g),
    q 2 / handleHeight g ε (planeProj q)]

/-- The domain of the coordinates of the ring: the points over the region of the sheets off
the cut. -/
def ringDomain (g : ℕ) (y₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | ringArm g y₀ (planeProj q) ∈ Complex.slitPlane ∧ planeProj q ∈ sheetRegion g}

/-- The lower corner of the coordinate box of the ring. -/
def ringLo (g : ℕ) (y₀ : ℝ) : Fin 3 → ℝ :=
  ![ringCut g y₀, 0, -1]

/-- The upper corner of the coordinate box of the ring. -/
def ringHi (g : ℕ) (y₀ : ℝ) : Fin 3 → ℝ :=
  ![ringCut g y₀ + 1, 1, 1]

/-- The coordinate box of the ring has a non-empty interior. -/
theorem ringLo_lt_ringHi (g : ℕ) (y₀ : ℝ) (i : Fin 3) : ringLo g y₀ i < ringHi g y₀ i := by
  fin_cases i
  · show ringCut g y₀ < ringCut g y₀ + 1
    linarith
  · show (0 : ℝ) < 1
    norm_num
  · show (-1 : ℝ) < 1
    norm_num

/-- The points of the coordinate box of the ring. -/
theorem mem_ringBox {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ i, ringLo g y₀ i < p i ∧ p i < ringHi g y₀ i} ↔
      (ringCut g y₀ < p 0 ∧ p 0 < ringCut g y₀ + 1) ∧ (0 < p 1 ∧ p 1 < 1) ∧
        (-1 < p 2 ∧ p 2 < 1) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The points of the unit circle multiply as the angles add. -/
theorem curve_add (a b : ℝ) : curve (a + b) = curve a * curve b := by
  unfold curve
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The point of the unit circle at half a turn backwards is `-1`. -/
theorem curve_neg_half : curve (-(1 / 2)) = -1 := by
  unfold curve
  have h : (2 * Real.pi * ((-(1 / 2) : ℝ) : ℂ) * Complex.I : ℂ) = -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- The arm of a point of the ring: it has the polar radius of the point and its angle, counted
from half a turn after the cut. -/
theorem ringArm_ringPoint (hg : 0 < g) (y₀ σ t : ℝ) :
    ringArm g y₀ (ringPoint g σ t) =
      (ringRad g σ t : ℂ) * curve (σ - ringCut g y₀ - 1 / 2) := by
  have h1 : colScaleSymm (bridgeFactor g) 1 (ringPoint g σ t, 0) =
      ((sideCentre g 1 : ℂ) + (ringRad g σ t : ℂ) * curve σ, 0) :=
    (isColFactor_bridgeFactor hg).colScaleSymm_colScale 1 _
  have h2 : σ - ringCut g y₀ - 1 / 2 = σ + (-ringCut g y₀ + -(1 / 2)) := by ring
  unfold ringArm
  rw [h1, h2, curve_add, curve_add, curve_neg_half]
  ring

/-- A point of the unit circle in terms of the cosine and the sine. -/
theorem curve_eq_cos_add_sin (s : ℝ) :
    curve s = Complex.cos ((2 * Real.pi * s : ℝ) : ℂ) +
      Complex.sin ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
  unfold curve
  rw [← Complex.exp_mul_I]
  congr 1
  push_cast
  ring

/-- The angle of a point of the ring whose angle lies between the cut and one turn more. -/
theorem ringAngle_ringPoint (hg : 0 < g) {σ t : ℝ} (hσ0 : ringCut g y₀ < σ)
    (hσ1 : σ < ringCut g y₀ + 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ringAngle g y₀ (ringPoint g σ t) = σ ∧ ringArm g y₀ (ringPoint g σ t) ∈ Complex.slitPlane ∧
      ‖ringArm g y₀ (ringPoint g σ t)‖ = ringRad g σ t := by
  have hρ := holeRadius_pos hg
  have hr : 0 < ringRad g σ t := lt_trans (by positivity) (ringRad_mem hg σ ht0 ht1).1
  have hπ := Real.pi_pos
  have hθ : 2 * Real.pi * (σ - ringCut g y₀ - 1 / 2) ∈ Ioc (-Real.pi) Real.pi := by
    constructor
    · nlinarith
    · nlinarith
  have hθ' : 2 * Real.pi * (σ - ringCut g y₀ - 1 / 2) ≠ Real.pi := by
    intro h
    nlinarith
  have harg : (ringArm g y₀ (ringPoint g σ t)).arg = 2 * Real.pi * (σ - ringCut g y₀ - 1 / 2) := by
    rw [ringArm_ringPoint hg, curve_eq_cos_add_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr hθ
  have hnorm : ‖ringArm g y₀ (ringPoint g σ t)‖ = ringRad g σ t := by
    rw [ringArm_ringPoint hg, norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  refine ⟨?_, ?_, hnorm⟩
  · unfold ringAngle
    rw [Complex.log_im, harg]
    field_simp
    ring
  · rw [Complex.mem_slitPlane_iff_arg, harg]
    refine ⟨hθ', fun h0 => ?_⟩
    rw [h0, norm_zero] at hnorm
    linarith

/-- **The coordinates invert the chart** on the coordinate box. -/
theorem ringCoord_ringChart (hg : 2 ≤ g) (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hσ0 : ringCut g y₀ < p 0) (hσ1 : p 0 < ringCut g y₀ + 1) (ht0 : 0 < p 1) (ht1 : p 1 < 1) :
    ringCoord g ε y₀ (ringChart g ε p) = p := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨h1, -, h3⟩ := ringAngle_ringPoint (y₀ := y₀) hg0 hσ0 hσ1 ht0 ht1
  have hpos := handleHeight_arg_pos hg hε (ringPoint_mem_sheetRegion hg (p 0) ht0 ht1)
  have hH : handleHeight g ε (ringPoint g (p 0) (p 1)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hden : ringOuter g (p 0) - 11 / 10 * holeRadius g ≠ 0 := by
    have := le_ringOuter hg0 (p 0)
    exact ne_of_gt (by linarith)
  unfold ringCoord
  rw [planeProj_ringChart, h1, h3]
  ext i
  fin_cases i
  · rfl
  · show (ringRad g (p 0) (p 1) - 11 / 10 * holeRadius g) /
      (ringOuter g (p 0) - 11 / 10 * holeRadius g) = p 1
    rw [div_eq_iff hden]
    unfold ringRad
    ring
  · show p 2 * handleHeight g ε (ringPoint g (p 0) (p 1)) /
      handleHeight g ε (ringPoint g (p 0) (p 1)) = p 2
    field_simp

/-- The chart maps the coordinate box to the domain of the coordinates. -/
theorem ringChart_mem_ringDomain (hg : 2 ≤ g) (ε : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hσ0 : ringCut g y₀ < p 0) (hσ1 : p 0 < ringCut g y₀ + 1) (ht0 : 0 < p 1) (ht1 : p 1 < 1) :
    ringChart g ε p ∈ ringDomain g y₀ := by
  have hg0 : 0 < g := by omega
  show ringArm g y₀ (planeProj (ringChart g ε p)) ∈ Complex.slitPlane ∧
    planeProj (ringChart g ε p) ∈ sheetRegion g
  rw [planeProj_ringChart]
  exact ⟨(ringAngle_ringPoint hg0 hσ0 hσ1 ht0 ht1).2.1, ringPoint_mem_sheetRegion hg (p 0) ht0 ht1⟩

/-- The arm of a point of the plane is a smooth function of the point. -/
theorem contDiff_ringArm (hg : 0 < g) (y₀ : ℝ) : ContDiff ℝ ∞ (ringArm g y₀) := by
  have h1 : ContDiff ℝ ∞ fun v : ℂ => (colScaleSymm (bridgeFactor g) 1 (v, 0)).1 :=
    contDiff_fst.comp ((isColFactor_bridgeFactor hg).contDiff_colScaleSymm.comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  exact ((h1.sub contDiff_const).mul contDiff_const).neg

/-- The domain of the coordinates of the ring is open. -/
theorem isOpen_ringDomain (hg : 0 < g) (y₀ : ℝ) : IsOpen (ringDomain g y₀) :=
  (Complex.isOpen_slitPlane.preimage
    ((contDiff_ringArm hg y₀).continuous.comp contDiff_planeProj.continuous)).inter
    ((sheetRegion g).isOpen.preimage contDiff_planeProj.continuous)

/-- The coordinates of the ring are smooth on their domain. -/
theorem contDiffOn_ringCoord (hg : 2 ≤ g) (hε : 0 < ε) (y₀ : ℝ) :
    ContDiffOn ℝ ∞ (ringCoord g ε y₀) (ringDomain g y₀) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hA : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ringArm g y₀ (planeProj q) :=
    (contDiff_ringArm hg0 y₀).comp contDiff_planeProj
  have hang : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => ringAngle g y₀ (planeProj q))
      (ringDomain g y₀) := by
    intro q hq
    have hlog : ContDiffAt ℝ ∞ Complex.log (ringArm g y₀ (planeProj q)) :=
      (Complex.contDiffAt_log hq.1).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ∞ (Complex.log ∘ fun q : EuclideanSpace ℝ (Fin 3) =>
        ringArm g y₀ (planeProj q)) q := hlog.comp q hA.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
        (Complex.log (ringArm g y₀ (planeProj q))).im) q :=
      Complex.imCLM.contDiff.contDiffAt.comp q h1
    have h3 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
        ringCut g y₀ + 1 / 2 + (Complex.log (ringArm g y₀ (planeProj q))).im / (2 * Real.pi)) q :=
      contDiffAt_const.add (h2.div_const _)
    exact h3.contDiffWithinAt
  have hnorm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => ‖ringArm g y₀ (planeProj q)‖)
      (ringDomain g y₀) := fun q hq =>
    (hA.contDiffAt.norm ℝ (Complex.slitPlane_ne_zero hq.1)).contDiffWithinAt
  have hH : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => handleHeight g ε (planeProj q))
      (ringDomain g y₀) :=
    (contDiffOn_handleHeight hg hε).comp contDiff_planeProj.contDiffOn fun q hq => hq.2
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact hang
  · refine (hnorm.sub contDiffOn_const).div (((contDiff_ringOuter g).comp_contDiffOn hang).sub
      contDiffOn_const) fun q _ => ?_
    have := le_ringOuter hg0 (ringAngle g y₀ (planeProj q))
    exact ne_of_gt (by linarith)
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).div hH fun q hq => ?_
    exact (Real.sqrt_pos.2 (handleHeight_arg_pos hg hε hq.2)).ne'

/-! ### The points over the ring -/

/-- **The points of the neighbourhood over the cut ring.**  A point of the neighbourhood of the
standard handlebody which lies over the point of the plane with the polar radius `r` between
`11ρ/10` and the outer curve and an angle `σ` off the cut, with the columns rescaled, is a
point of the image of the coordinate box under the chart. -/
theorem mem_image_ringChart (hg : 2 ≤ g) (hε : 0 < ε) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ handleSet g ε) {σ r : ℝ} (h1 : 11 / 10 * holeRadius g < r)
    (h2 : r < ringOuter g σ) (hσ : ∀ k : ℤ, σ ≠ ringCut g y₀ + k)
    (hq' : planeProj q =
      (colScale (bridgeFactor g) 1 ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ, 0)).1) :
    q ∈ ringChart g ε '' {p | ∀ i, ringLo g y₀ i < p i ∧ p i < ringHi g y₀ i} := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  -- the angle between the cut and one turn more
  set k : ℤ := ⌊σ - ringCut g y₀⌋ with hk
  have hk1 : (k : ℝ) ≤ σ - ringCut g y₀ := Int.floor_le _
  have hk2 : σ - ringCut g y₀ < k + 1 := Int.lt_floor_add_one _
  have hk3 : σ - ringCut g y₀ ≠ k := fun h => hσ k (by linarith)
  have hσ0 : ringCut g y₀ < σ - k := by
    rcases lt_or_eq_of_le hk1 with h | h
    · linarith
    · exact absurd h.symm hk3
  have hσ1 : σ - k < ringCut g y₀ + 1 := by linarith
  have hcast : σ - k = σ + ((-k : ℤ) : ℝ) := by
    push_cast
    ring
  have hO : ringOuter g (σ - k) = ringOuter g σ := by rw [hcast, ringOuter_add_intCast]
  have hC : curve (σ - k) = curve σ := by rw [hcast, curve_add_intCast]
  -- the radial parameter
  have hden : 0 < ringOuter g σ - 11 / 10 * holeRadius g := by linarith
  set t : ℝ := (r - 11 / 10 * holeRadius g) / (ringOuter g σ - 11 / 10 * holeRadius g) with ht
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hden]
    linarith
  have hrad : ringRad g (σ - k) t = r := by
    unfold ringRad
    rw [hO, ht, div_mul_cancel₀ _ hden.ne']
    ring
  have hpt : ringPoint g (σ - k) t = planeProj q := by
    unfold ringPoint
    rw [hrad, hC, hq']
  -- the height
  have hmem : planeProj q ∈ sheetRegion g := hpt ▸ ringPoint_mem_sheetRegion hg (σ - k) ht0 ht1
  have hpos := handleHeight_arg_pos hg hε hmem
  have hH : 0 < handleHeight g ε (planeProj q) := Real.sqrt_pos.2 hpos
  have hlt : |q 2| < handleHeight g ε (planeProj q) := by
    have h := (mem_handleSet_iff_sq_lt g ε q).1 hq
    unfold handleHeight
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h
  have hlam : |q 2 / handleHeight g ε (planeProj q)| < 1 := by
    rw [abs_div, abs_of_pos hH, div_lt_one hH]
    exact hlt
  refine ⟨!₂[σ - k, t, q 2 / handleHeight g ε (planeProj q)], mem_ringBox.2
    ⟨⟨hσ0, hσ1⟩, ⟨ht0, ht1⟩, abs_lt.1 hlam⟩, ?_⟩
  ext i
  fin_cases i
  · show (ringPoint g (σ - k) t).re = q 0
    rw [hpt]
    rfl
  · show (ringPoint g (σ - k) t).im = q 1
    rw [hpt]
    rfl
  · show q 2 / handleHeight g ε (planeProj q) * handleHeight g ε (ringPoint g (σ - k) t) = q 2
    rw [hpt]
    field_simp

end Surface.StandardModel
