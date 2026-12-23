/-
The corner model of the finger move: two dips of the flat cross which meet under a corner of
the standard ball.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.ChebyshevFrobenius.DipStrip
import Canon.Lemmas.Skein.ChebyshevFrobenius.TriangularChart
import Canon.Lemmas.Skein.OrientedBall

/-!
# The corner model of the finger move

In the standard ball of `ℝ³` the standard `0`-smoothing of the standard crossing is, near the
boundary, the flat cross: its four arms are the flat bands of half-width `1/4` around the four
half-axes.  The *corner model* of the finger move (the second Reidemeister move) dips the western
arm and the southern arm, and moves each of the two dips sideways only, until they cross under
the corner `(-14/5, -14/5)` of the square:

* the *finger* is the piece `x ∈ [-59/20, -53/20]` of the western arm.  Its chart
  `Skein.KCF.cornerFingerChart` keeps the first coordinate, `x = -14/5 + p₀ / 20`, in every
  layer; between the heights `-1/250` and `-1/125` the layers are pinched across, from the
  half-width `3` to `3/80`, and between the heights `-3/100` and `-1/25` they are moved south,
  from `y = 0` to `y = -14/5`.  The bottom of the finger, at the height `-1/20`, is the thin flat
  strip `(-14/5 + τ / 20, -14/5 + s / 320, -1/20)`, `|τ| ≤ 3/2`, which runs eastwards;
* the *sag* is the piece `y ∈ [-59/20, -53/20]` of the southern arm.  Its chart
  `Skein.KCF.cornerSagChart` keeps `y = -14/5 + p₀ / 20` in every layer; between the heights
  `-1/240` and `-1/120` the layers are pinched and between the heights `-1/120` and `-1/60` they
  are moved west, from `x = 0` to `x = -14/5`.  The bottom of the sag, at the height `-1/48`, is
  the thin flat strip `(-14/5 - s / 320, -14/5 + τ / 20, -1/48)`, `|τ| ≤ 3/2`, which runs
  northwards.

Both dips are the strip `Skein.KCF.cornerStrip` in their charts.  Since a dip moves only across
its own direction, the core of each of the two strips advances with the constant speed `1/20`
along its arm, and its band is seen from above everywhere.  The sag has left the layers of the
finger before the finger starts to move south, and the finger moves south below the sag.  The
plans of the two dips meet in two points: at the corner, where the bottom of the sag passes over
the bottom of the finger, and once more where the second leg of the sag passes over the second
leg of the finger.

`Skein.KCF.cornerCross` is a chart around the corner in which the bottom of the sag and the
bottom of the finger are the upper and the lower band of the standard crossing, both affinely
parametrised.

## Main definitions

* `Skein.KCF.cornerDip`, `Skein.KCF.cornerStrip`: the depth of the dips and their strip.
* `Skein.KCF.cornerFingerChart`, `Skein.KCF.cornerSagChart`: the charts of the two dips.
* `Skein.KCF.cornerGap`, `Skein.KCF.cornerHeight`, `Skein.KCF.cornerCross`: the chart of the new
  crossing.
* `Skein.KCF.cornerTangle`: the `0`-smoothing after the two dips.
* `Skein.KCF.cornerSmoothing`: the two smoothings of the new crossing, in the standard ball.

## Main statements

* `Skein.KCF.isStripOn_cornerStrip`, `Skein.KCF.stripIsotopic_cornerStrip`: the strip of the dips
  is an embedded band, joined to the flat strip by a family of germs of bands.
* `Skein.KCF.isOrientedBall_cornerFingerChart`, `Skein.KCF.isOrientedBall_cornerSagChart`,
  `Skein.KCF.isOrientedBall_cornerCross` and `Skein.KCF.cornerFingerChart_image_subset`,
  `Skein.KCF.cornerSagChart_image_subset`, `Skein.KCF.cornerCross_image_subset`: the three charts
  are oriented coordinate balls inside the standard ball.
* `Skein.KCF.cornerFingerChart_flat`, `Skein.KCF.cornerSagChart_flat`: the flat strips of the two
  charts are pieces of the western and of the southern arm.
* `Skein.KCF.cornerFingerChart_cornerStrip_of_abs_le`,
  `Skein.KCF.cornerSagChart_cornerStrip_of_abs_le`: the bottoms of the two dips.
* `Skein.KCF.cornerCross_overStrip`, `Skein.KCF.cornerCross_underStrip`: the two bands of the new
  crossing are pieces of the bottom of the sag and of the bottom of the finger.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

/-! ### The two dips -/

/-- The depth of the dips of the corner model: `-5/2` for `|τ| ≤ 3/2` and `0` for `2 ≤ |τ|`. -/
def cornerDip (τ : ℝ) : ℝ :=
  -(5 / 2) * Real.smoothTransition ((4 - τ * τ) * (4 / 7))

/-- The strip of the dips of the corner model, in their charts: the flat strip `(τ, s / 4, 0)`
moved to the height `cornerDip τ`. -/
def cornerStrip : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  dipStrip cornerDip

/-- The chart of the finger of the corner model: the triangular chart with the heights scaled by
`1/50` whose layers are the rectangles `|x + 14/5| ≤ 3/20`, `|y - b| ≤ 3 κ`, where the
half-width `3 κ` is `3` at the heights `z ≥ -1/5` of the chart and `3/80` at the heights
`z ≤ -2/5`, and the centre `b` is `0` at the heights `z ≥ -3/2` and `-14/5` at the heights
`z ≤ -2`. -/
def cornerFingerChart : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  shearChart (fun _ => -(14 / 5)) (fun z => -(14 / 5) * (1 - step (-2) (-(3 / 2)) z))
    (fun _ => 1 / 20) (fun z => 1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) z) (1 / 50)

/-- The chart of the sag of the corner model: a triangular chart with the heights scaled by
`1/120`, followed by the quarter turn `(x, y, z) ↦ (-y, x, z)`.  Its layers are the rectangles
`|x - a| ≤ 3 κ`, `|y + 14/5| ≤ 3/20`, where the half-width `3 κ` is `3` at the heights
`z ≥ -1/2` of the chart and `3/80` at the heights `z ≤ -1`, and the centre `a` is `0` at the
heights `z ≥ -1` and `-14/5` at the heights `z ≤ -2`. -/
def cornerSagChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  quarterTurn (shearChart (fun _ => -(14 / 5)) (fun z => 14 / 5 * (1 - step (-2) (-1) z))
    (fun _ => 1 / 20) (fun z => 1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z) (1 / 120) p)

/-! ### The chart of the new crossing -/

/-- A smooth function on `ℝ³` with values in `[0, 1]` which is positive exactly at the points
with `|x| > 1/2` and `|y| > 1/2`, over the four corners of the square, where neither band of the
standard crossing passes, and equal to `1` where `x² ≥ 1/2` and `y² ≥ 1/2`. -/
def cornerGap (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (4 * (p 0 * p 0) - 1) * Real.smoothTransition (4 * (p 1 * p 1) - 1)

/-- The height map of the chart of the new crossing.  It increases along the third axis, it is
`-1/48`, the height of the bottom of the sag, on the upper band `z = hill x`, `|y| ≤ 1/4` of the
standard crossing, and `-1/20`, the height of the bottom of the finger, on the lower band
`z = -hill y`, `|x| ≤ 1/4`. -/
def cornerHeight (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 48) - (1 / 20 - 1 / 48) * (hill (p 0) - p 2 + cornerGap p) /
    (hill (p 0) + hill (p 1) + 2 * cornerGap p)

/-- The chart of the new crossing, around the corner `(-14/5, -14/5)`: a quarter turn and the
scale `1/80` in the plane, and the height `cornerHeight`. -/
def cornerCross (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(14 / 5) - p 1 / 80, -(14 / 5) + p 0 / 80, cornerHeight p]

/-! ### The pictures -/

/-- The standard `0`-smoothing after the two dips of the corner model: its parts in the charts
of the finger and of the sag are replaced by the images of the strip of the dips. -/
def cornerTangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  zeroSmoothing \ (cornerFingerChart '' standardBall ∪ cornerSagChart '' standardBall) ∪
    (cornerFingerChart '' (cornerStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
      cornerSagChart '' (cornerStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))

/-- The picture of a smoothing of the new crossing of the corner model: the picture after the
two dips, with its part in the ball of the new crossing replaced by the image of the picture
`T`. -/
def cornerSmoothing (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  cornerTangle \ cornerCross '' standardBall ∪ cornerCross '' (T ∩ standardBall)

/-! ### The coordinates of the charts -/

@[simp]
theorem cornerStrip_apply_zero (q : ℝ × ℝ) : cornerStrip q 0 = q.1 := rfl

@[simp]
theorem cornerStrip_apply_one (q : ℝ × ℝ) : cornerStrip q 1 = q.2 / 4 := rfl

@[simp]
theorem cornerStrip_apply_two (q : ℝ × ℝ) : cornerStrip q 2 = cornerDip q.1 := rfl

@[simp]
theorem cornerFingerChart_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    cornerFingerChart p 0 = -(14 / 5) + 1 / 20 * p 0 := rfl

@[simp]
theorem cornerFingerChart_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    cornerFingerChart p 1 = -(14 / 5) * (1 - step (-2) (-(3 / 2)) (p 2)) +
      (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (p 2)) * p 1 := rfl

@[simp]
theorem cornerFingerChart_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    cornerFingerChart p 2 = 1 / 50 * p 2 := rfl

/-- The chart of the sag, in coordinates. -/
theorem cornerSagChart_eq (p : EuclideanSpace ℝ (Fin 3)) :
    cornerSagChart p = !₂[-(14 / 5 * (1 - step (-2) (-1) (p 2)) +
      (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (p 2)) * p 1), -(14 / 5) + 1 / 20 * p 0,
      1 / 120 * p 2] := by
  rw [cornerSagChart, quarterTurn_apply]
  rfl

@[simp]
theorem cornerSagChart_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    cornerSagChart p 0 = -(14 / 5 * (1 - step (-2) (-1) (p 2)) +
      (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (p 2)) * p 1) := by
  rw [cornerSagChart_eq]
  rfl

@[simp]
theorem cornerSagChart_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    cornerSagChart p 1 = -(14 / 5) + 1 / 20 * p 0 := by
  rw [cornerSagChart_eq]
  rfl

@[simp]
theorem cornerSagChart_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    cornerSagChart p 2 = 1 / 120 * p 2 := by
  rw [cornerSagChart_eq]
  rfl

@[simp]
theorem cornerCross_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    cornerCross p 0 = -(14 / 5) - p 1 / 80 := rfl

@[simp]
theorem cornerCross_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    cornerCross p 1 = -(14 / 5) + p 0 / 80 := rfl

@[simp]
theorem cornerCross_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    cornerCross p 2 = cornerHeight p := rfl

/-! ### The strip of the dips -/

theorem contDiff_cornerDip : ContDiff ℝ ∞ cornerDip := by
  unfold cornerDip
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The bottom of the dips. -/
theorem cornerDip_of_abs_le {τ : ℝ} (h : |τ| ≤ 3 / 2) : cornerDip τ = -(5 / 2) := by
  have h1 := abs_le.1 h
  rw [cornerDip, Real.smoothTransition.one_of_one_le (by nlinarith [h1.1, h1.2])]
  ring

/-- The dips are flat near the two ends. -/
theorem cornerDip_of_le_abs {τ : ℝ} (h : 2 ≤ |τ|) : cornerDip τ = 0 := by
  have h1 : 4 ≤ τ * τ := by
    rcases le_abs.1 h with h | h <;> nlinarith
  rw [cornerDip, Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  ring

theorem cornerDip_nonpos (τ : ℝ) : cornerDip τ ≤ 0 := by
  have := Real.smoothTransition.nonneg ((4 - τ * τ) * (4 / 7))
  unfold cornerDip
  linarith

theorem neg_le_cornerDip (τ : ℝ) : -(5 / 2) ≤ cornerDip τ := by
  have := Real.smoothTransition.le_one ((4 - τ * τ) * (4 / 7))
  unfold cornerDip
  linarith

/-- The strip of the dips is an embedded band of the standard ball. -/
theorem isStripOn_cornerStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Skein.StripSurgery.IsStripOn 1 cornerStrip ℓ :=
  isStripOn_dipStrip ℓ contDiff_cornerDip (fun _ ht => cornerDip_of_le_abs ht) fun t _ => by
    rw [abs_le]
    constructor <;> linarith [cornerDip_nonpos t, neg_le_cornerDip t]

/-- The strip of the dips is joined to the flat strip by a family of germs of bands. -/
theorem stripIsotopic_cornerStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Skein.StripSurgery.StripIsotopic
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ cornerStrip ℓ :=
  stripIsotopic_dipStrip ℓ (D₀ := fun _ => 0) contDiff_const contDiff_cornerDip (fun _ _ => rfl)
    (fun _ ht => cornerDip_of_le_abs ht) (fun _ _ => by norm_num) fun t _ => by
    rw [abs_le]
    constructor <;> linarith [cornerDip_nonpos t, neg_le_cornerDip t]

/-! ### The chart of the finger -/

private theorem contDiff_fingerCentre :
    ContDiff ℝ ∞ fun z : ℝ => -(14 / 5) * (1 - step (-2) (-(3 / 2)) z) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_step _ _))

private theorem contDiff_fingerScale :
    ContDiff ℝ ∞ fun z : ℝ => 1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) z :=
  contDiff_const.add (contDiff_const.mul (contDiff_step _ _))

private theorem fingerScale_pos (z : ℝ) : 0 < 1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) z := by
  have := step_nonneg (-(2 / 5)) (-(1 / 5)) z
  linarith

/-- The chart of the finger is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_cornerFingerChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) cornerFingerChart :=
  isOrientedBall_shearChart contDiff_const contDiff_fingerCentre contDiff_const
    contDiff_fingerScale (fun _ => by norm_num) fingerScale_pos (by norm_num)

theorem contDiff_cornerFingerChart : ContDiff ℝ ∞ cornerFingerChart :=
  contDiff_shearChart contDiff_const contDiff_fingerCentre contDiff_const contDiff_fingerScale _

theorem injective_cornerFingerChart : Function.Injective cornerFingerChart :=
  injective_shearChart (fun _ => by norm_num) fingerScale_pos (by norm_num)

/-- The chart of the finger maps the standard ball into itself. -/
theorem cornerFingerChart_image_subset : cornerFingerChart '' standardBall ⊆ standardBall := by
  refine shearChart_image_subset (fun _ => by norm_num) fingerScale_pos (by norm_num)
    (by norm_num) (fun z _ => by norm_num [abs_of_pos]) fun z _ => ?_
  rcases le_total z (-(3 / 2)) with hz | hz
  · have h0 := step_nonneg (-2) (-(3 / 2)) z
    have h1 := step_le_one (-2) (-(3 / 2)) z
    rw [step_of_le (by norm_num) (by linarith : z ≤ -(2 / 5)), abs_of_nonpos (by nlinarith)]
    nlinarith
  · have h1 := step_le_one (-(2 / 5)) (-(1 / 5)) z
    rw [step_of_ge (by norm_num) hz]
    norm_num
    linarith

/-- The flat strip of the chart of the finger is a piece of the western arm of the flat
cross. -/
theorem cornerFingerChart_flat (t s : ℝ) :
    cornerFingerChart !₂[t, s / 4, 0] = !₂[-(14 / 5) + t / 20, s / 4, 0] := by
  have h1 : step (-2) (-(3 / 2)) 0 = 1 := step_of_ge (by norm_num) (by norm_num)
  have h2 : step (-(2 / 5)) (-(1 / 5)) 0 = 1 := step_of_ge (by norm_num) (by norm_num)
  ext i
  fin_cases i
  · show -(14 / 5) + 1 / 20 * t = -(14 / 5) + t / 20
    ring
  · show -(14 / 5) * (1 - step (-2) (-(3 / 2)) (0 : ℝ)) +
      (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (0 : ℝ)) * (s / 4) = s / 4
    rw [h1, h2]
    ring
  · show 1 / 50 * (0 : ℝ) = 0
    ring

/-- The bottom of the finger: a thin flat strip at the height `-1/20` which runs eastwards
through the corner `(-14/5, -14/5)`. -/
theorem cornerFingerChart_cornerStrip_of_abs_le {τ : ℝ} (hτ : |τ| ≤ 3 / 2) (σ : ℝ) :
    cornerFingerChart (cornerStrip (τ, σ)) =
      !₂[-(14 / 5) + τ / 20, -(14 / 5) + σ / 320, -(1 / 20)] := by
  have h1 : step (-2) (-(3 / 2)) (-(5 / 2)) = 0 := step_of_le (by norm_num) (by norm_num)
  have h2 : step (-(2 / 5)) (-(1 / 5)) (-(5 / 2)) = 0 := step_of_le (by norm_num) (by norm_num)
  ext i
  fin_cases i
  · show -(14 / 5) + 1 / 20 * τ = -(14 / 5) + τ / 20
    ring
  · show -(14 / 5) * (1 - step (-2) (-(3 / 2)) (cornerDip τ)) +
      (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip τ)) * (σ / 4) =
        -(14 / 5) + σ / 320
    rw [cornerDip_of_abs_le hτ, h1, h2]
    ring
  · show 1 / 50 * cornerDip τ = -(1 / 20)
    rw [cornerDip_of_abs_le hτ]
    norm_num

/-! ### The chart of the sag -/

private theorem contDiff_sagCentre :
    ContDiff ℝ ∞ fun z : ℝ => 14 / 5 * (1 - step (-2) (-1) z) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_step _ _))

private theorem contDiff_sagScale :
    ContDiff ℝ ∞ fun z : ℝ => 1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z :=
  contDiff_const.add (contDiff_const.mul (contDiff_step _ _))

private theorem sagScale_pos (z : ℝ) : 0 < 1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z := by
  have := step_nonneg (-1) (-(1 / 2)) z
  linarith

private theorem sagShear_image_subset :
    shearChart (fun _ => -(14 / 5)) (fun z => 14 / 5 * (1 - step (-2) (-1) z))
      (fun _ => 1 / 20) (fun z => 1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z) (1 / 120) ''
        standardBall ⊆ standardBall := by
  refine shearChart_image_subset (fun _ => by norm_num) sagScale_pos (by norm_num)
    (by norm_num) (fun z _ => by norm_num [abs_of_pos]) fun z _ => ?_
  rcases le_total z (-1) with hz | hz
  · have h0 := step_nonneg (-2) (-1) z
    have h1 := step_le_one (-2) (-1) z
    rw [step_of_le (by norm_num) hz, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have h1 := step_le_one (-1) (-(1 / 2)) z
    rw [step_of_ge (by norm_num) hz]
    norm_num
    linarith

/-- The chart of the sag is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_cornerSagChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) cornerSagChart :=
  isOrientedBall_id.comp_quarterTurn.comp_euclidean
    (isOrientedBall_shearChart contDiff_const contDiff_sagCentre contDiff_const contDiff_sagScale
      (fun _ => by norm_num) sagScale_pos (by norm_num)) sagShear_image_subset

theorem contDiff_cornerSagChart : ContDiff ℝ ∞ cornerSagChart :=
  quarterTurn.contDiff.comp
    (contDiff_shearChart contDiff_const contDiff_sagCentre contDiff_const contDiff_sagScale _)

theorem injective_cornerSagChart : Function.Injective cornerSagChart := fun _ _ h =>
  injective_shearChart (fun _ => by norm_num) sagScale_pos (by norm_num) (quarterTurn.injective h)

/-- The chart of the sag maps the standard ball into itself. -/
theorem cornerSagChart_image_subset : cornerSagChart '' standardBall ⊆ standardBall := by
  rintro _ ⟨p, hp, rfl⟩
  exact quarterTurn_mem_standardBall (sagShear_image_subset ⟨p, hp, rfl⟩)

/-- The flat strip of the chart of the sag is a piece of the southern arm of the flat cross, run
through northwards. -/
theorem cornerSagChart_flat (t s : ℝ) :
    cornerSagChart !₂[t, s / 4, 0] = !₂[-(s / 4), -(14 / 5) + t / 20, 0] := by
  have h1 : step (-2) (-1) 0 = 1 := step_of_ge (by norm_num) (by norm_num)
  have h2 : step (-1) (-(1 / 2)) 0 = 1 := step_of_ge (by norm_num) (by norm_num)
  rw [cornerSagChart_eq]
  ext i
  fin_cases i
  · show -(14 / 5 * (1 - step (-2) (-1) (0 : ℝ)) +
      (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (0 : ℝ)) * (s / 4)) = -(s / 4)
    rw [h1, h2]
    ring
  · show -(14 / 5) + 1 / 20 * t = -(14 / 5) + t / 20
    ring
  · show 1 / 120 * (0 : ℝ) = 0
    ring

/-- The bottom of the sag: a thin flat strip at the height `-1/48` which runs northwards through
the corner `(-14/5, -14/5)`. -/
theorem cornerSagChart_cornerStrip_of_abs_le {τ : ℝ} (hτ : |τ| ≤ 3 / 2) (σ : ℝ) :
    cornerSagChart (cornerStrip (τ, σ)) =
      !₂[-(14 / 5) - σ / 320, -(14 / 5) + τ / 20, -(1 / 48)] := by
  have h1 : step (-2) (-1) (-(5 / 2)) = 0 := step_of_le (by norm_num) (by norm_num)
  have h2 : step (-1) (-(1 / 2)) (-(5 / 2)) = 0 := step_of_le (by norm_num) (by norm_num)
  rw [cornerSagChart_eq]
  ext i
  fin_cases i
  · show -(14 / 5 * (1 - step (-2) (-1) (cornerDip τ)) +
      (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip τ)) * (σ / 4)) = -(14 / 5) - σ / 320
    rw [cornerDip_of_abs_le hτ, h1, h2]
    ring
  · show -(14 / 5) + 1 / 20 * τ = -(14 / 5) + τ / 20
    ring
  · show 1 / 120 * cornerDip τ = -(1 / 48)
    rw [cornerDip_of_abs_le hτ]
    norm_num

/-! ### The chart of the new crossing -/

/-- The gap function vanishes over the band `|y| ≤ 1/2`. -/
theorem cornerGap_of_abs_one_le {p : EuclideanSpace ℝ (Fin 3)} (h : |p 1| ≤ 1 / 2) :
    cornerGap p = 0 := by
  have h1 := abs_le.1 h
  rw [cornerGap, Real.smoothTransition.zero_of_nonpos (x := 4 * (p 1 * p 1) - 1)
    (by nlinarith [h1.1, h1.2]), mul_zero]

/-- The gap function vanishes over the band `|x| ≤ 1/2`. -/
theorem cornerGap_of_abs_zero_le {p : EuclideanSpace ℝ (Fin 3)} (h : |p 0| ≤ 1 / 2) :
    cornerGap p = 0 := by
  have h1 := abs_le.1 h
  rw [cornerGap, Real.smoothTransition.zero_of_nonpos (x := 4 * (p 0 * p 0) - 1)
    (by nlinarith [h1.1, h1.2]), zero_mul]

/-- The upper band of the new crossing is a piece of the bottom of the sag. -/
theorem cornerCross_overStrip (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    cornerCross (overStrip (t, s)) =
      !₂[-(14 / 5) - s / 320, -(14 / 5) + t / 80, -(1 / 48)] := by
  have hg : cornerGap (overStrip (t, s)) = 0 := by
    apply cornerGap_of_abs_one_le
    show |s / 4| ≤ 1 / 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  ext i
  fin_cases i
  · simp [overStrip]
    ring
  · simp [overStrip]
  · show cornerHeight (overStrip (t, s)) = -(1 / 48)
    rw [cornerHeight, hg]
    simp [overStrip]

/-- The lower band of the new crossing is a piece of the bottom of the finger, run through
westwards. -/
theorem cornerCross_underStrip (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    cornerCross (underStrip (t, s)) =
      !₂[-(14 / 5) - t / 80, -(14 / 5) + s / 320, -(1 / 20)] := by
  have h4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hg : cornerGap (underStrip (t, s)) = 0 := by
    apply cornerGap_of_abs_zero_le
    show |s / 4| ≤ 1 / 2
    linarith
  have hpos : 0 < hill (s / 4) := hill_pos_iff.2 (by linarith)
  have ht := hill_nonneg t
  ext i
  fin_cases i
  · simp [underStrip]
  · simp [underStrip]
    ring
  · show cornerHeight (underStrip (t, s)) = -(1 / 20)
    rw [cornerHeight, hg]
    simp only [underStrip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, sub_neg_eq_add]
    rw [mul_div_assoc, div_self (by linarith)]
    norm_num

theorem cornerGap_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cornerGap p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cornerGap_le_one (p : EuclideanSpace ℝ (Fin 3)) : cornerGap p ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The denominator of the height map is at least `1/2`. -/
theorem half_le_cornerDenom (p : EuclideanSpace ℝ (Fin 3)) :
    1 / 2 ≤ hill (p 0) + hill (p 1) + 2 * cornerGap p := by
  have hg := cornerGap_nonneg p
  have h0 := hill_nonneg (p 0)
  have h1 := hill_nonneg (p 1)
  by_cases hu : p 0 * p 0 ≤ 1 / 2
  · have : 1 / 2 ≤ hill (p 0) := by
      rw [hill, ← Real.smoothTransition_half]
      exact Real.smoothTransition.monotone (by linarith)
    linarith
  by_cases hv : p 1 * p 1 ≤ 1 / 2
  · have : 1 / 2 ≤ hill (p 1) := by
      rw [hill, ← Real.smoothTransition_half]
      exact Real.smoothTransition.monotone (by linarith)
    linarith
  · have : cornerGap p = 1 := by
      rw [cornerGap, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    linarith

private theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  contDiff_euclidean.1 contDiff_id i

theorem contDiff_cornerGap : ContDiff ℝ ∞ cornerGap := by
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (h0.mul h0)).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (h1.mul h1)).sub contDiff_const))

theorem contDiff_cornerHeight : ContDiff ℝ ∞ cornerHeight := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => hill (p 0) :=
    contDiff_hill.comp (contDiff_coord 0)
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => hill (p 1) :=
    contDiff_hill.comp (contDiff_coord 1)
  have hg := contDiff_cornerGap
  exact contDiff_const.sub ((contDiff_const.mul ((h0.sub (contDiff_coord 2)).add hg)).div
    ((h0.add h1).add (contDiff_const.mul hg)) fun p => by
      have := half_le_cornerDenom p
      linarith)

/-- The height map of the chart of the new crossing increases along the third axis. -/
theorem fderiv_cornerHeight_single (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ cornerHeight p (EuclideanSpace.single 2 1) =
      (1 / 20 - 1 / 48) / (hill (p 0) + hill (p 1) + 2 * cornerGap p) := by
  have hD := half_le_cornerDenom p
  have hd : DifferentiableAt ℝ cornerHeight p := contDiff_cornerHeight.differentiable (by simp) p
  have hline : HasDerivAt (fun t : ℝ => p + t • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).const_add p
  have hcomp : HasDerivAt (fun t : ℝ => cornerHeight (p + t • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)))) (fderiv ℝ cornerHeight p (EuclideanSpace.single 2 1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hfun : (fun t : ℝ => cornerHeight (p + t • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)))) = fun t => cornerHeight p +
        (1 / 20 - 1 / 48) / (hill (p 0) + hill (p 1) + 2 * cornerGap p) * t := by
    funext t
    have e0 : (p + t • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0 = p 0 := by
      simp
    have e1 : (p + t • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 1 = p 1 := by
      simp
    have e2 : (p + t • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 2 =
        p 2 + t := by
      simp
    have eg : cornerGap (p + t • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
        cornerGap p := by
      rw [cornerGap, cornerGap, e0, e1]
    rw [cornerHeight, cornerHeight, eg, e0, e1, e2]
    field_simp
    ring
  rw [hfun] at hcomp
  have h2 : HasDerivAt (fun t : ℝ => cornerHeight p +
      (1 / 20 - 1 / 48) / (hill (p 0) + hill (p 1) + 2 * cornerGap p) * t)
      ((1 / 20 - 1 / 48) / (hill (p 0) + hill (p 1) + 2 * cornerGap p)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      ((1 / 20 - 1 / 48) / (hill (p 0) + hill (p 1) + 2 * cornerGap p))).const_add (cornerHeight p)
  exact hcomp.unique h2

/-- The chart of the new crossing is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_cornerCross :
    IsOrientedBall (Manifold.Orientation.euclidean 3) cornerCross := by
  have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((-(14 / 5) - q.2 / 80, -(14 / 5) + q.1 / 80) : ℝ × ℝ) :=
    (contDiff_const.sub (contDiff_snd.div_const 80)).prodMk
      (contDiff_const.add (contDiff_fst.div_const 80))
  have hder : ∀ q : ℝ × ℝ, HasFDerivAt
      (fun q : ℝ × ℝ => ((-(14 / 5) - q.2 / 80, -(14 / 5) + q.1 / 80) : ℝ × ℝ))
      (((-(1 / 80 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 / 80 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    intro q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => -(14 / 5) - q.2 / 80)
        ((-(1 / 80 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul
        (-(1 / 80 : ℝ))).const_add (-(14 / 5 : ℝ))
      have e : (fun q : ℝ × ℝ => -(14 / 5) - q.2 / 80) =
          fun q : ℝ × ℝ => -(14 / 5 : ℝ) + -(1 / 80 : ℝ) * q.2 := by
        funext q
        ring
      rw [e]
      exact h
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => -(14 / 5) + q.1 / 80)
        ((1 / 80 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul
        (1 / 80 : ℝ)).const_add (-(14 / 5 : ℝ))
      have e : (fun q : ℝ × ℝ => -(14 / 5) + q.1 / 80) =
          fun q : ℝ × ℝ => -(14 / 5 : ℝ) + (1 / 80 : ℝ) * q.1 := by
        funext q
        ring
      rw [e]
      exact h
    exact h1.prodMk h2
  refine (isOrientedBall_triangular hR contDiff_cornerHeight (fun q q' h => ?_) (fun q => ?_)
    fun p => ?_).1
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rw [(hder q).fderiv]
    simp
  · rw [fderiv_cornerHeight_single]
    have := half_le_cornerDenom p
    exact div_pos (by norm_num) (by linarith)

/-- The chart of the new crossing maps the standard ball into itself. -/
theorem cornerCross_image_subset : cornerCross '' standardBall ⊆ standardBall := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  have a0 := hill_nonneg (p 0)
  have a1 := hill_le_one (p 0)
  have g0 := cornerGap_nonneg p
  have g1 := cornerGap_le_one p
  have hD := half_le_cornerDenom p
  have hDpos : 0 < hill (p 0) + hill (p 1) + 2 * cornerGap p := by linarith
  refine Skein.StripSlide.vec_mem_standardBall ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · rw [abs_le]
    constructor <;> linarith [h0.1, h0.2]
  · have hq : |(hill (p 0) - p 2 + cornerGap p) / (hill (p 0) + hill (p 1) + 2 * cornerGap p)| ≤
        10 := by
      rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos, abs_le]
      constructor <;> nlinarith [h2.1, h2.2]
    have hq' := abs_le.1 hq
    show |cornerHeight p| ≤ 3
    rw [cornerHeight, mul_div_assoc, abs_le]
    constructor <;> nlinarith [hq'.1, hq'.2]

end Skein.KCF
