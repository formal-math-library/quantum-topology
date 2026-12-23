/-
The three cells which undo the swap of the corner model of the finger move.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel
import Canon.Lemmas.Skein.DiscArc.Cutoff

/-!
# The three cells which undo the swap of the corner model

The corner model of the finger move (`Skein.KCF.cornerTangle`) has a new crossing under a corner
of the standard ball.  Its smoothing `Skein.KCF.cornerSmoothing inftySmoothing` consists of two
bands: the first runs from the western end of the ball to its eastern end, through the western
half of the finger, the corner, the northern half of the sag and the arc of the `0`-smoothing
which joins the southern arm to the eastern arm; the second runs from the southern end to the
northern end, through the southern half of the sag, the corner, the eastern half of the finger
and the other arc.  Near the corner the first band passes above the second.

This picture is obtained from the standard crossing by three moves of one band inside a cell:

1. the upper band of the crossing is lifted to an *arch* over the whole square `|x| ≤ 14/5`;
2. under the arch, the lower band of the crossing is moved to the second band;
3. the arch is lowered to the first band, above a floor which separates the two bands.

Each of the three cells is a slab: the points over the square whose height lies between a floor
and a ceiling, in the coordinates `Skein.KCF.triangularChart R (Skein.KCF.betweenHeight f g)`,
where the map `R` of the plane only rescales the direction of the moving band.  This file
contains the definitions of the three cells and of the bands which are not part of the corner
model; the facts on them are proved in the files which use them.

## Main definitions

* `Skein.KCF.unswapLength`: the rescaling of the direction of the moving band, and
  `Skein.KCF.unswapClock`: the parameter of the two bands of the smoothing as a function of the
  parameter of the cell.
* `Skein.KCF.unswapAxisPlan`, `Skein.KCF.unswapTurnPlan`: the maps of the plane of the cells of
  the first and third move, and of the second move.
* `Skein.KCF.unswapArch`, `Skein.KCF.unswapArchStrip`: the profile of the arch and the arch.
* `Skein.KCF.unswapOverStrip`, `Skein.KCF.unswapUnderStrip`: the two bands of the standard
  crossing in the parameters of the cells.
* `Skein.KCF.unswapHeightOne`, `Skein.KCF.unswapHeightTwo`, `Skein.KCF.unswapHeightThree`: the
  height maps of the three cells, between the floors `Skein.KCF.unswapFloorOne`, the constant
  `-2` and `Skein.KCF.unswapSep`, and the ceilings `Skein.KCF.unswapCeilOne`,
  `Skein.KCF.unswapCeilTwo` and `Skein.KCF.unswapCeilThree`.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam
open Skein.DiscArc (plateau contDiff_plateau)

noncomputable section

namespace Skein.KCF

/-! ### The direction of the moving band -/

/-- The rescaling of the direction of the moving band in the three cells: a smooth increasing
function with `unswapLength t = -3 + (t + 3) / 10` for `t ≤ -2` and
`unswapLength t = 3 - (3 - t) / 10` for `2 ≤ t`, so that the two ends `2 ≤ |t| ≤ 3` of a cell lie
over the two ends `29/10 ≤ |x| ≤ 3` of the square. -/
def unswapLength (t : ℝ) : ℝ :=
  t / 10 + 27 / 10 * (2 * step (-2) 2 t - 1)

/-- The parameter of the two bands of the smoothing of the corner model as a function of the
parameter of the cell: a smooth increasing function with `unswapClock t = 8 * t + 33 / 4` for
`t ≤ -2` and `unswapClock t = 8 * t + 1599 / 4` for `2 ≤ t`. -/
def unswapClock (t : ℝ) : ℝ :=
  8 * t + 33 / 4 + 783 / 2 * step (-2) 2 t

/-- The map of the plane of the cells of the first and of the third move: the first coordinate
is rescaled by `unswapLength`. -/
def unswapAxisPlan (q : ℝ × ℝ) : ℝ × ℝ :=
  (unswapLength q.1, q.2)

/-- The map of the plane of the cell of the second move: the first coordinate is rescaled by
`unswapLength`, and the plane is turned by a quarter turn, so that the first coordinate runs
northwards. -/
def unswapTurnPlan (q : ℝ × ℝ) : ℝ × ℝ :=
  (-q.2, unswapLength q.1)

/-! ### The arch and the two bands of the crossing -/

/-- The profile of the arch: `1` for `|x| ≤ 14/5` and `0` for `29/10 ≤ |x|`. -/
def unswapArch (x : ℝ) : ℝ :=
  plateau (-(29 / 10)) (-(14 / 5)) (14 / 5) (29 / 10) x

/-- The arch: the band of half-width `1/4` along the first axis at the height `unswapArch x`,
in the parameters of the cells of the first and of the third move. -/
def unswapArchStrip (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[unswapLength q.1, q.2 / 4, unswapArch (unswapLength q.1)]

/-- The upper band of the standard crossing in the parameters of the cell of the first move. -/
def unswapOverStrip (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  overStrip (unswapLength q.1, q.2)

/-- The lower band of the standard crossing in the parameters of the cell of the second move;
the parameter across the band is reversed, since the first coordinate of the cell runs
northwards. -/
def unswapUnderStrip (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  underStrip (unswapLength q.1, -q.2)

/-! ### The cell of the first move -/

/-- The floor of the cell of the first move.  It lies below the upper band of the standard
crossing and above the lower band. -/
def unswapFloorOne (q : ℝ × ℝ) : ℝ :=
  (hill q.1 - hill q.2) / 2 - 1 / 8

/-- The ceiling of the cell of the first move.  It lies above the arch. -/
def unswapCeilOne (q : ℝ × ℝ) : ℝ :=
  hill q.2 / 2 + 1 / 8 + hill q.1 + unswapArch q.1

/-- The height map of the cell of the first move. -/
def unswapHeightOne : EuclideanSpace ℝ (Fin 3) → ℝ :=
  betweenHeight (unswapFloorOne ∘ unswapAxisPlan) (unswapCeilOne ∘ unswapAxisPlan)

/-! ### The cell of the second move -/

/-- The ceiling of the cell of the second move, whose floor is the constant `-2`.  It is `2` for
`1/2 ≤ |y|`.  For `|y| ≤ 1/4`, under the arch, it is half the height of the arch where
`|x| ≤ 11/4`, it is `-1/100` where `29/10 ≤ |x|`, and it is below the arch everywhere. -/
def unswapCeilTwo (q : ℝ × ℝ) : ℝ :=
  2 * (1 - plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2) +
    plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2 *
      (unswapArch q.1 / 2 - 1 / 100 * (1 - plateau (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) q.1))

/-- The height map of the cell of the second move. -/
def unswapHeightTwo : EuclideanSpace ℝ (Fin 3) → ℝ :=
  betweenHeight ((fun _ => -2) ∘ unswapTurnPlan) (unswapCeilTwo ∘ unswapTurnPlan)

/-! ### The cell of the third move -/

/-- The first weight of the separating floor: `1` at the points with `x ≤ -279/100` and
`y - x ≥ 1/160`, west of the corner `(-14/5, -14/5)` and north-west of the diagonal through it,
where only the first band of the smoothing passes; `0` at the points with `-11/4 ≤ x` and at the
points with `y - x ≤ -1/160`. -/
def unswapWest (q : ℝ × ℝ) : ℝ :=
  (1 - step (1 / 100) (1 / 20) (q.1 + 14 / 5)) * step (-(1 / 160)) (1 / 160) (q.2 - q.1)

/-- The second weight of the separating floor: `0` south of the line `y = -279/100`, and north
of the line `y = -66/25` at the points with `y - x ≥ -1/20`, where only the second band of the
smoothing passes; `1` at the points with `-273/100 ≤ y ≤ -27/10`, where the second leg of the
sag passes over the second leg of the finger, and at the points with `-273/100 ≤ y` and
`y - x ≤ -1/2`. -/
def unswapSouth (q : ℝ × ℝ) : ℝ :=
  step (1 / 100) (7 / 100) (q.2 + 14 / 5) *
    (1 - step (1 / 10) (4 / 25) (q.2 + 14 / 5) * step (-(1 / 2)) (-(1 / 20)) (q.2 - q.1))

/-- The floor of the cell of the third move.  It separates the two bands of the smoothing of the
corner model: it is `1/100` where only the second band passes, `-1/10` where the first weight is
`1`, and `-57/2000`, between the two legs, where the first weight is `0` and the second weight
is `1`. -/
def unswapSep (q : ℝ × ℝ) : ℝ :=
  1 / 100 - 11 / 100 * (unswapWest q + (1 - unswapWest q) * (7 / 20 * unswapSouth q))

/-- The ceiling of the cell of the third move.  It lies above the arch. -/
def unswapCeilThree (q : ℝ × ℝ) : ℝ :=
  -unswapSep q + 3 / 2 * unswapArch q.1 +
    (1 - plateau (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) q.2)

/-- The height map of the cell of the third move. -/
def unswapHeightThree : EuclideanSpace ℝ (Fin 3) → ℝ :=
  betweenHeight (unswapSep ∘ unswapAxisPlan) (unswapCeilThree ∘ unswapAxisPlan)

/-! ### First facts -/

/-- For `t ≤ -2` the rescaling `unswapLength` is the affine function `-3 + (t + 3) / 10`. -/
theorem unswapLength_of_le {t : ℝ} (ht : t ≤ -2) : unswapLength t = -3 + (t + 3) / 10 := by
  rw [unswapLength, step_of_le (by norm_num) ht]
  ring

/-- For `2 ≤ t` the rescaling `unswapLength` is the affine function `3 - (3 - t) / 10`. -/
theorem unswapLength_of_ge {t : ℝ} (ht : 2 ≤ t) : unswapLength t = 3 - (3 - t) / 10 := by
  rw [unswapLength, step_of_ge (by norm_num) ht]
  ring

/-- For `t ≤ -2` the clock `unswapClock` is the affine function `8 * t + 33 / 4`. -/
theorem unswapClock_of_le {t : ℝ} (ht : t ≤ -2) : unswapClock t = 8 * t + 33 / 4 := by
  rw [unswapClock, step_of_le (by norm_num) ht]
  ring

/-- For `2 ≤ t` the clock `unswapClock` is the affine function `8 * t + 1599 / 4`. -/
theorem unswapClock_of_ge {t : ℝ} (ht : 2 ≤ t) : unswapClock t = 8 * t + 1599 / 4 := by
  rw [unswapClock, step_of_ge (by norm_num) ht]
  ring

/-- The rescaling `unswapLength` is smooth. -/
theorem contDiff_unswapLength : ContDiff ℝ ∞ unswapLength := by
  unfold unswapLength
  have := contDiff_step (-2) 2
  fun_prop

/-- The clock `unswapClock` is smooth. -/
theorem contDiff_unswapClock : ContDiff ℝ ∞ unswapClock := by
  unfold unswapClock
  have := contDiff_step (-2) 2
  fun_prop

/-- The profile `unswapArch` of the arch is smooth. -/
theorem contDiff_unswapArch : ContDiff ℝ ∞ unswapArch :=
  contDiff_plateau _ _ _ _

/-! ### The rescaling and the clock are increasing -/

/-- The derivative of `unswapLength` at `t` is `1/10 + 27/10 * (2 * deriv (step (-2) 2) t)`. -/
theorem hasDerivAt_unswapLength (t : ℝ) :
    HasDerivAt unswapLength (1 / 10 + 27 / 10 * (2 * deriv (step (-2) 2) t)) t := by
  have h := hasDerivAt_step (-2) 2 t
  have h1 : HasDerivAt (fun t : ℝ => t / 10) (1 / 10) t := by
    simpa using (hasDerivAt_id t).div_const 10
  exact h1.add (((h.const_mul 2).sub_const 1).const_mul (27 / 10))

/-- The derivative of the rescaling `unswapLength` is at least `1/10` everywhere. -/
theorem deriv_unswapLength_ge (t : ℝ) : 1 / 10 ≤ deriv unswapLength t := by
  rw [(hasDerivAt_unswapLength t).deriv]
  have := deriv_step_nonneg (show (-2 : ℝ) < 2 by norm_num) t
  linarith

/-- The rescaling `unswapLength` is strictly increasing. -/
theorem strictMono_unswapLength : StrictMono unswapLength := by
  intro t t' h
  have := monotone_step (show (-2 : ℝ) < 2 by norm_num) h.le
  simp only [unswapLength]
  linarith

/-- The rescaling `unswapLength` fixes `-3`. -/
theorem unswapLength_neg_three : unswapLength (-3) = -3 := by
  rw [unswapLength_of_le (by norm_num)]
  norm_num

/-- The rescaling `unswapLength` fixes `3`. -/
theorem unswapLength_three : unswapLength 3 = 3 := by
  rw [unswapLength_of_ge (by norm_num)]
  norm_num

/-- The rescaling `unswapLength` maps the interval `[-3, 3]` onto itself. -/
theorem unswapLength_image : unswapLength '' Icc (-3 : ℝ) 3 = Icc (-3 : ℝ) 3 := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := strictMono_unswapLength.monotone ht.1
    have h2 := strictMono_unswapLength.monotone ht.2
    rw [unswapLength_neg_three] at h1
    rw [unswapLength_three] at h2
    exact ⟨h1, h2⟩
  · have h := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num)
      contDiff_unswapLength.continuous.continuousOn
    rwa [unswapLength_neg_three, unswapLength_three] at h

/-- The square of a cell lies over the square `|x| ≤ 3`. -/
theorem abs_unswapLength_le_three_iff {t : ℝ} : |unswapLength t| ≤ 3 ↔ |t| ≤ 3 := by
  rw [abs_le, abs_le]
  nth_rewrite 1 [← unswapLength_neg_three]
  nth_rewrite 2 [← unswapLength_three]
  rw [strictMono_unswapLength.le_iff_le, strictMono_unswapLength.le_iff_le]

/-- The two ends `2 ≤ |t|` of a cell lie over the two ends `29/10 ≤ |x|`. -/
theorem le_abs_unswapLength_iff {t : ℝ} : 29 / 10 ≤ |unswapLength t| ↔ 2 ≤ |t| := by
  have h1 : unswapLength (-2) = -(29 / 10) := by
    rw [unswapLength_of_le le_rfl]
    norm_num
  have h2 : unswapLength 2 = 29 / 10 := by
    rw [unswapLength_of_ge le_rfl]
    norm_num
  rw [le_abs', le_abs', ← h1, ← h2, strictMono_unswapLength.le_iff_le,
    strictMono_unswapLength.le_iff_le]

/-- The derivative of `unswapClock` at `t` is `8 + 783/2 * deriv (step (-2) 2) t`. -/
theorem hasDerivAt_unswapClock (t : ℝ) :
    HasDerivAt unswapClock (8 + 783 / 2 * deriv (step (-2) 2) t) t := by
  have h := hasDerivAt_step (-2) 2 t
  have h1 : HasDerivAt (fun t : ℝ => 8 * t + 33 / 4) 8 t := by
    simpa using ((hasDerivAt_id t).const_mul 8).add_const (33 / 4)
  exact h1.add (h.const_mul (783 / 2))

/-- The derivative of the clock `unswapClock` is at least `8` everywhere. -/
theorem deriv_unswapClock_ge (t : ℝ) : 8 ≤ deriv unswapClock t := by
  rw [(hasDerivAt_unswapClock t).deriv]
  have := deriv_step_nonneg (show (-2 : ℝ) < 2 by norm_num) t
  linarith

/-- The clock `unswapClock` is strictly increasing. -/
theorem strictMono_unswapClock : StrictMono unswapClock := by
  intro t t' h
  have := monotone_step (show (-2 : ℝ) < 2 by norm_num) h.le
  simp only [unswapClock]
  linarith

/-- The clock `unswapClock` maps the interval `[-3, 3]` onto the interval `[-63/4, 1695/4]`. -/
theorem unswapClock_image :
    unswapClock '' Icc (-3 : ℝ) 3 = Icc (-(63 / 4) : ℝ) (1695 / 4) := by
  have h1 : unswapClock (-3) = -(63 / 4) := by
    rw [unswapClock_of_le (by norm_num)]
    norm_num
  have h2 : unswapClock 3 = 1695 / 4 := by
    rw [unswapClock_of_ge (by norm_num)]
    norm_num
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have h3 := strictMono_unswapClock.monotone ht.1
    have h4 := strictMono_unswapClock.monotone ht.2
    rw [h1] at h3
    rw [h2] at h4
    exact ⟨h3, h4⟩
  · have h := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num)
      contDiff_unswapClock.continuous.continuousOn
    rwa [h1, h2] at h

/-- A band in the clock of a cell has the same image as in its own parameter. -/
theorem image_comp_unswapClock {E : Type*} (σ : ℝ × ℝ → E) :
    (fun q : ℝ × ℝ => σ (unswapClock q.1, q.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      σ '' (Icc (-(63 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨(unswapClock q.1, q.2), ⟨unswapClock_image ▸ mem_image_of_mem _ hq1, hq2⟩, rfl⟩
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [← unswapClock_image] at hq1
    obtain ⟨t, ht, hteq⟩ := hq1
    exact ⟨(t, q.2), ⟨ht, hq2⟩, by simp [hteq]⟩

end Skein.KCF
