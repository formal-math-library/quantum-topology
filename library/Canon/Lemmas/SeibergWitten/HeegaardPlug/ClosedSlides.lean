/-
The two slides of the closed way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide

/-!
# The slides of the closed way

In the middle of a neck the line of a still field slides to the other side of the axis. Then the
handle is turned once. At last the line slides to the line of the next still field.

## Main definitions

* `SeibergWitten.HeegaardPlug.outSlide`: the first slide.
* `SeibergWitten.HeegaardPlug.backSlide`: the second slide.
-/

open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- This function goes from zero to one in the middle of a neck of the length `d`. -/
def neckStep (d t : ℝ) : ℝ := Real.smoothTransition (5 * t / d - 2)

/-- A line that moves by this distance is on the other side of the axis in the middle of a neck of
the length `d`. -/
def sideStep (w d t : ℝ) : ℝ :=
  w / 2 * (Real.smoothTransition (5 * t / d - 1) * Real.smoothTransition (4 - 5 * t / d))

theorem contDiff_neckStep (d : ℝ) : ContDiff ℝ ∞ (neckStep d) :=
  Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const d).sub
    contDiff_const)

theorem contDiff_sideStep (w d : ℝ) : ContDiff ℝ ∞ (sideStep w d) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const d).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const d))))

/-- This function is zero near the line of the point `x`, and one on the other side of the axis. -/
def sideFactor (w d x : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.cos (2 * π * (p.1 - neckCurve d x p.2) / w))

/-- **The first slide.** In the middle of the neck the line of the point `x` slides to the other
side of the axis. The metric is that of the neck near the line at the beginning, and that of a
turned neck near the line at the end. -/
def outSlide (w d x : ℝ) : Slide where
  curve p := neckCurve d x p.2 + Real.smoothTransition p.1 * sideStep w d p.2
  shear p := sideFactor w d x p * -(w * deriv (neckStep d) p.2)
  width p := √(1 + sideFactor w d x p * (1 - sideFactor w d x p) *
    (-(w * deriv (neckStep d) p.2)) ^ 2)
  first := d / 5
  last := 4 * d / 5

/-- **The second slide.** The line at the end of the first slide has been turned with the handle. It
slides to the line of the point `x - w`. The metric is that of the neck. -/
def backSlide (w d x : ℝ) : Slide where
  curve p :=
    let c := neckCurve d x p.2 + sideStep w d p.2 + w * (1 - neckStep d p.2)
    c + Real.smoothTransition p.1 * (neckCurve d (x - w) p.2 + w - c)
  shear _ := 0
  width _ := 1
  first := 1
  last := d - 1

end SeibergWitten.HeegaardPlug
