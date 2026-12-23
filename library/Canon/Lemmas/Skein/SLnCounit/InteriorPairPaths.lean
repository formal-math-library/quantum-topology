/-
The squashed and twisted legs of a sink next to a source, in the plane.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorChart

/-!
# The legs of a sink next to a source

The legs of the sink at `(-1/2, 0)` and of the source at `(1/2, 0)` of the changed picture run,
towards their vertices, in the end along the rays that leave the base of a coupon: the `i`-th
leg on the left in the direction of the slope of `i.rev`, the one on the right in that of `i`.
At the size `e` they are cut at the time `2 e`, on the bases of the squares of the coupons.

## Main definitions

* `Skein.SLnCounit.pairPath`: the legs.
* `Skein.SLnCounit.pairTime`: the parameters between the bottom of the bent cube and the bases.

## Main results

* `Skein.SLnCounit.pairPath_ray`: near its vertex a leg is a ray.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable (n : ℕ)

/-- The centre of a vertex, `true` for the source on the right. -/
def pairCentre (right : Bool) : ℝ × ℝ :=
  (if right then 1 / 2 else -1 / 2, 0)

/-- The point with the first coordinate `b` before twisting of the `i`-th leg on one side. -/
def pairPath (right : Bool) (i : Fin n) (b : ℝ) : ℝ × ℝ :=
  twistPlane 1 (b, stretch n b *
    (WebPicture.strandPos n i * WebPicture.fan (if right then b - 1 / 2 else -1 / 2 - b)))

/-- The first coordinate of a cut leg at the parameter `s`, increasing in `s`. -/
def pairTime (right : Bool) (i : Fin n) (e s : ℝ) : ℝ :=
  if right then (1 - s) * (1 / 2 + 2 * e) + s * (5 / 2 + farPos n i)
  else (1 - s) * -(5 / 2 + farPos n i) + s * (-1 / 2 - 2 * e)

/-- The number, among those of the rays, of a leg. -/
def pairIndex (right : Bool) (i : Fin n) : Fin n :=
  if right then i else i.rev

/-- The slope of the opposite leg. -/
theorem spiderSlope_rev (i : Fin n) : spiderSlope n i.rev = -spiderSlope n i := by
  have h : ((i.rev : ℕ) : ℝ) = n - 1 - (i : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub i.isLt]
    push_cast
    ring
  simp only [spiderSlope, h]
  field_simp
  ring

/-- **Near its vertex a leg is the ray of its slope.** -/
theorem pairPath_ray (right : Bool) (i : Fin n) {u : ℝ} (h : 2 * u ^ 2 ≤ twistScale) :
    pairPath n right i (if right then 1 / 2 + u else -1 / 2 - u) =
      ((pairCentre right).1 + spiderSlope n (pairIndex n right i) / 2 * u, -u) := by
  cases right
  · have e := pictureMap_sink_ray n i (t := -1 / 2 - u)
      (by rwa [show (-1 / 2 - u + 1 / 2) ^ 2 = u ^ 2 by ring])
    have h0 := congrArg (fun p => p 0) e
    have h1 := congrArg (fun p => p 1) e
    simp [turnLift] at h0 h1
    simp only [pairPath, pairCentre, pairIndex, Bool.false_eq_true, if_false, spiderSlope_rev,
      sub_sub_cancel]
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith
  · have e := pictureMap_source_ray n i (t := 1 / 2 + u)
      (by rwa [show (1 / 2 + u - 1 / 2) ^ 2 = u ^ 2 by ring])
    have h0 := congrArg (fun p => p 0) e
    have h1 := congrArg (fun p => p 1) e
    simp [turnLift] at h0 h1
    simp only [pairPath, pairCentre, pairIndex, if_true, add_sub_cancel_left]
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith

end Skein.SLnCounit

end
