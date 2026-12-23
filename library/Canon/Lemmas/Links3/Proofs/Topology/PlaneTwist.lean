import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Twist
import Canon.Published3.Topology.PlaneTwist

/-!
# Twists of the plane

The twist `Canon.PlaneMotion.twist c a b b' d n` turns the annulus of the squared radii from `b` to
`b'` about `c` by `n` full turns and fixes the points inside the squared radius `a` and beyond `d`.
It is the ambient isotopy `Published3.planeTwist` whose speed is `n` on `[b, b']` and zero outside
`[a, d]`, run through between the times `0` and `1` only.

## Main results

* `Published3.Links.PlaneTwist.twist_eq`: the stages of the two motions and their inverses agree.
* `Published3.Links.PlaneTwist.twist_one_eq`: the two motions have the same end.
-/

noncomputable section

open scoped Manifold ContDiff
open Real (smoothTransition)

namespace Published3.Links.PlaneTwist

/-- The speeds of the twist: `n` times the smooth cut-off that is one on `[b, b']` and zero outside
`[a, d]`. -/
theorem contDiff_speed (a b b' d : ℝ) (n : ℤ) :
    ContDiff ℝ ∞ fun s => n * Canon.smoothCutOff a b b' d s :=
  contDiff_const.mul Canon.contDiff_smoothCutOff

/-- The twist is at each time `z` the stage of the official twist at the time `smoothTransition z`,
which rests at `0` up to the time `0` and at `1` from the time `1` on. -/
theorem twist_eq (c : ℂ) (a b b' d : ℝ) (n : ℤ) (z : ℝ) :
    (Canon.PlaneMotion.twist c a b b' d n).toFun z =
        (planeTwist c _ (contDiff_speed a b b' d n)).stage (smoothTransition z) ∧
      (Canon.PlaneMotion.twist c a b b' d n).invFun z =
        ((planeTwist c _ (contDiff_speed a b b' d n)).stage (smoothTransition z)).symm := by
  have h (t : ℝ) (v : ℂ) : Canon.PlaneMotion.turn c a b b' d (n * t) v = c + Complex.exp
      ((2 * Real.pi * t * (n * Canon.smoothCutOff a b b' d (‖v - c‖ ^ 2)) : ℝ) * Complex.I) *
        (v - c) := by
    rw [Canon.PlaneMotion.turn, mul_comm (n : ℝ) t, ← mul_assoc, mul_assoc _ (n : ℝ)]
  refine ⟨funext (h _), funext fun v => Eq.trans ?_ (h (-smoothTransition z) v)⟩
  rw [mul_neg]
  rfl

/-- The two motions have the same end. -/
theorem twist_one_eq (c : ℂ) (a b b' d : ℝ) (n : ℤ) :
    (Canon.PlaneMotion.twist c a b b' d n).toFun 1 =
      (planeTwist c _ (contDiff_speed a b b' d n)).stage 1 := by
  rw [(twist_eq c a b b' d n 1).1, smoothTransition.one]

end Published3.Links.PlaneTwist
