import Canon.Lemmas.Port.Notions.Knot.KnotType
import Canon.Lemmas.Port.Notions.Knot.Unknot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The round unknot

The standard unknot in coordinates, with the two parameters at which it meets the
plane `x = 0`.
-/

noncomputable section

open Real Set

namespace Port.Knot

lemma unknot_curve (t : ℝ) : unknot.curve t = !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
  ext j; fin_cases j <;> simp [unknot, Knot.curve, Link.unlink, Link.unitCircleAt]

/-- The round unknot pushed three units along the first axis, off the plane `x = 0`. -/
def shiftedCircle : Knot :=
  ofCurve ((Link.unlink 2).curve (1 : Fin 2)) ((Link.unlink 2).smooth _)
    ((Link.unlink 2).periodic _) ((Link.unlink 2).deriv_ne_zero _)
    (fun s t h => by
      obtain ⟨-, k, hk⟩ := (Link.unlink 2).eq_imp (1 : Fin 2) (1 : Fin 2) s t h
      rw [hk]; simp)

end Port.Knot

end
