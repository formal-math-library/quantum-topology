import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reading
import Canon.Published3.SeibergWitten.GaugeAction

/-!
# Gauge transformations on flat space

The proofs write the gauge action of a map to the circle on the configurations of flat space once
more, in coordinates. It is the official action for the standard frame and its first vector field.

## Main result

* `Published3.Links.GaugedFlat.gaugedFlat_eq_gaugeAction`
-/

open Manifold SeibergWitten SeibergWitten.Cylinder
open scoped Quaternion

namespace Published3.Links.GaugedFlat

/-- **The gauge action on flat space** is the official one in the standard frame. -/
theorem gaugedFlat_eq_gaugeAction (z : (Fin 3 → ℝ) → ℂ)
    (f : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) :
    gaugedFlat z f =
      Published3.SeibergWitten.gaugeAction isLocalFrameOn_stdFrame (stdFrame 0) z f := by
  funext y
  simp only [gaugedFlat, Published3.SeibergWitten.gaugeAction, direction_stdFrame,
    frameDeriv_stdFrame_apply]

end Published3.Links.GaugedFlat
