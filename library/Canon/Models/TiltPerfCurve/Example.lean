/-
Two points of the open unit disc over `𝔽₂[X]` with different images in the curve over `ℚ₂`.
-/
import Canon.Models.TiltPerfPoint

/-!
# The map from the disc to the curve is not constant

Over `𝔽₂[X]` the point `t = 0` of the disc goes to a point of the curve over `ℚ₂` at which `2`
vanishes, while `2` does not vanish at the image of the point `t = X`.
-/

namespace Canon.Models.TiltPerfCurve

open TiltPerfPoint

/-- The point `t = 0` of the disc and the point `t = X` have different images in the curve. -/
theorem toY_constPoint_ne_toY_diagPoint :
    toY (k₀ := ZMod 2) constPoint ≠ toY (k₀ := ZMod 2) diagPoint := fun h => by
  have h1 := (toY_uniformizer_vle_zero_iff (k₀ := ZMod 2) constPoint).2 constPoint_vle_X_zero
  rw [h, toY_uniformizer_vle_zero_iff] at h1
  exact diagPoint_not_vle_X_zero h1

end Canon.Models.TiltPerfCurve
