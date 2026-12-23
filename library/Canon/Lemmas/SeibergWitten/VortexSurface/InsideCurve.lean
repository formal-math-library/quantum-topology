/-
Curves in narrow tubes over an open set.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Curves over an open set

If the frames of a three-manifold change, but not over an open set that contains the zeros of a
static curve, then the curve in a narrow tube over this set is a curve in the other frames, too.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.inside`: the curve over an open set.
-/

open Set

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The curve `X` over the open set `U`, in the tube of radius `d`. -/
def WideCurve.inside {Y : Type*} {g : ℕ} (U : Set Y) (d : ℝ) (X : WideCurve Y g) : WideCurve Y g :=
  { X with
    Ω := X.Ω ∩ univ ×ˢ U
    d := d
    w := fun t y => X.w t y * tubeCutoff X.σ d t y }

end SeibergWitten.VortexSurface
