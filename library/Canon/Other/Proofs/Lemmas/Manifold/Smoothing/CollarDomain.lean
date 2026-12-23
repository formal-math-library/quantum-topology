import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# The domain of the collar coordinates

The collars of bands about circles are taken over the product of the annulus of radii `1/2` and
`3/2` with the levels strictly between `-1` and `1`.

## Main definitions

* `Canon.Smoothing.collarDomain`
-/

noncomputable section

open Set

namespace Canon.Smoothing

/-- The domain of the collar coordinates: directions and levels. -/
def collarDomain : Set (ℂ × ℝ) :=
  {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2} ×ˢ Ioo (-1) 1

theorem isOpen_collarDomain : IsOpen collarDomain :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).prod isOpen_Ioo

end Canon.Smoothing

end
