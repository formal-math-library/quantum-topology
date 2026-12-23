/-
Lifts, to the angular cover of a line in space, of maps that fix the line.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs

/-!
# Sheets round an axis

The complement of the axis `{0} × ℝ` in `ℂ × ℝ` is covered by the triples `(v, θ, y)`, where `θ`
is an angle and `v` is a radial coordinate that tends to `-∞` at the axis. A `SheetLift` is a
lift to this cover of a map that fixes the axis pointwise and moves the half plane `θ = 0` off
itself, together with a lift of the inverse map.

## Main definitions

* `SkeinStructure.sheetStrip a η`: the part of the cover over a short cylinder round the axis.
* `SkeinStructure.sheetProj V`: the covering map, `V` giving the radial coordinate.
* `SkeinStructure.SheetLift`: such a pair of lifts.
-/

noncomputable section

open scoped Real

namespace SkeinStructure

/-- The part `v < a`, `|y| < η` of the space of triples `(v, θ, y)`. -/
def sheetStrip (a η : ℝ) : Set (ℝ × ℝ × ℝ) := {x | x.1 < a ∧ |x.2.2| < η}

/-- The strip is open. -/
theorem isOpen_sheetStrip (a η : ℝ) : IsOpen (sheetStrip a η) :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)

/-- The covering of the complement of the axis by the triples `(v, θ, y)`, in the radial
coordinate `V` of the logarithm of the distance to the axis. -/
def sheetProj (V : ℝ ≃ₜ ℝ) (x : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (Complex.exp ((V.symm x.1 : ℂ) + (x.2.1 : ℂ) * Complex.I), x.2.2)

/-- A map near an axis and its inverse, both lifted to the triples `(v, θ, y)`: they commute
with the full turn, carry the sheet `θ = 0` strictly between the sheets `0` and `± 2π` next to
it, and move `v` and `y` arbitrarily little near the axis. -/
structure SheetLift where
  /-- The lifted map. -/
  map : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The lifted inverse map. -/
  inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The bound on the radial coordinate. -/
  level : ℝ
  /-- The bound on the coordinate along the axis. -/
  width : ℝ
  /-- The cylinder is not empty. -/
  width_pos : 0 < width
  /-- The lift is continuous on the strip. -/
  continuousOn_map : ContinuousOn map (sheetStrip level width)
  /-- The lifted inverse is continuous on the strip. -/
  continuousOn_inv : ContinuousOn inv (sheetStrip level width)
  /-- On the strip the lifted inverse undoes the lift. -/
  inv_map : ∀ x ∈ sheetStrip level width, map x ∈ sheetStrip level width → inv (map x) = x
  /-- On the strip the lift undoes the lifted inverse. -/
  map_inv : ∀ x ∈ sheetStrip level width, inv x ∈ sheetStrip level width → map (inv x) = x
  /-- The lift commutes with the full turn. -/
  map_turn : ∀ x ∈ sheetStrip level width, map (x + (0, 2 * π, 0)) = map x + (0, 2 * π, 0)
  /-- The lifted inverse commutes with the full turn. -/
  inv_turn : ∀ x ∈ sheetStrip level width, inv (x + (0, 2 * π, 0)) = inv x + (0, 2 * π, 0)
  /-- The sheet `θ = 0` goes between the sheets `-2π` and `0`. -/
  map_zero : ∀ x ∈ sheetStrip level width, x.2.1 = 0 → (map x).2.1 ∈ Set.Ioo (-(2 * π)) 0
  /-- The sheet `θ = 0` comes back between the sheets `0` and `2π`. -/
  inv_zero : ∀ x ∈ sheetStrip level width, x.2.1 = 0 → (inv x).2.1 ∈ Set.Ioo 0 (2 * π)
  /-- Near the axis the lift hardly moves `v` and `y`. -/
  map_near : ∀ ε > 0, ∃ M, ∀ x ∈ sheetStrip level width, x.1 < M →
    |(map x).1 - x.1| < ε ∧ |(map x).2.2 - x.2.2| < ε
  /-- Near the axis the lifted inverse hardly moves `v` and `y`. -/
  inv_near : ∀ ε > 0, ∃ M, ∀ x ∈ sheetStrip level width, x.1 < M →
    |(inv x).1 - x.1| < ε ∧ |(inv x).2.2 - x.2.2| < ε

end SkeinStructure
