import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.Analysis.Complex.Basic

/-!
# Handlebodies and Heegaard splittings

The standard handlebody of genus `g` is the product of a round disc with `g` round holes and a
closed interval. A Heegaard splitting divides a space into two such pieces along their common
boundary.
-/

namespace Port

open Set Metric

/-- The planar region left when `g` open unit discs, centred at `3, 6, …, 3g`, are removed from
the closed disc of radius `3g + 2` about the origin. -/
def discWithHoles (g : ℕ) : Set ℂ :=
  closedBall (0 : ℂ) (3 * g + 2) \ ⋃ i : Fin g, ball (3 * ((i : ℂ) + 1)) 1

/-- The standard handlebody of genus `g`: a disc with `g` holes times the unit interval. -/
def standardHandlebody (g : ℕ) : Set (ℂ × ℝ) := discWithHoles g ×ˢ Icc 0 1

end Port
