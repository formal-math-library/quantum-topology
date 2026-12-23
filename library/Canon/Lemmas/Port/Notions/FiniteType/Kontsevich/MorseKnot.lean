import Canon.Lemmas.Port.Notions.Knot.KnotType
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Morse links and the hump

Space is read as `ℂ × ℝ`: the first two coordinates of a point form the complex number `z`, the
third one is the height `t`. A link is Morse when the height has only non-degenerate critical
points on it. The hump is a plane unknot whose height has two maxima and two minima; it is the
correction term in the normalisations of the Kontsevich integral.
-/

noncomputable section

open scoped ContDiff
open Real Set

namespace Port

namespace Kontsevich

/-- The height of a point of space: its third coordinate. -/
def height (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 2

end Kontsevich

open Kontsevich

namespace Link

/-- A Morse link: at every critical point of the height on each component, the second derivative
of the height is non-zero.

-/
def IsMorse (L : Link) : Prop :=
  ∀ i s, deriv (height ∘ L.curve i) s = 0 → deriv (deriv (height ∘ L.curve i)) s ≠ 0

lemma contDiff_height (L : Link) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (height ∘ L.curve i) :=
  contDiff_euclidean.1 (L.smooth i) 2

lemma periodic_height (L : Link) (i : Fin L.numComponents) :
    Function.Periodic (height ∘ L.curve i) 1 := fun s => by
  simp [Function.comp, L.periodic i s]

end Link

namespace Kontsevich

/-- The curve `(cos θ, 0, sin θ + cos² θ)` with `θ = 2πs`. -/
def humpCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * s), 0, sin (2 * π * s) + cos (2 * π * s) ^ 2]

end Kontsevich

end Port
