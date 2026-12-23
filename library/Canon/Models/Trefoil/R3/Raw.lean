/-
The circle and the trefoil as parametrised knots in Euclidean 3-space.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametrised knots in `ℝ³`

We take a knot to be a one-to-one map from the circle to `ℝ³` which, read as a function of the
angle, is smooth and has nonvanishing derivative. Isotopy of two knots means that both occur in a
single smooth family of knots indexed by an interval.

## Main definitions

* `TrefoilR3.IsRawKnot`: the knot condition on a map of the circle.
* `TrefoilR3.IsRawFamily`: joint smoothness of a family over an interval.
* `TrefoilR3.RawIsotopic`: the isotopy relation.
* `TrefoilR3.circleR3`: the unit circle, lying in the plane where the third coordinate vanishes.
* `TrefoilR3.trefoilR3`: the trefoil `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`.
-/

noncomputable section

open scoped ContDiff

namespace TrefoilR3

/-- The map `γ` is a knot: it is injective, and as a function of the angle it is smooth with
velocity that never vanishes. -/
def IsRawKnot (γ : Circle → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective γ ∧
    ContDiff ℝ ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      ∀ t : ℝ, deriv (fun u : ℝ => γ (Circle.exp u)) t ≠ 0

/-- The parameter set `I` is an interval, and over it the maps `F s` of the circle depend smoothly
on the pair formed by the parameter and the angle. -/
def IsRawFamily (I : Set ℝ) (F : ℝ → Circle → EuclideanSpace ℝ (Fin 3)) : Prop :=
  I.OrdConnected ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 (Circle.exp p.2)) (I ×ˢ Set.univ)

/-- Two maps of the circle are isotopic when both are members of one family of knots that is smooth
over an interval. -/
def RawIsotopic (γ δ : Circle → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (I : Set ℝ) (F : ℝ → Circle → EuclideanSpace ℝ (Fin 3)),
    (∀ t, IsRawKnot (F t)) ∧
      IsRawFamily I F ∧
        (∃ a ∈ I, F a = γ) ∧
          ∃ b ∈ I, F b = δ

/-- The unknot, drawn as the unit circle at height zero. -/
def circleR3 (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The trefoil on a torus whose core is the circle of radius two: it goes round the third axis
twice while turning three times about the core. -/
def trefoilR3 (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
    (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im,
    ((z ^ 3 : Circle) : ℂ).im]

end TrefoilR3
