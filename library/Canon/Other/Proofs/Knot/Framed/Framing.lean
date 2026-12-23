import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Framings of closed curves

A framing is a smooth vector field along a closed curve that is nowhere tangent to it. Framings are
compared by smooth deformation.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A framing of a closed curve of period one: a smooth periodic vector field along the curve
that is nowhere tangent to it, zero counting as tangent.

-/
structure IsFraming (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ v
  periodic : Function.Periodic v 1
  ne_smul_deriv : ∀ t (c : ℝ), v t ≠ c • deriv γ t

/-- Two framings of a curve are equivalent when a smooth deformation through framings carries
one to the other.

-/
def AreFramingsHomotopic (γ v w : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (Function.uncurry F) ∧
    (∀ u, IsFraming γ (F u)) ∧ F 0 = v ∧ F 1 = w

end Canon
