/-
Connections given point by point in the chart at the point.
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Connections given point by point

The derivative of a vector field at `x`, read in the chart at `x`, satisfies the Leibniz rule at
`x`, and so does its sum with any linear term.  No smoothness in `x` is claimed.

## Main definition

* `Manifold.fieldDerivConnection I A`: the covariant derivative `s ↦ d s + A s`, the derivative
  at each point being taken in the chart at that point.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The derivative at `x` of a vector field, read in the chart at `x`. -/
def fieldDeriv (s : (x : M) → TangentSpace I x) (x : M) : E →L[ℝ] E :=
  mvfderiv I (fun y => (tangentCoordChange I y x y (s y) : E)) x

variable {I}

theorem mdifferentiableAt_fieldCoord {s : (x : M) → TangentSpace I x} {x : M}
    (h : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => Bundle.TotalSpace.mk' E y (s y)) x) :
    MDifferentiableAt I 𝓘(ℝ, E) (fun y => (tangentCoordChange I y x y (s y) : E)) x := by
  rw [mdifferentiableAt_section] at h
  exact h

/-- The derivative in the chart at `x` depends only on the germ of the vector field at `x`. -/
theorem fieldDeriv_congr {s s' : (x : M) → TangentSpace I x} {x : M}
    (h : ∀ᶠ y in 𝓝 x, s y = s' y) : fieldDeriv I s x = fieldDeriv I s' x := by
  have h' : (fun y => (tangentCoordChange I y x y (s y) : E)) =ᶠ[𝓝 x]
      fun y => (tangentCoordChange I y x y (s' y) : E) :=
    h.mono fun y hy => congrArg (tangentCoordChange I y x y) hy
  ext v
  show mfderiv I 𝓘(ℝ, E) (fun y => (tangentCoordChange I y x y (s y) : E)) x v =
    mfderiv I 𝓘(ℝ, E) (fun y => (tangentCoordChange I y x y (s' y) : E)) x v
  rw [h'.mfderiv_eq]
  rfl

variable (I)

/-- The covariant derivative `s ↦ d s + A s`, with the derivative at each point taken in the
chart at that point. -/
def fieldDerivConnection (A : M → E →L[ℝ] E →L[ℝ] E) :
    CovariantDerivative I E (fun x : M => TangentSpace I x) where
  toFun s x := show E →L[ℝ] E from fieldDeriv I s x + A x (s x)
  isCovariantDerivativeOnUniv := by
    refine IsCovariantDerivativeOn.mk (fun {s s' x} hs hs' _ => ?_) (fun {s g x} hs hg _ => ?_)
    · have h : (fun y => (tangentCoordChange I y x y ((s + s') y) : E)) =
          (fun y => (tangentCoordChange I y x y (s y) : E)) +
            fun y => (tangentCoordChange I y x y (s' y) : E) :=
        funext fun y => map_add (tangentCoordChange I y x y) (s y) (s' y)
      show fieldDeriv I (s + s') x + A x ((s + s') x) =
        (fieldDeriv I s x + A x (s x)) + (fieldDeriv I s' x + A x (s' x))
      rw [fieldDeriv, h, mvfderiv_add (mdifferentiableAt_fieldCoord hs)
        (mdifferentiableAt_fieldCoord hs')]
      erw [map_add (A x) (s x) (s' x)]
      exact add_add_add_comm _ _ _ _
    · have h : (fun y => (tangentCoordChange I y x y ((g • s) y) : E)) =
          g • fun y => (tangentCoordChange I y x y (s y) : E) :=
        funext fun y => map_smul (tangentCoordChange I y x y) (g y) (s y)
      have hself : (tangentCoordChange I x x x (s x) : E) = s x :=
        tangentCoordChange_self (mem_extChartAt_source x)
      show fieldDeriv I (g • s) x + A x ((g • s) x) =
        (g x • (fieldDeriv I s x + A x (s x)) : E →L[ℝ] E) +
          (show E →L[ℝ] E from (mvfderiv I g x).smulRight (s x))
      rw [fieldDeriv, h, mvfderiv_smul hg (mdifferentiableAt_fieldCoord hs), hself]
      erw [map_smul (A x) (g x) (s x)]
      rw [smul_add]
      exact add_right_comm _ _ _

end Manifold

end
