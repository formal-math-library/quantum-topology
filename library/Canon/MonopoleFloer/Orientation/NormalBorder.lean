/-
Borders that take the outward normal of the boundary in.
-/
import Canon.MonopoleFloer.Orientation

/-!
# Borders and the outward normal

A trajectory inside the boundary of the blow-up has an operator of the full configuration space and
one of the boundary, which differ by the outward normal.  Where the two have not the same kernel and
cokernel, the border that orients the trajectory takes the normal in: as an unknown, if the
trajectory is boundary obstructed, and as one more solution, if it leaves an unstable class for a
stable one.

## Main definitions

* `MonopoleFloer.borderParity`: the parity of the index of a framed operator.
* `MonopoleFloer.IsCompleted`: the normal is the one unknown of the border.
* `MonopoleFloer.IsNormalBorder`, `MonopoleFloer.IsNormalPlaneBorder`: the normal is the last
  solution.
-/

open scoped Manifold ContDiff
open Set Manifold
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The sign `(-1)` to the power of the index `n - m` of an operator framed by the border `b`. -/
def borderParity {U T : Type*} (b : Border U T) : ℤ :=
  (-1) ^ (b.n + b.m)

/-- The border `β` of the path `γ` has one unknown, the outward normal to the boundary. -/
def IsCompleted (γ : ℝ → BlownUp Y) (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  β.m = 1 ∧ ∀ j, IsObstructingVector γ (β.ψ j)

variable (e) in
/-- The variation `w` along the path `γ` points out of the blow-up at time zero: its radial part,
the derivative of `r`, is negative there. -/
def PointsOutward (γ : ℝ → BlownUp Y) (w : ExtendedPath Y) : Prop :=
  (toTangent e (γ 0) (w 0).2).2.1 < 0

/-- The border `b` has one equation for each member of `v`, and the determinant of their values is
positive. -/
def IsPositiveOn {U T : Type*} {k : ℕ} (b : Border U T) (v : Fin k → U) : Prop :=
  ∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k => b.Q (v j) (Fin.cast h.symm i)).det

/-- The border `β` of a reducible path `γ` that leaves an unstable class for a stable one orients
the solutions of the full linearised equation: it has no unknowns and is positive on the velocity
followed by a solution that points out of the blow-up. -/
def IsNormalBorder (γ : ℝ → BlownUp Y) (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) ∧ β.m = 0 ∧
    ∃ w ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w = 0 ∧ PointsOutward e γ w ∧
      IsPositiveOn β ![velocity γ, w]

/-- The border `β` of a reducible path `γ` that leaves an unstable class for a stable one, at a zero
of the section `σ`, orients the solutions of the full linearised equation: it has no unknowns and is
positive on two solutions inside the boundary, which the derivative of the section at time zero
orients, followed by a solution that points out of the blow-up. -/
def IsNormalPlaneBorder (σ : BlownUp Y → ℂ) (γ : ℝ → BlownUp Y)
    (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) ∧ β.m = 0 ∧
    ∃ w : Fin 3 → ExtendedPath Y,
      (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
      (∀ j ≠ 2, (toTangent e (γ 0) (w j 0).2).2.1 = 0) ∧ PointsOutward e γ (w 2) ∧
      0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent e (γ t) (w 0 t).2) *
        sectionDeriv σ γ fun t => toTangent e (γ t) (w 1 t).2).im ∧
      IsPositiveOn β w

end MonopoleFloer
