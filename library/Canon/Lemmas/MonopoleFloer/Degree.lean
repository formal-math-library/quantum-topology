/-
Degrees of the critical classes of monopole Floer theory.
-/
import Canon.MonopoleFloer.Count

/-!
# Degrees of critical classes

The dimensions of the moduli spaces of trajectories are differences of degrees, if the first Chern
class of the spin-c structure is torsion.  The degree of a class is the number of unstable
directions, up to a constant.  So the dimension inside the boundary differs from it where the normal
to the boundary is an unstable direction.

## Main definition

* `MonopoleFloer.IsDegree he u q deg`: the function `deg` is a degree.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

open Classical in
/-- The number one for unstable classes and zero for the others. -/
def boundaryShift (a : CriticalClass he u q) : ℤ :=
  if a ∈ unstableClasses he u q then 1 else 0

/-- The dimensions of the moduli spaces are differences of the numbers `deg`.  There are finitely
many classes with `deg ≤ n` that are not unstable, and finitely many unstable ones with
`n ≤ deg`. -/
structure IsDegree (deg : CriticalClass he u q → ℤ) : Prop where
  finite (n : ℤ) : {a | a ∉ unstableClasses he u q ∧ deg a ≤ n}.Finite
  finite_unstable (n : ℤ) : {a | a ∈ unstableClasses he u q ∧ n ≤ deg a}.Finite
  sub_eq {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} {n : ℕ} :
    IsTrajectory he u q a b γ → ¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q) →
      HasDimension he u q γ n → deg a - deg b = n
  sub_eq_of_radius_eq_zero {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} {n : ℕ} :
    IsTrajectory he u q a b γ → (∀ t, (γ t).radius = 0) → HasReducibleDimension he u q γ n →
      deg a - deg b = n + boundaryShift he u q a - boundaryShift he u q b

end MonopoleFloer
