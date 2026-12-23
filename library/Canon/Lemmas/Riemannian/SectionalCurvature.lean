/-
The sectional curvature in coordinates and the connection of Levi-Civita.
-/
import Canon.Lemmas.Manifold.LeviCivitaCurvature

/-!
# The sectional curvature

On a Riemannian manifold the sectional curvature, which the library computes in coordinates, is
given by the covariant derivative of Levi-Civita.

## Main result

* `Manifold.leviCivita.sectionalCurvature_eq`
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold.leviCivita

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {X Y : (x : M) → TangentSpace (𝓡 n) x}

/-- **The sectional curvature of a Riemannian manifold** is given by the derivative of Levi-Civita:
`K(X, Y) = -⟨R(X, Y) X, Y⟩ / (⟨X, X⟩ ⟨Y, Y⟩ - ⟨X, Y⟩²)` with `R(X, Y) = [∇_X, ∇_Y] - ∇_[X, Y]`. -/
theorem sectionalCurvature_eq
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) (x : M) :
    Riemannian.sectionalCurvature (chartMetric g x) (chartAt (EuclideanSpace ℝ (Fin n)) x x)
        (X x) (Y x) =
      -g.inner x (leviCivita g (fun y => leviCivita g X y (Y y)) x (X x) -
        leviCivita g (fun y => leviCivita g X y (X y)) x (Y x) -
          leviCivita g X x (VectorField.mlieBracket (𝓡 n) X Y x)) (Y x) /
        (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - g.inner x (X x) (Y x) ^ 2) := by
  have h (a b : TangentSpace (𝓡 n) x) :
      chartMetric g x (chartAt (EuclideanSpace ℝ (Fin n)) x x) a b = g.inner x a b :=
    chartMetric_self (g := g) x a b
  refine congrArg₂ (- · / ·) ((h _ _).trans ?_)
    (congrArg₂ (· - ·) (congrArg₂ (· * ·) (h _ _) (h _ _)) (congrArg (· ^ 2) (h _ _)))
  rw [← curvature_eq hX hY hX x]

end Manifold.leviCivita
