/-
Hyperbolisation of closed atoroidal 3-manifolds, the hyperbolic case of geometrisation.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Riemannian.Complete
import Canon.Riemannian.ConstantCurvature
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Geometrisation of closed atoroidal 3-manifolds

* `Manifold3.exists_isComplete_hasConstantCurvature_neg_one`: Perelman's theorem that closed
  orientable irreducible 3-manifolds with infinite fundamental group and without a free abelian
  subgroup of rank two in it are hyperbolic.
-/

open scoped Manifold ContDiff
open Bundle

universe u

namespace Manifold3

/-- **Geometrisation of closed atoroidal manifolds** (Perelman). Let `M` be a smooth 3-manifold
that is compact without boundary, connected, orientable and irreducible. Suppose that its
fundamental group at some base point is infinite and that no homomorphism `ℤ × ℤ → π₁(M)` is
injective. Then `M` has a smooth Riemannian metric that is complete and has all sectional
curvatures equal to `-1`.

Catalogue: qt-thm-w-step-geometrisation-of-atoroidal-manifolds
Convention: a hyperbolic metric is a smooth metric of constant sectional curvature -1 for the given smooth structure; irreducibility is the topological one for bicollared spheres, which in dimension three agrees with the smooth one. -/
theorem exists_isComplete_hasConstantCurvature_neg_one {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    (hinf : Infinite (FundamentalGroup M x))
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Function.Injective f) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := sorry

end Manifold3
