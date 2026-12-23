/-
The bound of Kneser and Haken on disjoint 2-spheres in a compact 3-manifold.
-/
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ParallelSpheres
import Canon.Manifold3.PuncturedCell
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The Kneser–Haken bound

* `Manifold3.exists_bound_disjoint_spheres`: among enough disjoint 2-spheres in a compact
  3-manifold some complementary component closes up to a punctured 3-cell, and disjoint spheres
  none bounding a ball and no two parallel are bounded in number.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Kneser–Haken finiteness for 2-spheres.**  For every compact 3-manifold `M`, which may have
boundary and need be neither orientable nor connected, there is a bound `c` with two properties.
Whenever more than `c` pairwise disjoint, smoothly embedded 2-spheres lie in the interior of `M`,
the closure of some component of the complement of their union is a punctured 3-cell
(`Manifold3.IsPuncturedCell`).  And at most `c` such spheres can fail to bound balls and be
pairwise non-parallel (`Manifold3.AreParallelSpheres`).

Catalogue: qt-thm-w-kneserhaken-bound-on-disjoint-essential-non-para
Convention: both the punctured-cell form and its corollary on spheres none bounding a ball and no two parallel (with an embedded product between them), with one bound; smooth category, Hausdorff second countable manifolds; bounding a ball: frontier of an embedded closed ball.
First proved or stated (we believe): Kneser (1929), Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten. -/
theorem exists_bound_disjoint_spheres
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] :
    ∃ c : ℕ, ∀ (m : ℕ) (f : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f i)) →
      (∀ i x, (𝓡∂ 3).IsInteriorPoint (f i x)) →
      Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) →
      (c < m → ∃ x ∈ (⋃ i, Set.range (f i))ᶜ,
        IsPuncturedCell (closure (connectedComponentIn (⋃ i, Set.range (f i))ᶜ x))) ∧
      ((∀ i, ¬ BoundsBall (Set.range (f i))) →
        Pairwise (fun i j => ¬ AreParallelSpheres (Set.range (f i)) (Set.range (f j))) →
        m ≤ c) := sorry

end Manifold3
