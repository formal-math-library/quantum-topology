/-
Computing hierarchies of Haken manifolds: statements.
-/
import Canon.Manifold3.Hierarchy
import Canon.Manifold3.SphereRecognition
import Canon.Manifold3.TopologicalHaken
import Mathlib.Computability.Partrec

/-!
# Hierarchies by algorithm

A triangulation is given by a number `n` and a finite list of simplices, each a list of labels
among `0, …, n`; its space is `Manifold3.tetrahedraSpace`.

* `Manifold3.exists_algorithm_hierarchy`: Haken, a hierarchy of a triangulated Haken manifold can
  be computed, together with triangulations in which its surfaces are normal.
-/

open Metric

namespace Manifold3

/-- Haken: there is an algorithm that, given the simplices of a finite triangulation `T₁` of a
Haken 3-manifold or of a 3-ball, halts and prints triangulations `T₁, …, T_{n+1}` and, for each
`i ≤ n`, the normal coordinates of a surface in `T_i` and the inclusion of `T_{i+1}` in `T_i`, so that
they describe a hierarchy of the manifold: `T_{i+1}` triangulates the manifold of `T_i` cut along the
surface.  On other inputs nothing is required of it.

Convention: an algorithm is a partial recursive function of the encodings; the surface in `IsTopologicalHaken` is nonempty, as `IsIncompressible` asks, so only the 3-ball is added to be Haken here, with the hierarchy of length 0; surfaces are printed by their normal coordinates, which fix them up to normal isotopy; the category is topological, for 3-manifolds the same as the piecewise linear one.

Catalogue: qt-thm-w-haken-hierarchies-of-triangulated-haken-3-manifo
First proved or stated (we believe): Haken (1962), Über das Homöomorphieproblem der 3-Mannigfaltigkeiten. I; Jaco, Oertel (1984), An algorithm to decide if a 3-manifold is a Haken manifold. -/
theorem exists_algorithm_hierarchy :
    ∃ f : ℕ × List (List ℕ) →. List (ℕ × List (List ℕ)) ×
        List (List (List ℕ × ℕ × ℕ)) × List (List (List ℕ) × List (List ℕ) × List (List ℕ)),
      Partrec f ∧
        ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
            Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ out, out ∈ f c ∧ IsHierarchyDescription c out :=
  sorry

end Manifold3
