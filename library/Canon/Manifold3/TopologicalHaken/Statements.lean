/-
Algorithms on triangulated Haken manifolds: statements.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Manifold3.TopologicalHaken
import Mathlib.Computability.Partrec

/-!
# Recognition and homeomorphism of Haken manifolds

A triangulation is given by a number `n` and a finite list of simplices, each a list of labels
among `0, …, n`; its space is `Manifold3.tetrahedraSpace`.  Every finite simplicial complex is
written in this way by listing its simplices, or only its maximal ones.

* `Manifold3.exists_algorithm_isPi1Haken`: Jaco–Oertel, being Haken is decidable among
  triangulated irreducible 3-manifolds.
* `Manifold3.exists_algorithm_haken_homeomorphic`: Haken, Hemion and Matveev, homeomorphism is
  decidable among triangulated Haken manifolds.
-/


namespace Manifold3

/-- Jaco–Oertel: there is an algorithm that, given the simplices of a finite triangulation of a
compact, connected, orientable, irreducible 3-manifold, possibly with boundary, halts and answers
whether the manifold is Haken, that is, contains a connected orientable properly embedded surface
that is injective on fundamental groups and is neither a sphere nor a boundary-parallel disc.  On
other inputs nothing is required of it.

Convention: an algorithm is a partial recursive function of the encodings; YES is `true`; the space of a finite list of simplices is compact, so compactness is not repeated.

Catalogue: qt-thm-w-jacooertel-haken-manifolds-can-be-recognised-alg
First proved or stated (we believe): Jaco, Oertel (1984), An algorithm to decide if a 3-manifold is a Haken manifold. -/
theorem exists_algorithm_isPi1Haken :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) →
        ConnectedSpace (tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)) →
        IsIrreducible (tetrahedraSpace c) →
        ∃ b : Bool, b ∈ f c ∧ (b = true ↔ IsPi1Haken (tetrahedraSpace c)) :=
  sorry

/-- Haken, Hemion, Matveev: there is an algorithm that, given the simplices of finite
triangulations of two Haken 3-manifolds, halts and answers whether the two manifolds are
homeomorphic.  On other inputs nothing is required of it.

Convention: an algorithm is a partial recursive function of the encodings; YES is `true` and NO is `false`; for 3-manifolds the topological and the piecewise linear category agree.

Catalogue: qt-thm-w-hakenhemionmatveev-homeomorphism-theorem-for-hak
First proved or stated (we believe): Haken (1962), Über das Homöomorphieproblem der 3-Mannigfaltigkeiten. I; Hemion (1979), On the classification of homeomorphisms of 2-manifolds and the classification of 3-manifolds; completed by Matveev (2003), Algorithmic Topology and Classification of 3-Manifolds. -/
theorem exists_algorithm_haken_homeomorphic :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) :=
  sorry

end Manifold3
