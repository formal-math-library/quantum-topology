/-
Crushing to 0-efficient triangulations: statement.
-/
import Canon.NormalSurface.Gluing
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Mathlib.Computability.Partrec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Crushing

The algorithm of Jaco and Rubinstein that reduces the recognition of the 3-sphere to
triangulations in which every normal 2-sphere is the linking sphere of a vertex.
-/

open Metric

namespace NormalSurfaces

/-- Crushing (Jaco and Rubinstein): there is an algorithm that, given a triangulation by `t`
tetrahedra of a closed, connected, orientable 3-manifold `M` with `H₁(M; ℤ) = 0`, halts with a
finite list, which may be empty, of triangulations, none of more than `t` tetrahedra, each of a
closed, connected, orientable 3-manifold and each having vertex links as its only normal
2-spheres, such that `M` is the 3-sphere exactly when all the manifolds listed are.

Convention: an algorithm is a partial recursive function, the same as a Turing machine; it reads and writes a gluing as its list of numbers and owes nothing on other inputs; homology is singular, with integer coefficients.

Catalogue: qt-thm-w-step-crushing-to-zero-efficient -/
theorem exists_algorithm_crushing :
    ∃ f : List ℕ →. List (List ℕ), Partrec f ∧
      ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)), ConnectedSpace g.space →
        TopManifold.IsClosedManifold 3 g.space →
        Nonempty (TopManifold.Orientation 3 g.space) →
        Subsingleton ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of g.space)) →
        ∃ L : List (Σ k, TetrahedralGluing (Fin k)),
          L.map (fun T => T.2.numberList) ∈ f g.numberList ∧
          (∀ T ∈ L, T.1 ≤ t ∧ ConnectedSpace T.2.space ∧
            TopManifold.IsClosedManifold 3 T.2.space ∧
            Nonempty (TopManifold.Orientation 3 T.2.space) ∧
            ∀ S : Set T.2.space, T.2.IsNormalSurface S →
              Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
                ∃ v, T.2.IsVertexLink v S) ∧
          (Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
            ∀ T ∈ L, Nonempty (T.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  sorry

end NormalSurfaces
