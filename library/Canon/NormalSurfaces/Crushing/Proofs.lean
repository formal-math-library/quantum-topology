/-
Proof of the algorithm of crushing.
-/
import Canon.NormalSurfaces.Crushing.Proofs.Algorithm
import Canon.NormalSurfaces.Crushing.Proofs.Step
import Canon.NormalSurfaces.Crushing.Statements

/-!
# Crushing: the proof

The crushing loop of `Crushing/Proofs/Algorithm`, correct because one step is sound
(`Crushing/Proofs/Step`).
-/

open Metric

namespace NormalSurfaces

/-- **Crushing.**

Route: normal coordinates of a non-linking sphere are found by the search of
`exists_crushingSphere_of_find`; crushing deletes the tetrahedra with squares and glues along the
chains of faces (`crush`).  That one step is sound (`isSoundStep`) replaces the geometric
decomposition of Jaco and Rubinstein: the surface is put flat
(`IsCrushingSphere.exists_outerSpace`), the manifold is cut along it and along spheres through the
bands at the sides (`IsCrushingSphere.exists_stepFilling`), and the parts are compared with the
crushed cores (`IsCentralData.exists_coreMap`), the product regions
(`isSphereUnion_fibrePart`) and the closed chains of prisms (`isSphereUnion_chainPart`).
Departures: gluings need not be connected, and in place of the vanishing homology each round
checks that edge cocycles modulo 2 and 3 are exact; where a check fails the output is one fixed
gluing of a manifold that is no sphere (`fallbackGluing`). -/
theorem exists_algorithm_crushing_proved :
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
  exists_algorithm_crushing_of_isSoundStep isSoundStep

end NormalSurfaces
