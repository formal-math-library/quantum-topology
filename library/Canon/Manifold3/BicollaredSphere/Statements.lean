/-
Bicollared spheres in a region where smooth spheres bound smooth balls: statement.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Bicollared spheres bound balls where smooth spheres do

In an oriented smooth 3-manifold, if every smoothly embedded 2-sphere in a subset bounds a
smoothly embedded closed ball in that subset, then every bicollared topological 2-sphere there
bounds a topologically embedded ball there.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- Let `N` be an oriented smooth 3-manifold and `O` a subset of it such that every smoothly
embedded 2-sphere contained in `O` is the boundary sphere of a smoothly embedded closed 3-ball
contained in `O`. Then for every open topological embedding `e : S² × (-1, 1) → N` with image in
`O` there is a topological embedding of the closed unit ball with image in `O` that carries the
unit sphere onto `e (S² × {0})`.

A smoothly embedded closed ball is given by a map `β` of `ℝ³`, of which only the restriction to
the closed unit ball matters: it is smooth up to the boundary there, injective, and its
differential is invertible at every point of the closed ball.

Catalogue: qt-thm-w-alias-spheresboundballs-exists-ball-of-bicollar -/
theorem exists_ball_of_bicollar {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {O : Set N}
    (hO : ∀ ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι → range ι ⊆ O →
        ∃ β : EuclideanSpace ℝ (Fin 3) → N,
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ β (closedBall 0 1) ∧ InjOn β (closedBall 0 1) ∧
            (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Function.Bijective
              (mfderivWithin (𝓡 3) (𝓡 3) β (closedBall 0 1) x)) ∧
            β '' closedBall 0 1 ⊆ O ∧ β '' sphere 0 1 = range ι)
    {e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → N}
    (he : IsOpenEmbedding e) (heO : range e ⊆ O) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N,
      IsEmbedding f ∧ range f ⊆ O ∧
        f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => e (u, ⟨0, by simp⟩) :=
  sorry

end Manifold3
