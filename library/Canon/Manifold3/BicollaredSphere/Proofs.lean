/-
Bicollared spheres bound balls where smooth spheres do: proof.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Waldhausen.BicollarBall
import Canon.Manifold3.BicollaredSphere.Statements

/-!
# Proof that bicollared spheres bound balls where smooth spheres do

A smooth ball restricts to a topological embedding of the closed unit ball with the same rim, and
the bicollar is compared with a smooth collared sphere in it.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A bicollared sphere bounds a ball in a region where smooth spheres bound smooth balls.

Route: the bicollar is smoothed by a sphere collar; the smooth sphere in it bounds a ball by the
hypothesis; the ball and the end of the bicollar beyond it form an open copy of three-space in
the region (`exists_ball_of_bicollar_of_isSmoothEmbedding`); Brown's generalised Schoenflies
theorem gives the ball. Moise's approximation theorem enters only through the sphere collar. -/
theorem exists_ball_of_bicollar_proved {N : Type} [TopologicalSpace N] [T2Space N]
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
        f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => e (u, ⟨0, by simp⟩) := by
  refine exists_ball_of_bicollar_of_isSmoothEmbedding o.toOther (fun ι hι hιO => ?_) he heO
  obtain ⟨β, hβ, hinj, -, hβO, hrim⟩ := hO ι hι hιO
  refine ⟨fun p => β p, ?_, range_subset_iff.2 fun p => hβO (mem_image_of_mem β p.2), ?_⟩
  · exact ((continuousOn_iff_continuous_domRestrict.1 hβ.continuousOn).isClosedEmbedding
      fun p q h => Subtype.ext (hinj p.2 q.2 h)).isEmbedding
  · rw [← hrim]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_sphere_zero_iff_norm.2 hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.1 hx, rfl⟩

end Manifold3
