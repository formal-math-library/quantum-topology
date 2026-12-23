/-
The criterion of Rubinstein and Thompson: proof.
-/
import Canon.NormalSurface.Gluing.Statements
import Canon.NormalSurfaces.ZeroEfficient.Proofs.AlmostNormalGivesSphere
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereContainsAlmostNormal

/-!
# The criterion of Rubinstein and Thompson: proof

## Main results

* `TetrahedralGluing.homeomorph_sphere_iff_exists_almostNormal_sphere_proved`
-/

open Metric

namespace TetrahedralGluing

/-- **The criterion of Rubinstein and Thompson for the 3-sphere.**

Route: the two directions, as in the cited proof. An almost normal sphere gives the 3-sphere by
shrinking its two sides to balls (`NormalSurfaces.homeomorph_sphere_of_almostNormal_sphere_proved`);
that each side shrinks to a normal or a small sphere, which the source quotes, is
`NormalSurfaces.exists_state_shrinks` with `NormalSurfaces.State.Shrinks.hasBallSide`. The 3-sphere
contains an almost normal sphere
(`NormalSurfaces.exists_almostNormal_sphere_of_homeomorph_sphere_proved`). Departures: states of
coloured points on the edges stand for surfaces, and for Gabai's thin position stands a sweep of a
subdivision (`NormalSurfaces.exists_linked_top`), reduced by confluence of fills
(`NormalSurfaces.exists_not_linkedBelow`). -/
theorem homeomorph_sphere_iff_exists_almostNormal_sphere_proved {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) :
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨NormalSurfaces.exists_almostNormal_sphere_of_homeomorph_sphere_proved g hM hO hN,
    NormalSurfaces.homeomorph_sphere_of_almostNormal_sphere_proved g hM hO hN⟩

end TetrahedralGluing
