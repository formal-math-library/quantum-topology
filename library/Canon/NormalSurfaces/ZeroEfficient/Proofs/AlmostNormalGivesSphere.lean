/-
An almost normal sphere gives the 3-sphere: proof.
-/
import Canon.NormalSurfaces.Filling.Proofs.CornerZones
import Canon.NormalSurfaces.Filling.Proofs.StateBand
import Canon.NormalSurfaces.Filling.Proofs.Vanishing
import Canon.NormalSurfaces.ZeroEfficient.Proofs.StateShrinks
import Canon.NormalSurfaces.ZeroEfficient.Statements

/-!
# An almost normal sphere gives the 3-sphere: proof

## Main results

* `NormalSurfaces.State.Shrinks.hasBallSide`: shrinking gives a side of balls.
* `NormalSurfaces.homeomorph_sphere_of_almostNormal_sphere_proved`
-/

open Metric TetrahedralGluing

namespace NormalSurfaces

/-- **A side that shrinks to corner zones consists of balls.** -/
theorem State.Shrinks.hasBallSide {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {N : ℕ}
    {Q W : State g N} (hM : TopManifold.IsClosedManifold 3 g.space) (h : Q.Shrinks W)
    (hz : W.HasCornerZones) : HasBallSide g Q.faceSides false := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz.hasBallSide hM
  | head hstep _ ih =>
    exact hstep.elim (fun hb => hb.hasBallSide hM ih) fun hv => hv.hasBallSide hM ih

/-- **An almost normal sphere gives the 3-sphere.**

Route: the cited proof pushes the sphere off itself by isotopies that lower its weight, always
in one direction, until it is normal, hence a vertex link, or small, so the manifold is the product
of the sphere with an interval and small balls.  Departures: the sphere is read as a state of
coloured points on the edges with regions in the faces, or, when it has a tube, whose discs are
of two types by hypothesis, replaced by the
sphere round an edge with two vertices (`NormalSurfaces.exists_state_shrinks`); each side shrinks
by bands in the faces and by vanishing steps, and a band removes a ball met in one or two discs,
a vanishing step a ball apart from the rest (`NormalSurfaces.State.IsShrinkingBand.hasBallSide`,
`NormalSurfaces.State.IsVanishing.hasBallSide`), down to zones at corners, which make balls round
vertices (`NormalSurfaces.State.HasCornerZones.hasBallSide`); two connected sides of balls make
the 3-sphere (`NormalSurfaces.State.nonempty_homeomorph_sphere`).  Orientability is not used. -/
theorem homeomorph_sphere_of_almostNormal_sphere_proved {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (_hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hS : ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, Z, W, W', hc, hc', hne, hne', hW, hz, hW', hz'⟩ := exists_state_shrinks hM hN hS
  exact State.nonempty_homeomorph_sphere hM hc hc' hne hne'
    (State.Shrinks.hasBallSide hM hW hz) (State.Shrinks.hasBallSide hM hW' hz')

end NormalSurfaces
