import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevel

/-!
# Loop arcs in a good level

An arc of the trace of a surgery sphere in a good level that, with an arc of one meridian circle,
bounds a disc of the level free of the meridian discs. For a minimal sphere it is a boundary
compression of the trace, so there is none; the interior of the disc may meet the trace in any way.

## Main definitions

* `Canon.PropertyR.SurgerySphere.GoodLevel.IsLoopArc`
-/

noncomputable section

open Set Metric

namespace Canon.PropertyR.SurgerySphere.GoodLevel

variable {K : Knot} {S : SurgerySphere K}

/-- A closed disc of the level that meets the meridian discs of radius one half exactly in its
lower half circle and has its open upper half circle in the trace of the surgery sphere. -/
structure IsLoopArc (L : S.GoodLevel) (D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Prop where
  continuousOn : ContinuousOn D (closedBall 0 1)
  injOn : InjOn D (closedBall 0 1)
  mem_tube_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    L.collar (D w, 0) ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → L.collar (D w, 0) ∈ S.planar

end Canon.PropertyR.SurgerySphere.GoodLevel

end
