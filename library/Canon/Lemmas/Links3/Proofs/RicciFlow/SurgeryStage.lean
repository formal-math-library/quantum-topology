import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Published3.RicciFlow.WithSurgery

/-!
# The stages of a Ricci flow with surgery

A stage of a Ricci flow with surgery is a closed three-manifold with a Ricci flow over a compact
interval of times.  The proofs ask that the manifold is orientable; officially it need not be.
Otherwise the two notions are the same.

## Main definitions

* `Published3.Links.SurgeryStage.stage`: the official stage given by one of the proofs.
* `Published3.Links.SurgeryStage.stageEquiv`: the stages of the proofs are the orientable ones.
-/

open scoped Manifold

namespace Published3.Links.SurgeryStage

universe u

/-- A stage of the proofs, as an official one. -/
def stage (S : Riemannian.Surgery.Stage.{u}) : RicciFlow.Stage.{u} where
  carrier := S.space.carrier
  start := S.start
  finish := S.finish
  metric := S.metric
  isRicciFlowOn := S.flow

/-- **Stages.**  The stages of the proofs are the official ones of which the manifold is
orientable. -/
def stageEquiv : Riemannian.Surgery.Stage.{u} ≃
    {P : RicciFlow.Stage.{u} // Nonempty (Manifold.Orientation (𝓡 3) P.carrier)} where
  toFun S := ⟨stage S, S.space.orientable⟩
  invFun P :=
    { space := { carrier := P.1.carrier, orientable := P.2 }
      start := P.1.start
      finish := P.1.finish
      metric := P.1.metric
      flow := P.1.isRicciFlowOn }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.SurgeryStage
