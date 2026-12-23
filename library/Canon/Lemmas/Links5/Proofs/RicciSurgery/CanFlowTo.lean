/-
Ricci flows with surgery in the sense of the proofs.
-/
import Canon.Lemmas.Riemannian.Elliptisation.SurgeryEffect
import Canon.Published5.RicciSurgery.SurgeryFlow

/-!
# Two definitions of Ricci flows with surgery up to a given time

`Published5.RicciSurgery.CanFlowTo` and `Riemannian.Extinct.CanFlowTo` both say that a metric starts
a Ricci flow with surgery which lasts up to a given time. They differ in what they ask of the
surgeries.

* By the first definition, each new manifold is a part of the last one, closed with balls. Closed in
  the same way, the rest of the last one consists of spherical space forms, products of the
  two-sphere and the circle, and connected sums of two real projective spaces. Lower bounds of the
  scalar curvature survive.
* By the second one the manifolds are orientable, lower bounds of the scalar curvature that are not
  positive survive, and a component with finite fundamental group is a spherical space form, if the
  new components on which it collapses are space forms. It does not say how the new manifold arises.

A flow of the first kind whose surgeries have this effect is one of the second kind, by
`Links5.canFlowTo_of_hasSurgeryEffects`.
-/

open Riemannian
open scoped Manifold

noncomputable section

universe u

namespace Links5

open Published5.RicciSurgery (SurgeryFlow)

/-- The manifolds of a Ricci flow with surgery, if they are orientable. -/
def stageManifold (F : SurgeryFlow.{u})
    (ho : ∀ i, Nonempty (Manifold.Orientation (𝓡 3) (F.carrier i))) (i : Fin (F.card + 1)) :
    Surgery.ClosedThree.{u} where
  carrier := F.carrier i
  orientable := ho i

/-- The surgeries of a Ricci flow with surgery have the effect that the proofs use. -/
def HasSurgeryEffects (F : SurgeryFlow.{0})
    (ho : ∀ i, Nonempty (Manifold.Orientation (𝓡 3) (F.carrier i))) : Prop :=
  ∀ i : Fin F.card, Extinct.SurgeryEffect (A := stageManifold F ho i.castSucc)
    (B := stageManifold F ho i.succ) (F.metric i.castSucc (F.finish i.castSucc))
    (F.metric i.succ (F.start i.succ))

/-- **A Ricci flow with surgery is one in the sense of the proofs**, if its surgeries have the
effect that the proofs use. -/
theorem canFlowTo_of_hasSurgeryEffects (F : SurgeryFlow.{0})
    (ho : ∀ i, Nonempty (Manifold.Orientation (𝓡 3) (F.carrier i))) (h : HasSurgeryEffects F ho) :
    Extinct.CanFlowTo (F.finish (Fin.last _)) (stageManifold F ho 0) (F.metric 0 (F.start 0))
      (F.start 0) := by
  suffices ∀ i, Extinct.CanFlowTo (F.finish (Fin.last _)) (stageManifold F ho i)
    (F.metric i (F.start i)) (F.start i) from this 0
  intro i
  induction i using Fin.reverseInduction with
  | last => exact .horizon (A := stageManifold F ho _) _ (F.isRicciFlowOn _)
  | cast i ih =>
    rw [F.start_succ] at ih
    exact .surgery (A := stageManifold F ho _) (B := stageManifold F ho _) _ _
      (F.isRicciFlowOn _) (F.start_succ i ▸ h i) ih

end Links5

end
