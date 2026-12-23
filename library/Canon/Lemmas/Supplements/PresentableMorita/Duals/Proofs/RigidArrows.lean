import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidComposites
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidFolds

/-!
# Rigid 1-morphisms are closed under duals

In a Morita category whose objects have infinity-categories of lifts, the rigid 1-morphisms are
closed under all operations from which duals of objects and adjoints of 1-morphisms are made.  So
the duals of rigid algebras and the adjoints of rigid bimodules are rigid, together with their
evaluations and coevaluations.

## Main results

* `Supplements.isClosedUnderDuals_rigidArrows`
-/

universe u

open CategoryTheory InfinityCat HigherCat HigherCat.Bridge
open Canon (relativeNerve SegalGamma bindingShape)
open Published3.Links.UnderlyingTensors (gammaBase)

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {V W : SSet.{u}}
  [SSet.Quasicategory V] {h : relativeNerve S.diagram ⟶ V} {w : W ⟶ V}

/-- **Rigid 1-morphisms are closed under duals.** -/
theorem isClosedUnderDuals_rigidArrows (H : HasGeneratedLifts (gammaBase S.diagram) h w)
    (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)) :
    IsClosedUnderDuals S hgood (rigidArrows h w) where
  comp t h₂ h₀ := (mk_mem_rigidArrows_iff H).2
    (((mk_mem_rigidArrows_iff H).1 h₂).face_one H ((mk_mem_rigidArrows_iff H).1 h₀))
  tensor p y hy := (mk_mem_rigidArrows_iff H).2 <| by
    refine IsRigidCell.map H (IsRigidCell.of_segal H fun β => ?_) _ (𝟙 (bindingShape 1 0))
    have := (mk_mem_rigidArrows_iff H).1 (hy β)
    rwa [toCanonGamma_map_segalMorphism] at this
  ends x i hx := (mk_mem_rigidArrows_iff H).2
    ((((mk_mem_rigidArrows_iff H).1 hx).map H (𝟙 _) _).map H (𝟙 _) _)
  reverse σ hσ x hx := (mk_mem_rigidArrows_iff H).2
    (((mk_mem_rigidArrows_iff H).1 hx).revLevel H σ hσ)
  cap x hx := (mk_mem_rigidArrows_iff H).2
    ((((mk_mem_rigidArrows_iff H).1 hx).of_moritaId H).curveVertex H _ _ hgood)
  cup x hx := (mk_mem_rigidArrows_iff H).2
    ((((mk_mem_rigidArrows_iff H).1 hx).of_moritaId H).curveVertex H _ _ hgood)

end Supplements

end
