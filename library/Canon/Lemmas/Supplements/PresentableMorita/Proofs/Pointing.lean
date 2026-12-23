import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Exists
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalenceMap
import Canon.Lemmas.InfinityCat.CatElements.Proofs.InitialElement
import Canon.Lemmas.InfinityCat.Proofs.PointedObjectsInitial
import Canon.Lemmas.InfinityCat.Proofs.SymmetricMonoidalTransports
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.PointArrow
import Canon.Lemmas.Supplements.PresentableMorita.Basic
import Canon.Lemmas.Supplements.PresentableMorita.Opposite
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Presentable

/-!
# Presentable infinity-categories have points

Presentable infinity-categories have good relative tensor products, and their objects are points.

## Main result

* `Supplements.PrLModel.isPointing`
-/

open CategoryTheory Simplicial Opposite SSet HigherCat InfinityCat Limits

noncomputable section

namespace Supplements

variable {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- The objects of a family of presentable infinity-categories are the families of objects of its
members. -/
theorem PrLModel.isSymmetricMonoidal_comp (hT : IsEquivalence T) (S : PrLModel) :
    InfinityCat.IsSymmetricMonoidal (S.pointsProj T ≫ S.proj) := by
  refine S.isSymmetricMonoidal.comp_of_transports (isCoCartesianFibration_catElementsProj _)
    fun n x y a hx ha hr F hF => ?_
  have hp {d} (z : S.V.obj d) : PrLTensor.proj.app _ (S.toPrL.app _ ⟨z⟩) =
      NFin.ofULift.app _ ⟨S.proj.app _ z⟩ :=
    ConcreteCategory.congr_hom (congr_app S.comp_proj _) ⟨z⟩
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor
    S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj
  have hr' := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{0}
  obtain ⟨-, hc, -⟩ := CatTransfer.exists_inverse_preserving hs.isCoCartesianFibration
    hr'.isCoCartesianFibration hE
  have h₀ := PrLTensor.isEquivalence_pi_functor_of_rho (Equiv.refl (Fin n))
    (x := S.toPrL.app _ ⟨x⟩) ((hp x).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) hx).trans
      (ComposableArrows.ext₀ rfl))) (fun i => (Ulift.edgeUp (a i)).map S.toPrL)
    (fun i => hc _ ((isCoCartesianEdge_ulift_comp_iff S.proj NFin.uliftIso (a i).edge).2 (ha i)))
    fun i => (hp _).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) (hr i)).trans
      (NFin.rho_edge_ulift.{2, 1} n i).symm)
  have h₁ := CatInfty.isEquivalence_pi_lift_map hT _ h₀
  exact isEquivalence_pi_lift_of_functor _ a (isEquivalence_pi_functor_congr
    (NatTrans.comp_app_apply _ _ _ _).symm (fun i => (NatTrans.comp_app_apply _ _ _ _).symm) h₁) hF

/-- **Objects of presentable infinity-categories are pointings.**  A family of presentable
infinity-categories with an object of each member is a family of pointed objects. -/
theorem PrLModel.isPointedObjects (hT : IsOpposite T) (S : PrLModel) :
    IsPointedObjects S.proj ((Straightening.leftPart (S.pointsProj T)).ι ≫ S.pointsProj T ≫ S.proj)
      ((Straightening.leftPart (S.pointsProj T)).ι ≫ S.pointsProj T) := by
  have := S.isSymmetricMonoidal
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  have hw := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  have hU := leftFibrations_of_forall_isCoCartesianEdge
    (Straightening.isCoCartesianFibration_leftPart hw) (Straightening.isCoCartesianEdge_leftPart hw)
  obtain ⟨v, hv⟩ := exists_app_eq_pt_zero S.proj
  let X : CatObj.{1} := kanToCat.obj (kanComplexNerve.point.{1}.obj ⟨⟨0⟩⟩)
  have : ∀ n, Unique (X.carrier.obj n) := fun _ => stdSimplex.objEquiv.unique
  have : ∀ n, Unique ((CatInfty.obj (CoherentNerve.vertexOf X)).obj.obj n) := this
  obtain ⟨η, hη⟩ := exists_isUniversalArrow_of_prLTensor S.isEquivalence S.comp_proj
    hT.isEquivalence hT.exists_value (CoherentNerve.vertexOf X) hv
  obtain ⟨i, hi, hi'⟩ := exists_isStronglyInitial_leftPart hη
  exact isPointedObjects_of_isStronglyInitial hU hi' ((congrArg (S.proj.app _) hi).trans hv)

/-- **Presentable infinity-categories and their objects.**  The objects of presentable
infinity-categories, with the opposite arrows, are points of them. -/
theorem PrLModel.isPointing (hT : IsOpposite T) (S : PrLModel) :
    IsPointing S.proj (S.pointsProj T) where
  isSymmetricMonoidal := S.isSymmetricMonoidal
  hasGoodRelativeTensorProducts _ _ := S.hasGoodRelativeTensorProducts
  isCoCartesianFibration := isCoCartesianFibration_catElementsProj _
  isSymmetricMonoidal_comp := S.isSymmetricMonoidal_comp hT.isEquivalence
  isPointedObjects := S.isPointedObjects hT

end Supplements

end
