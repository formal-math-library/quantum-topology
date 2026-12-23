import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AffineSpaceCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits

/-!
# The de Rham prestack of affine space

Let `F` be the functor of points of an affine space.  The structure sheaf of its de Rham prestack is
compact over every algebra, the prestack has a perfect cover, and sheaves do not see it: inverse
images along the projection from a product with it are fully faithful.

## Main definitions

* `MainEquivalence.polynomialPoints α`: points of affine space are maps from the polynomials.
* `MainEquivalence.affineDeRhamIso α`: the de Rham prestack.

## Main results

* `MainEquivalence.hasCompactUnits_affineCoordinates`
* `MainEquivalence.exists_isPerfectCover_affineCoordinates`
* `MainEquivalence.full_and_faithful_colourPullback_of_isPullback`
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral LanglandsStatement SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra dgPointsMap sheafPullback)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})

/-- Points of affine space are maps from the polynomials. -/
def polynomialPoints : coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ≅ F :=
  NatIso.ofComponents (fun A => Equiv.toIso
    (show (CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ A) ≃ F.obj A from
      { toFun := fun f => (α.hom.app A ⟨fun i => f.hom (.X i)⟩).down
        invFun := fun z => CommAlgCat.ofHom (MvPolynomial.aeval (α.inv.app A ⟨z⟩).down)
        left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i =>
          (MvPolynomial.aeval_X _ i).trans (congrFun (congrArg ULift.down
            (α.hom_inv_id_app_apply A ⟨fun i => f.hom (.X i)⟩)) i))
        right_inv := fun z => (congrArg (fun v => (α.hom.app A ⟨v⟩).down)
          (funext fun i => MvPolynomial.aeval_X _ i)).trans
            (congrArg ULift.down (α.inv_hom_id_app_apply A ⟨z⟩)) })) fun f => by
    ext g
    exact congrArg ULift.down (NatTrans.naturality_apply α.hom f ⟨fun i => g.hom (.X i)⟩)

/-- The de Rham prestack of affine space. -/
def affineDeRhamIso : (deRhamSpec k).obj (op (.of k (MvPolynomial (Fin n) k))) ≅
    (ClassicalPrestack.ofFunctor F).deRham :=
  (functorDeRham k).mapIso ((coyonedaIsoSchemePoints _).symm ≪≫ polynomialPoints α)

variable [CharZero k]

include α

/-- **Sheaves on the de Rham prestack of affine space have compact units.** -/
theorem hasCompactUnits_affineCoordinates [SSet.Quasicategory (DGAlgebra k)] :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham) := by
  let e := affineDeRhamIso α
  refine Vanishing.hasCompactUnits_algebra (Vanishing.hasCompactUnit_of_retract
    (r := dgPointsMap e.hom) (s := dgPointsMap e.inv) ?_ ?_)
  · rw [← Prestack.dgPointsMap_comp, e.inv_hom_id, Prestack.dgPointsMap_id]
  · exact (Prestack.dgPointsMap_algebra e.hom).symm ▸ Vanishing.hasCompactUnit_affineSpace n

/-- **It has a perfect cover.** -/
theorem exists_isPerfectCover_affineCoordinates :
    ∃ (Y : Prestack k) (c : Y ⟶ (ClassicalPrestack.ofFunctor F).deRham), IsPerfectCover c := by
  obtain ⟨Y, c, hc⟩ := exists_isPerfectCover_affineSpace k n
  exact ⟨Y, c ≫ (affineDeRhamIso α).hom, hc.comp_isIso _⟩

/-- **Pullback of sheaves along a product with it is fully faithful.** -/
theorem full_and_faithful_colourPullback_of_isPullback {W W' : Prestack k}
    {a : W' ⟶ (ClassicalPrestack.ofFunctor F).deRham} {e : W' ⟶ W}
    (h : IsPullback (Hom.points a) (Hom.points e) (ClassicalPrestack.ofFunctor F).deRham.proj
      W.proj) : (colourPullback e).Full ∧ (colourPullback e).Faithful := by
  let A := (ClassicalPrestack.ofFunctor F).deRham
  let i := (functorDeRham k).mapIso (polynomialPoints α)
  obtain ⟨_, _⟩ : (sheafPullback (Prestack.toPoint A)).Full ∧
      (sheafPullback (Prestack.toPoint A)).Faithful := by
    rw [show Prestack.toPoint A = i.inv ≫ Prestack.toPoint _ from hom_ext_point _ _]
    exact full_and_faithful_sheafPullback_comp i.inv
      (full_and_faithful_sheafPullback_toPoint_mvPolynomial k n)
  have := isIso_lift_of_isPullback h.flip
  have he : Prestack.prod.lift e a ≫ Prestack.prod.fst W A = e := Prestack.prod.lift_fst _ _
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_comp (Prestack.prod.lift e a)
    (full_and_faithful_sheafPullback_prodFst W A)
  rw [← he]
  exact ⟨full_colourPullback _, faithful_colourPullback _⟩

end MainEquivalence
