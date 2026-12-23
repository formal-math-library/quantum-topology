import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.IndProper.ProductPointValues
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.PointPerfect

/-!
# Pushforward along the projection of a product with a perfect stack

A path in the point is constant, so a product of prestacks is the fibre product by paths over the
point.  When `Y` is a perfect Artin stack, pushforward of sheaves from `Y × D` to `D` therefore
exists and preserves small colimits, for every prestack `D`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `DerivedGeometry.Prestack.exists_iso_prod_fibreProduct`.
* `DerivedGeometry.Prestack.exists_cocontinuous_pushforward_prodSnd`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A product is the fibre product by paths over the point. -/
theorem exists_iso_prod_fibreProduct (Y D : Prestack k) :
    ∃ c : Prestack.prod Y D ⟶ Prestack.fibreProduct (toPoint D) (toPoint Y), IsIso c ∧
      c ≫ fibreProduct.fst (toPoint D) (toPoint Y) = Prestack.prod.snd Y D := by
  have h : (Prestack.prod.snd Y D).hom ≫ (toPoint D).hom = (Prestack.prod.fst Y D).hom ≫
    (toPoint Y).hom :=
    Over.OverMorphism.ext ((Over.w (Prestack.prod.snd Y D).hom).trans
      (Over.w (Prestack.prod.fst Y D).hom).symm)
  let c : Prestack.prod Y D ⟶ Prestack.fibreProduct (toPoint D) (toPoint Y) :=
    ObjectProperty.homMk (pathFibreProduct.lift (Prestack.prod.snd Y D).hom
      (Prestack.prod.fst Y D).hom h)
  refine ⟨c, ?_, ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  · have hp := isPullback_fibreProduct_point (toPoint D) (toPoint Y)
    have hc : c.hom.left ≫ hp.isoPullback.hom = (pullbackSymmetry Y.proj D.proj).hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hp.isoPullback_hom_fst]
        exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)).trans
          (pullbackSymmetry_hom_comp_fst _ _).symm
      · rw [Category.assoc, hp.isoPullback_hom_snd]
        exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)).trans
          (pullbackSymmetry_hom_comp_snd _ _).symm
    have : IsIso c.hom.left := by
      have : IsIso (c.hom.left ≫ hp.isoPullback.hom) :=
        (congrArg IsIso hc).mpr (Iso.isIso_hom _)
      exact IsIso.of_isIso_comp_right _ hp.isoPullback.hom
    have : IsIso ((Over.forget _).map c.hom) := this
    have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
    have : IsIso ((ObjectProperty.ι _).map c) := this
    exact isIso_of_fully_faithful (ObjectProperty.ι _) c
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Pushforward along the projection of a product with a perfect Artin stack preserves small
colimits.** -/
theorem exists_cocontinuous_pushforward_prodSnd {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    (D : Prestack k) :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq (Prestack.prod Y D))
          (isSymMonFunctor_pullback hq (Prestack.prod.snd Y D))) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨c, hc, hcs⟩ := exists_iso_prod_fibreProduct Y D
  obtain ⟨G', adj', hG'⟩ := exists_cocontinuous_pushforward_fst hq (toPoint Y) hY
    (isPerfectArtinStack_pointPrestack k) (toPoint D) (leftFibrations_dgPointsMap _ D.property)
  let ΦC : underlyingQCat (qcohMonoidal hq D) ⟶ underlyingQCat (qcohMonoidal hq D) := 𝟙 _
  let ΦD : underlyingQCat (qcohMonoidal hq (Prestack.prod Y D)) ⟶
      underlyingQCat (qcohMonoidal hq (Prestack.fibreProduct (toPoint D) (toPoint Y))) :=
    ObjectProperty.homMk (underlyingPullback (inv c))
  have hΦD : InfinityCat.IsEquivalence ΦD.hom := by
    have : IsIso (underlyingPullback (inv c)) := ⟨underlyingPullback c,
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id]⟩
    have := (underlyingQCat (qcohMonoidal hq (Prestack.prod Y D))).property
    have := (underlyingQCat (qcohMonoidal hq
      (Prestack.fibreProduct (toPoint D) (toPoint Y)))).property
    exact isEquivalence_of_isIso (underlyingPullback (inv c))
  have := (underlyingQCat (qcohMonoidal hq D)).property
  have hΦC : InfinityCat.IsEquivalence ΦC.hom :=
    isEquivalence_of_isIso (𝟙 (QCoh D : SSet.{u + 1}))
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_rightAdjoint_square
    (underlyingFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq (Prestack.prod Y D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Y D))) adj' hΦC hΦD (by
    change AreNaturallyEquivalent (underlyingPullback (Prestack.prod.snd Y D) ≫
      underlyingPullback (inv c))
      (𝟙 _ ≫ underlyingPullback (fibreProduct.fst (toPoint D) (toPoint Y)))
    rw [Category.id_comp, ← underlyingPullback_comp, ← hcs, IsIso.inv_hom_id_assoc]
    exact areNaturallyEquivalent_refl _)
  refine ⟨G, adj, ?_⟩
  have := (underlyingQCat (qcohMonoidal hq (Prestack.prod Y D))).property
  have := (underlyingQCat (qcohMonoidal hq (Prestack.fibreProduct (toPoint D)
    (toPoint Y)))).property
  have hG₁ : AreNaturallyEquivalent G.hom (ΦD.hom ≫ G'.hom) := by
    rwa [show G.hom ≫ ΦC.hom = G.hom from Category.comp_id _] at hG
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete hq.1
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange D).2.1 hK)
    (fun K hK _ _ h => (hΦD.preservesSmallColimits K hK _ _ h).comp
      fun _ h' => hG' K hK _ _ h') hG₁.symm

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
