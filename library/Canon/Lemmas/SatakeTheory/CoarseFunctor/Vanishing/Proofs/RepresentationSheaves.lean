import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelledSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RanValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.ReadColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.OrbitSheaves

/-!
# Sheaves as colours of the family of representations

The quasi-coherent sheaves on the prestacks spread over tuples of points are the representations at
the Hecke colours with one cluster of labels.  Maps of the labels restrict them to diagonals, and
the convolution of two colours is their exterior product.  The values of a sheaf over the Ran space
are its restrictions to tuples.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sheafColours`: sheaves as colours.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh pullbackColourMap underlyingPullback)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open CategoryTheory.Functor (BaseChange)
open FurtherNotions (ranReading)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Families with other arguments, on homotopy categories. -/
theorem familyHo_tensorHom_comp {D D' : Type w} [Category.{0} D] [Category.{0} D']
    {N N' R : SSet.{w}} (μ : N' ⟶ N) (F : D' ⥤ D) (S : N ⊗ nerve D ⟶ R) :
    familyHo ((μ ⊗ₘ nerveMap F) ≫ S) = (mapHo μ).prod F ⋙ familyHo S := by
  have h : (𝟭 (hoFunctor.obj N')).prod (nerveToHo (C := D')) ⋙ (mapHo μ).prod (mapHo (nerveMap F)) =
      (mapHo μ).prod F ⋙ (𝟭 _).prod nerveToHo :=
    congrArg ((mapHo μ).prod ·) (nerveToHo_comp_nerveMap F)
  refine (congrArg (fun G => (𝟭 _).prod nerveToHo ⋙ hoPair N' (nerve D') ⋙ G)
    (mapHo_comp _ S)).trans ?_
  refine (congrArg (fun G => (𝟭 _).prod nerveToHo ⋙ G ⋙ mapHo S)
    (prod_comp_hoPair μ (nerveMap F)).symm).trans ?_
  exact congrArg (· ⋙ hoPair N (nerve D) ⋙ mapHo S) h

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  (BG : Prestack k)

/-- The tuple of the pullback of a sheaf. -/
theorem toColours_comp_pullbackColourMap {Y Z : Prestack k} (φ : Y ⟶ Z) :
    (toColours hm Z ⋙ pullbackColourMap hm φ) ⋙ Functor.Fiber.fiberInclusion =
      mapHo (underlyingPullback φ ≫ Subcomplex.ι _) := by
  refine Eq.trans ?_ ((mapHo_comp _ _).symm.trans (congrArg mapHo (Subcomplex.lift_ι _ _).symm))
  rfl

/-- Equal colours of sheaves are identified over the base. -/
private theorem isHomLift_eqToIso_app {K : SheafColours (indexFunctor
      (representationFamily.proj X BG)) (colourPullbacks hm) (labelledSpreads X BG)
        (firstLabels X BG) (secondLabels X BG)} {Q : NewLabels.{u + 1} 0} {V}
    (e : toColours hm (spreadPrestack X BG (Labels.{u} Q.card)) ⋙ K.colour Q = V) (M) :
    (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (NewLabels.colour.obj Q))
      ((eqToIso e).hom.app M) := by
  subst e
  have h := K.isHomLift_map (𝟙 ((toColours hm _).obj M))
  exact cast (congrArg ((indexFunctor (representationFamily.proj X BG)).IsHomLift _)
    ((K.colour Q).map_id _)) h

variable {N : SSet.{u + 1}} (μ : N ⟶ QCoh (ranSpread X BG))

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- The values of sheaves over the Ran space lie over the colours. -/
theorem isHomLift_labelledSheaves {Z Z' : hoFunctor.obj N × NewLabels.{u + 1} 0} (f : Z ⟶ Z') :
    (indexFunctor (representationFamily.proj X BG)).IsHomLift (NewLabels.colour.map f.2)
      ((familyHo (labelledSheaves μ)).map f) := by
  refine isHomLift_familyHo (familyHo_comp_indexFunctor ?_) f
  have h : ranReading X BG ≫ representationFamily.proj X BG =
      snd _ _ ≫ nerveMap FurtherNotions.LabelSet.toColour := rfl
  rw [Category.assoc, h, tensorHom_snd_assoc]
  exact congrArg (snd _ _ ≫ nerveMap ·) NewLabels.toLabelSet_toColour

/-- **The values of a sheaf over the Ran space** are read as its restrictions to tuples. -/
theorem labelledSheaves_read (Q : NewLabels.{u + 1} 0) :
    BaseChange.lift (CommonLabels.forget _) (indexFunctor (representationFamily.proj X BG))
        (CategoryTheory.Prod.snd (hoFunctor.obj N) (Over Q) ⋙ CommonLabels.over Q)
        ((𝟭 _).prod (Over.forget Q) ⋙ familyHo (labelledSheaves μ))
        (fun f => isHomLift_labelledSheaves X BG μ (((𝟭 _).prod (Over.forget Q)).map f)) ⋙
          (representationReading X BG hm).read Q.card =
      CategoryTheory.Prod.fst _ _ ⋙ ((mapHo μ ⋙ toColours hm _) ⋙ pullbackColourMap hm
        (spreadRange X BG (Labels.{u} Q.card))) ⋙ Functor.Fiber.fiberInclusion ⋙
          ((representationReading X BG hm).sheaf Q.card).functor := by
  let I := NewLabels.toLabelSet.{u}.obj Q
  let T := Over.post (X := Q) NewLabels.toLabelSet.{u}
  let F := BaseChange.lift (CommonLabels.forget _) (indexFunctor (representationFamily.proj X BG))
    (CategoryTheory.Prod.snd (hoFunctor.obj N) (Over Q) ⋙ CommonLabels.over Q)
    ((𝟭 _).prod (Over.forget Q) ⋙ familyHo (labelledSheaves μ))
    (fun f => isHomLift_labelledSheaves X BG μ (((𝟭 _).prod (Over.forget Q)).map f))
  have hF : F ⋙ baseChangeHo _ (isCoCartesianFibration_representationFamily X BG) =
      (mapHo μ).prod T ⋙ familyHo (ranValues X BG I) := by
    refine comp_baseChangeHo _ _ ?_ ?_
    · refine Eq.trans ?_ (congrArg ((mapHo μ).prod T ⋙ ·) (familyHo_comp_indexFunctor
        (F := CommonLabels.overSet I) (pullback.lift_fst _ _ _))).symm
      exact congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) (CommonLabels.post_comp_overSet Q).symm
    · refine (congrArg ((𝟭 _).prod (Over.forget Q) ⋙ ·)
        (familyHo_tensorHom_comp μ NewLabels.toLabelSet (ranReading X BG))).trans ?_
      refine ((familyHo_tensorHom_comp μ (Over.forget Q ⋙ NewLabels.toLabelSet)
        (ranReading X BG)).symm.trans ((congrArg familyHo ?_).trans
          (familyHo_tensorHom_comp μ T (ranValues X BG I ≫ pullback.snd _ _)))).trans ?_
      · refine Eq.trans ?_ (congrArg ((μ ⊗ₘ nerveMap T) ≫ ·) (pullback.lift_snd _ _ _)).symm
        exact (congrArg (· ≫ ranReading X BG) (tensorHom_comp_whiskerLeft μ (nerveMap T)
          (nerveMap (Over.forget I))).symm).trans (Category.assoc _ _ _)
      · exact congrArg (fun G => (mapHo μ).prod T ⋙ (𝟭 _).prod nerveToHo ⋙ hoPair _ _ ⋙ G)
          (mapHo_comp _ _)
  have hs : (toColours hm _ ⋙ pullbackColourMap hm (spreadRange X BG (Labels.{u} Q.card))) ⋙
      Functor.Fiber.fiberInclusion ⋙ ((representationReading X BG hm).sheaf Q.card).functor =
        mapHo (underlyingPullback (spreadRange X BG (Labels.{u} I.last)) ≫
          constantFamily.ofSections (spreadAlgebras X BG I.last) (moduleFamilyProj k)) :=
    (congrArg (· ⋙ mapHo (toPointwise hm _)) (toColours_comp_pullbackColourMap hm _)).trans
      ((mapHo_comp _ _).symm.trans (congrArg mapHo ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((exists_constantTuples hm.1
          (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _)))))
  refine (congrArg (· ⋙ mapHo (readTuples X BG I.last)) hF).trans (Eq.trans ?_
    (congrArg (CategoryTheory.Prod.fst _ (Over Q) ⋙ mapHo μ ⋙ ·) hs.symm))
  refine (congrArg (fun G => (mapHo μ).prod T ⋙ (𝟭 _).prod nerveToHo ⋙ hoPair _ _ ⋙ G)
    (mapHo_comp _ _).symm).trans ?_
  exact congrArg ((mapHo μ).prod T ⋙ ·) ((congrArg familyHo (ranValues_readTuples X BG I)).trans
    (familyHo_fst_comp _))

/-- **Sheaves over tuples of points as colours**, with their exterior products.  The values of a
sheaf over the Ran space are its restrictions to tuples. -/
theorem exists_sheafColours :
    ∃ (K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
        (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG))
      (e : ∀ Q : NewLabels.{u + 1} 0, toColours hm (spreadPrestack X BG (Labels.{u} Q.card)) ⋙
        K.colour Q ≅ mapHo (fromSpreadSheaves X BG Q.card ≫ (fibre _ _).ι)),
      (∀ Q M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
        (𝟙 (NewLabels.colour.obj Q)) ((e Q).hom.app M)) ∧
      ∀ {N : SSet.{u + 1}} (μ : N ⟶ QCoh (ranSpread X BG)),
        ∃ ν : ∀ (G : ((truncation 2).obj N).HomotopyCategory) (J : NewLabels.{u + 1} 0),
          (familyHo (labelledSheaves μ)).obj (G, J) ≅ (K.colour J).obj (((colourPullbacks hm).map
            (spreadRange X BG (Labels.{u} J.card))).obj ((toColours hm _).obj ((mapHo μ).obj G))),
        (∀ G J, (indexFunctor (representationFamily.proj X BG)).IsHomLift
          (𝟙 (NewLabels.colour.obj J)) (ν G J).hom) ∧
        ∀ {G G' J J'} (g : G ⟶ G') (t : J ⟶ J'),
          (familyHo (labelledSheaves μ)).map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom =
            (ν G J).hom ≫ (K.restrict t).app _ ≫ (K.colour J').map
              (((colourPullbacks hm).comp (labelledSpreads_map_comp_spreadRange X BG t)).hom.app _ ≫
                ((colourPullbacks hm).map _).map ((toColours hm _).map ((mapHo μ).map g))) := by
  obtain ⟨K, hK⟩ : ∃ K, K = (representationReading X BG hm).sheafColours rfl := ⟨_, rfl⟩
  have e (Q : NewLabels.{u + 1} 0) : toColours hm _ ⋙ K.colour Q =
      mapHo (fromSpreadSheaves X BG Q.card ≫ (fibre _ _).ι) := by
    subst hK
    exact toColours_comp_sheafColour X BG hm Q.card
  refine ⟨K, fun Q => eqToIso (e Q), fun Q M => isHomLift_eqToIso_app hm X BG (e Q) M, ?_⟩
  subst hK
  exact fun μ =>
    (representationReading X BG hm).exists_ranValues rfl (familyHo (labelledSheaves μ))
      (isHomLift_labelledSheaves X BG μ) (mapHo μ ⋙ toColours hm _)
        (labelledSheaves_read hm X BG μ)

end SatakeTheory.CoarseFunctor

end
