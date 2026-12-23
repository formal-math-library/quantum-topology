import Canon.Lemmas.MainEquivalence.CasselmanShalika.Translations
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresUniversal

/-!
# Universal arrows on products, tensored with sheaves of one factor

Let `ρ : Z ⟶ Y` be a map of prestacks and `A ⟶ ρ^* B` a universal arrow for the inverse image of
sheaves on the de Rham prestacks.  Then on a product `X × Z` there is one arrow between the inverse
images of `A` and of `B` whose tensor products with the sheaves of `X` are all universal for the
inverse image along `X × Z ⟶ X × Y`.  Because the arrow is the same for all sheaves of `X`, the
universal arrows are natural in them.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_mapTimes`: the universal arrows.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite InfinityCat DerivedGeometry
  LanglandsSpectral
open DerivedGeometry.Prestack hiding deRhamMap colourPullback
open DerivedGeometry.ClassicalPrestack (pointsMap deRhamMap prodLift fiberProductSnd
  leftFibrations_points_deRhamMap isPullback_points_deRhamMap)
open SatakeTheory.CoarseFunctor
open SatakeTheory.OneLabel (mapTimes)
open LanglandsTheory (deRhamMap_comp_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : ClassicalPrestack k}
  (X : ClassicalPrestack k)

/-- The universal arrows on a product, for a map that is a left fibration on points. -/
theorem exists_isUniversalArrowTo_mapTimes_of_leftFibrations
    {ρ : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hρ : SSet.leftFibrations (pointsMap ρ))
    {A : sheafColours Z.deRham} {B : sheafColours Y.deRham}
    {η : A ⟶ (colourPullback (deRhamMap ρ)).obj B}
    (hη : (colourPullback (deRhamMap ρ)).IsUniversalArrowTo η) :
    ∃ θ : (colourPullback (deRhamMap (prodSnd X Z))).obj A ⟶
        (colourPullback (deRhamMap (mapTimes X ρ))).obj
          ((colourPullback (deRhamMap (prodSnd X Y))).obj B),
      ∀ K : sheafColours X.deRham, (colourPullback (deRhamMap (mapTimes X ρ))).IsUniversalArrowTo
        (θ ▷ (colourPullback (deRhamMap (mapTimes X ρ))).obj
            ((colourPullback (deRhamMap (prodFst X Y))).obj K) ≫
          μ (colourPullback (deRhamMap (mapTimes X ρ))) _ _) := by
  have hp := leftFibrations_points_deRhamMap _ hρ
  have w : deRhamMap (prodSnd X Z) ≫ deRhamMap ρ =
      deRhamMap (mapTimes X ρ) ≫ deRhamMap (prodSnd X Y) :=
    (deRhamMap_comp_eq _ _).trans (deRhamMap_comp_eq _ _).symm
  have hi : IsPointwiseEquivalence
      (prod.lift (deRhamMap (prodSnd X Y)) (deRhamMap (prodFst X Y))) := by
    have h (A B : Prestack k) : prod.lift (prod.snd A B) (prod.fst A B) ≫
        prod.lift (prod.snd B A) (prod.fst B A) = 𝟙 _ :=
      prod.hom_ext (by simp [prod.lift_fst, prod.lift_snd])
        (by simp [prod.lift_fst, prod.lift_snd])
    have h₁ : IsIso (prod.lift (prod.snd X.deRham Y.deRham) (prod.fst _ _)) := ⟨_, h _ _, h _ _⟩
    have h₂ := LanglandsTheory.isIso_deRhamProdComparison X Y
    have e : LanglandsTheory.deRhamProdComparison X Y ≫
        prod.lift (prod.snd X.deRham Y.deRham) (prod.fst _ _) =
          prod.lift (deRhamMap (prodSnd X Y)) (deRhamMap (prodFst X Y)) :=
      prod.hom_ext
        (by simp [prod.lift_fst, prod.lift_snd, LanglandsTheory.deRhamProdComparison])
        (by simp [prod.lift_fst, prod.lift_snd, LanglandsTheory.deRhamProdComparison])
    have : IsIso (prod.lift (deRhamMap (prodSnd X Y)) (deRhamMap (prodFst X Y))) :=
      e ▸ inferInstance
    exact isPointwiseEquivalence_of_isIso _
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (prod.map_fst (deRhamMap ρ) (𝟙 X.deRham)).symm
  refine ⟨(colourPullback _).map η ≫ eqToHom (colourPullback_obj_eq w B), fun K => ?_⟩
  have hu := isUniversalArrowTo_prodMap_tensor hp (fun A => ⟨_, he A⟩) hη K
  rw [he] at hu
  exact isUniversalArrowTo_tensor_of_product hp
    (isPullback_points_deRhamMap (isPullback_prodSnd X ρ).flip w) w hi hu

/-- **Universal arrows on a product, tensored with the sheaves of one factor.** -/
theorem exists_isUniversalArrowTo_mapTimes (ρ : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {A : sheafColours Z.deRham} {B : sheafColours Y.deRham}
    {η : A ⟶ (colourPullback (deRhamMap ρ)).obj B}
    (hη : (colourPullback (deRhamMap ρ)).IsUniversalArrowTo η) :
    ∃ θ : (colourPullback (deRhamMap (prodSnd X Z))).obj A ⟶
        (colourPullback (deRhamMap (mapTimes X ρ))).obj
          ((colourPullback (deRhamMap (prodSnd X Y))).obj B),
      ∀ K : sheafColours X.deRham, (colourPullback (deRhamMap (mapTimes X ρ))).IsUniversalArrowTo
        (θ ▷ (colourPullback (deRhamMap (mapTimes X ρ))).obj
            ((colourPullback (deRhamMap (prodFst X Y))).obj K) ≫
          μ (colourPullback (deRhamMap (mapTimes X ρ))) _ _) := by
  obtain ⟨E, ι, π, hι, hπ, rfl⟩ : ∃ (E : ClassicalPrestack k)
      (ι : Z.toBasedCategory ⥤ᵇ E.toBasedCategory) (π : E.toBasedCategory ⥤ᵇ Y.toBasedCategory),
      IsPointwiseEquivalence (deRhamMap ι) ∧ SSet.leftFibrations (pointsMap π) ∧ ι.comp π = ρ :=
    ⟨_, toImagePoints ρ, fiberProductSnd ρ (BasedFunctor.id _),
      ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
        fun R _ => isEquivalence_fiber_toImagePoints ρ R, leftFibrations_pointsMap_imagePoints ρ,
      rfl⟩
  have := Tori.isEquivalence_colourPullback hι
  have w : deRhamMap (prodSnd X Z) ≫ deRhamMap ι =
      deRhamMap (mapTimes X ι) ≫ deRhamMap (prodSnd X E) :=
    (deRhamMap_comp_eq _ _).trans (deRhamMap_comp_eq _ _).symm
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_baseChange hι
    (leftFibrations_points_deRhamMap _ (leftFibrations_prodSnd X E))
    (isPullback_points_deRhamMap (isPullback_prodSnd X ι).flip w))
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let e : colourPullback (deRhamMap π) ⋙ colourPullback (deRhamMap ι) ≅
      colourPullback (deRhamMap (ι.comp π)) :=
    (RankOne.pullbackColourMapOfEq hm (deRhamMap_comp_eq ι π)).symm
  have w' : deRhamMap (mapTimes X ι) ≫ deRhamMap (mapTimes X π) =
      deRhamMap (mapTimes X (ι.comp π)) := deRhamMap_comp_eq _ _
  let e' : colourPullback (deRhamMap (mapTimes X π)) ⋙ colourPullback (deRhamMap (mapTimes X ι)) ≅
      colourPullback (deRhamMap (mapTimes X (ι.comp π))) :=
    (RankOne.pullbackColourMapOfEq hm w').symm
  have : NatTrans.IsMonoidal e'.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (RankOne.pullbackColourMapOfEq hm w').inv)
  obtain ⟨s, -, -⟩ := exists_colourPullback_square w
  let i := (colourPullback (deRhamMap ι)).objObjPreimageIso A
  obtain ⟨η', hη'⟩ := (colourPullback (deRhamMap ι)).map_surjective
    (i.hom ≫ η ≫ e.inv.app B)
  have hu : (colourPullback (deRhamMap π)).IsUniversalArrowTo η' := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_iff
      (e ≪≫ (Functor.leftUnitor _).symm) η').1 ?_
    have h : (colourPullback (deRhamMap ι)).map η' ≫
        (e ≪≫ (Functor.leftUnitor _).symm).hom.app B = i.hom ≫ η := by simp [hη']
    exact h ▸ (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 hη
  obtain ⟨θ, hθ⟩ := exists_isUniversalArrowTo_mapTimes_of_leftFibrations X hπ hu
  let e₁ := e' ≪≫ (Functor.leftUnitor (colourPullback (deRhamMap (mapTimes X (ι.comp π))))).symm
  have : NatTrans.IsMonoidal e₁.hom := by
    dsimp only [e₁, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  let j : (colourPullback (deRhamMap (prodSnd X Z))).obj A ≅
      (colourPullback (deRhamMap (mapTimes X ι))).obj
        ((colourPullback (deRhamMap (prodSnd X E))).obj
          ((colourPullback (deRhamMap ι)).objPreimage A)) :=
    (colourPullback _).mapIso i.symm ≪≫ s.app _
  refine ⟨j.hom ≫ (colourPullback _).map θ ≫ e₁.hom.app _, fun K => ?_⟩
  have h := (isUniversalArrowTo_map_tensor_iff e₁ θ _).1
    ((Functor.IsUniversalArrowTo.map_equivalence_iff e₁ _).2 (hθ K))
  rw [comp_whiskerRight, Category.assoc]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 h

end SatakeTheory.MainEquivalence
