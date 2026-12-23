import Canon.Lemmas.InfinityCat.CatInftyTimes.NextUniverse
import Canon.Lemmas.InfinityCat.CatTransfer.ClassifiedHomotopy
import Canon.Lemmas.Supplements.PresentableMorita.Duals.WordAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PresentableLimits

/-!
# The objects of presentable infinity-categories as a classified fibration

A model of the presentable infinity-categories has an underlying infinity-category, which is
equivalent to `PrL`, and its fibration of objects is classified by the inclusion of `PrL`.

## Main results

* `Supplements.areNaturallyEquivalent_toPrLTensor_product`
* `Supplements.PrLModel.exists_isClassifyingEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat SimplicialCategory FieldTheoryResults.SurfaceTFT.Unary

noncomputable section

namespace Supplements

/-- The product of a family with one member is this member. -/
theorem areNaturallyEquivalent_toPrLTensor_product :
    AreNaturallyEquivalent (toPrLTensor.{w, u} ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
      PrL.inclusion := by
  let F₀ : EnrichedFunctor SSet.{u} PresentableObj.{w, u} CatObj.{u} :=
    (functor.{w, u}.comp SSet PresentableFamily.subcategory.{w, u}.inclusion).comp SSet
      CatFamily.product
  let η (X : PresentableObj.{w, u}) : piSSet (fun _ : Fin 1 => X.carrier) ⟶ X.carrier :=
    piSSetProj (0 : Fin 1)
  have hη (X : PresentableObj.{w, u}) : IsIso (η X) :=
    ⟨piSSetLift (X := fun _ : Fin 1 => X.carrier) fun _ => 𝟙 _, piSSet_hom_ext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl, piSSetLift_proj _ _⟩
  have h₀ : CoherentNerve.mapOfEnriched F₀ =
      toPrLTensor.{w, u} ≫ PrLTensor.inclusion ≫ CatInftyTimes.product := by
    ext d S
    exact CoherentNerve.enrichedFunctor_ext_of_sigma fun i j e s => rfl
  have h₁ : CoherentNerve.mapOfEnriched PresentableObj.forget.{w, u} = PrL.inclusion := rfl
  rw [← h₀, ← h₁]
  refine areNaturallyEquivalent_mapOfEnriched F₀ PresentableObj.forget η (fun X Y d s => ?_)
    fun X => isEquivalence_of_isIso (η X)
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  ext x
  exact (evalSimplex_homMap s 0 c f fun i => x i.1).symm

/-- **The fibration of objects is classified by the inclusion of `PrL`**, along an equivalence of
the underlying infinity-category with `PrL`. -/
theorem PrLModel.exists_isClassifyingEquivalence (S : PrLModel) :
    ∃ (E : SSet.uliftFunctor.{2, 1}.obj (underlying S.proj : SSet.{1}) ⟶ PrL.{0, 1})
      (e : catElements (E ≫ PrL.inclusion) ⟶ S.objects),
      InfinityCat.IsEquivalence E ∧
        IsClassifyingEquivalence (E ≫ PrL.inclusion) S.objectsProj e := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (InfinityCat.underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  have := quasicategory_prL.{0, 1}
  have : Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor
    S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj
  have := hs.isCoCartesianFibration.1
  have := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{0}.isCoCartesianFibration.1
  have := isIso_toUnderlying.{0, 1}
  have hF := hE.isEquivalence_fibreMap (NFin.pt 1)
  let φ : SSet.uliftFunctor.{2}.obj (InfinityCat.underlying S.proj : SSet.{1}) ≅
      (fibre (SSet.uliftFunctor.{2}.map S.proj ≫ NFin.ofULift) (NFin.pt 1) : SSet.{2}) :=
    fibreUliftIso S.proj NFin.uliftIso.{2, 1} (NFin.pt 1)
  have := (Ulift.quasicategory_iff.{2} (InfinityCat.underlying S.proj : SSet.{1})).2 inferInstance
  have := hF.1
  have := hF.2.1
  let E := φ.hom ≫ InfinityCat.fibreMap S.toPrL hE.1 (NFin.pt 1) ≫ inv toUnderlying.{0, 1}
  have hEq : InfinityCat.IsEquivalence E :=
    (isEquivalence_of_isIso φ.hom).comp (hF.comp (isEquivalence_of_isIso _))
  have hι : E ≫ toPrLTensor = SSet.uliftFunctor.{2, 1}.map (underlying S.proj).ι ≫ S.toPrL := by
    have : toPrLTensor.{0, 1} = toUnderlying ≫ (fibre PrLTensor.proj (NFin.pt 1)).ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [this, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]
    rfl
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_toPrLTensor_product.{0, 1}.symm).comp_left E
  have hco : IsCoCartesianFibration S.objectsProj := isCoCartesianFibration_catElementsProj _
  have := hco.1
  have hc : IsClassifyingEquivalence
      (SSet.uliftFunctor.{2, 1}.map (underlying S.proj).ι ≫ S.categories) S.objectsProj (𝟙 _) :=
    ⟨hco, CatTransfer.isEquivalenceOver_refl _⟩
  obtain ⟨e, he, -⟩ := hc.exists_of_transformation H h₀ (h₁.trans (by
    rw [reassoc_of% hι]
    rfl)) hH
  exact ⟨E, e, hEq, he⟩

end Supplements

end
