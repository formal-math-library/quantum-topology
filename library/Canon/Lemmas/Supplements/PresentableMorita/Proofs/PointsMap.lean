import Canon.Lemmas.InfinityCat.CatTransfer.ClassifiedHomotopy
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FacesOfChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMap

/-!
# The map from a family of categories to the points of presheaves

The presheaves on a family of infinity-categories form a family of presentable infinity-categories.
The opposites of the categories map to the points of any equivalent family, and each category is a
full subcategory of which the presheaves are the free cocompletion.

## Main results

* `Supplements.exists_isEquivalenceOver_catElements`
* `Supplements.exists_pointsMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace Supplements

/-- Naturally equivalent families of infinity-categories have equivalent elements. -/
theorem exists_isEquivalenceOver_catElements {K : SSet.{u}} [SSet.Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} (h : AreNaturallyEquivalent p p') :
    ∃ e : catElements p ⟶ catElements p',
      IsEquivalenceOver (catElements.proj p) (catElements.proj p') e := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hp := isCoCartesianFibration_catElementsProj p'
  have := hp.1
  obtain ⟨e, he, -⟩ := IsClassifyingEquivalence.exists_of_transformation
    ⟨hp, CatTransfer.isEquivalenceOver_refl _⟩ H h₀ h₁ hH
  exact ⟨e, he.2⟩

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- **The opposites of the categories in a family map to the points of the presheaves on them.**
The map is fully faithful on the fibres, and a free cocompletion of opposites where the family has
one member. -/
theorem exists_pointsMap (hT : IsOpposite T) {K : SSet.{1}} [SSet.Quasicategory K]
    {φ : SSet.uliftFunctor.{2, 1}.obj K ⟶ CatInfty.{1}} {a : K ⟶ CatInftyTimes.{0}} {G : K ⟶ S.V}
    (hφ : AreNaturallyEquivalent φ (SSet.uliftFunctor.{2, 1}.map a ≫
      CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T))
    (hG : AreNaturallyEquivalent G (a ≫ F.functor)) :
    ∃ (θ : catElements φ ⟶ S.points T) (hθ : θ ≫ S.pointsProj T = catElements.proj φ ≫ G),
      (∀ e, IsCoCartesianEdge (catElements.proj φ) e →
        IsCoCartesianEdge (S.pointsProj T) (θ.app _ e)) ∧
      (∀ k, InfinityCat.IsFullyFaithful (fibreMapOver G θ hθ k)) ∧
      ∀ k, CatInftyTimes.proj.app _ (a.app _ k) = NFin.pt 1 →
        IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMapOver G θ hθ k)) := by
  have : SSet.Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  obtain ⟨θ₁, h₁⟩ := exists_isEquivalenceOver_catElements hφ
  obtain ⟨θ₂, h₂, hc, hf, hj⟩ := exists_presheafMap F hT a
  obtain ⟨θ₃, h₃⟩ := exists_isEquivalenceOver_catElements
    (hG.symm.uliftMap.comp_right (S.categories ≫ T))
  let t : catElements (SSet.uliftFunctor.{2, 1}.map G ≫ S.categories ≫ T) ⟶ S.points T :=
    elementsPull CatObj.forget G (S.categories ≫ T)
  have sq : IsPullback t (catElements.proj _) (S.pointsProj T) G :=
    isPullback_elementsPull CatObj.forget G (S.categories ≫ T)
  have q₁ := isCoCartesianFibration_catElementsProj φ
  have q₂ := isCoCartesianFibration_catElementsProj
    (SSet.uliftFunctor.{2, 1}.map a ≫ CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T)
  have q₃ := isCoCartesianFibration_catElementsProj
    (SSet.uliftFunctor.{2, 1}.map (a ≫ F.functor) ≫ S.categories ≫ T)
  have q₄ := isCoCartesianFibration_catElementsProj
    (SSet.uliftFunctor.{2, 1}.map G ≫ S.categories ≫ T)
  have q := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  have := q₁.1
  have := q₂.1
  have := q₃.1
  have := q₄.1
  have := q.1
  have ht : (t ≫ 𝟙 _) ≫ S.pointsProj T = catElements.proj _ ≫ G :=
    (congrArg (· ≫ S.pointsProj T) (Category.comp_id t)).trans sq.w
  have hθ : (θ₁ ≫ θ₂ ≫ θ₃ ≫ t ≫ 𝟙 _) ≫ S.pointsProj T = catElements.proj φ ≫ G := by
    rw [Category.assoc, Category.assoc, Category.assoc, ht, reassoc_of% h₃.1, reassoc_of% h₂,
      reassoc_of% h₁.1]
  have e₄ k : InfinityCat.IsEquivalence (fibreMapOver G (t ≫ 𝟙 _) ht k) :=
    FurtherNotions.AssociatedMap.isEquivalence_fibreMapOver_of_isPullback sq
      (CatTransfer.isEquivalenceOver_refl _) k
  have e k : fibreMapOver G _ hθ k = fibreMap θ₁ h₁.1 k ≫ fibreMap θ₂ h₂ k ≫
      fibreMap θ₃ h₃.1 k ≫ fibreMapOver G (t ≫ 𝟙 _) ht k := rfl
  refine ⟨_, hθ, fun c h => ?_, fun k => ?_, fun k hk => ?_⟩
  · exact (isCoCartesianEdge_elementsPull G (S.categories ≫ T) _).2
      (h₃.isCoCartesianEdge_app q₃ (hc _ (h₁.isCoCartesianEdge_app q₁ h)))
  · rw [e]
    exact isFullyFaithful_comp_of_quasicategory (h₁.isEquivalence_fibreMap k).isFullyFaithful
      (isFullyFaithful_comp_of_quasicategory (hf k)
        ((h₃.isEquivalence_fibreMap k).comp (e₄ k)).isFullyFaithful)
  · rw [e, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]
    exact (IsFreeCocompletion.comp_left_iff (h₁.isEquivalence_fibreMap k).op).2
      ((hj k hk).comp_right ((h₃.isEquivalence_fibreMap k).comp (e₄ k)).op)

end Supplements

end
