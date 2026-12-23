import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SmallObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FacesOfChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMap

/-!
# The objects of small infinity-categories as representable presheaves

## Main results

* `Supplements.exists_presheafPoints`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace Supplements

/-- A map into a base change is on fibres as fully faithful and as free as into the base change. -/
theorem exists_fibreMapOver {B E V W W₀ : SSet.{1}} {w₀ : W₀ ⟶ B} {p : E ⟶ B} {w : W ⟶ V}
    {f : B ⟶ V} {r : E ⟶ W} (sq : IsPullback r p w f) {θ : W₀ ⟶ E} (hθ : θ ≫ p = w₀)
    (h₀ : ∀ k, Quasicategory (fibre w₀ k)) (h₁ : ∀ k, Quasicategory (fibre p k))
    (h₂ : ∀ k, Quasicategory (fibre w k)) {P : B _⦋0⦌ → Prop}
    (hf : ∀ k, InfinityCat.IsFullyFaithful (fibreMap θ hθ k))
    (hfc : ∀ k, P k → IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMap θ hθ k))) :
    ∃ hθr : (θ ≫ r) ≫ w = w₀ ≫ f,
      (∀ k, InfinityCat.IsFullyFaithful (fibreMapOver f (θ ≫ r) hθr k)) ∧
        ∀ k, P k → IsFreeCocompletion.{0}
          (SSet.opFunctor.map (fibreMapOver f (θ ≫ r) hθr k)) := by
  have hθr : (θ ≫ r) ≫ w = w₀ ≫ f := by rw [Category.assoc, sq.w, reassoc_of% hθ]
  have h (k) : fibreMapOver f (θ ≫ r) hθr k =
      fibreMap θ hθ k ≫ (fibreIsoOfIsPullback sq k).hom := by
    rw [← cancel_mono (fibre w (f.app _ k)).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι]
    rfl
  refine ⟨hθr, fun k => ?_, fun k hk => ?_⟩
  · have := h₀ k
    have := h₁ k
    have := h₂ (f.app _ k)
    rw [h]
    exact isFullyFaithful_comp_of_quasicategory (hf k)
      (isEquivalence_of_isIso (fibreIsoOfIsPullback sq k).hom).isFullyFaithful_mapSpace
  · have := h₁ k
    have := h₂ (f.app _ k)
    rw [h, Functor.map_comp]
    exact (hfc k hk).comp_right (isEquivalence_of_isIso (fibreIsoOfIsPullback sq k).hom).op

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- The map from the objects of small infinity-categories to their presheaves. -/
theorem exists_presheafMap_of_eq (hT : IsOpposite T)
    {D D' : SSet.uliftFunctor.{2, 1}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}}
    (hD : SSet.uliftFunctor.{2, 1}.map (𝟙 CatInftyTimes.{0}) ≫
      CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T = D)
    (hD' : SSet.uliftFunctor.{2, 1}.map (𝟙 CatInftyTimes.{0} ≫ F.functor) ≫
      S.categories ≫ T = D') :
    ∃ (θ : catElements D ⟶ catElements D') (hθ : θ ≫ catElements.proj D' = catElements.proj D),
      (∀ e, IsCoCartesianEdge (catElements.proj D) e →
        IsCoCartesianEdge (catElements.proj D') (θ.app _ e)) ∧
      (∀ k, InfinityCat.IsFullyFaithful (fibreMap θ hθ k)) ∧
      ∀ k, CatInftyTimes.proj.app _ k = NFin.pt 1 →
        IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMap θ hθ k)) := by
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  subst hD hD'
  exact exists_presheafMap F hT (𝟙 CatInftyTimes.{0})

/-- **Representable presheaves.** The objects of small infinity-categories map to those of their
infinity-categories of presheaves, over the presheaf functor. -/
theorem exists_presheafPoints (hT : IsOpposite T) :
    ∃ (θ : smallObjects T ⟶ S.points T) (hθ : θ ≫ S.pointsProj T = smallObjectsProj T ≫ F.functor),
      (∀ e, IsCoCartesianEdge (smallObjectsProj T) e →
        IsCoCartesianEdge (S.pointsProj T) (θ.app _ e)) ∧
      (∀ k, InfinityCat.IsFullyFaithful (fibreMapOver F.functor θ hθ k)) ∧
      ∀ k, CatInftyTimes.proj.app _ k = NFin.pt 1 →
        IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMapOver F.functor θ hθ k)) := by
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  obtain ⟨θ, hθ, hc, hf, hfc⟩ := exists_presheafMap_of_eq F hT
    (D := CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T)
    (D' := SSet.uliftFunctor.{2, 1}.map F.functor ≫ S.categories ≫ T)
    ((congrArg (· ≫ _) (SSet.uliftFunctor.{2, 1}.map_id _)).trans (Category.id_comp _))
    (congrArg (fun t => SSet.uliftFunctor.{2, 1}.map t ≫ S.categories ≫ T) (Category.id_comp _))
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  have hq {K : SSet.{1}} [Quasicategory K] (D : SSet.uliftFunctor.{2, 1}.obj K ⟶ CatInfty.{1})
      (k : K _⦋0⦌) : Quasicategory (fibre (catElements.proj D) k) :=
    (isEquivalence_fibreInclusion D k).2.1
  have sq := isPullback_elementsPull CatObj.forget F.functor (S.categories ≫ T)
  have hc' := isCoCartesianEdge_elementsPull F.functor (S.categories ≫ T)
  obtain ⟨hθr, h⟩ := exists_fibreMapOver sq hθ (hq _) (hq _) (hq _) hf hfc
  exact ⟨_, hθr, fun e he => (hc' _).2 (hc e he), h⟩

end Supplements

end
