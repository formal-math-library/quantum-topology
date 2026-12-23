import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.RightCut
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightTensored
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Models.FurtherTheory.WeakEnrichment.Module

/-!
# The simplicial set `M^⊛` of a weak enrichment from the right

A fibration of infinity-operads `r : O ⟶ RM^⊗` is one to `LM^⊗` by the isomorphism that reverses
orders. Its simplicial set `M^⊛` is the infinity-category `rightModuleOfFunctor` of the map of its
part over `N(Δᵒᵖ × [1])` to `N(Δᵒᵖ)`, reversed.

## Main results

* `FurtherTheory.WeakEnrichment.isFibrationOfOperads_rmRevLM`: the reversed fibration.
* `FurtherTheory.WeakEnrichment.exists_rightModuleOfFunctor_iso`: left actions are right actions of
  the reverses.
* `FurtherTheory.WeakEnrichment.existsUnique_rightModule`: the universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (uncurry)
open InfinityCat
open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

noncomputable section

namespace FurtherTheory.WeakEnrichment

variable {O : SSet.{u}}

/-- A fibration of infinity-operads over `RM^⊗` is one over `LM^⊗` after reversal. -/
theorem isFibrationOfOperads_rmRevLM {r : O ⟶ rmNerve.{u}} (hr : IsFibrationOfOperads rmProj r) :
    IsFibrationOfOperads lmProj (r ≫ rmRevLM) := by
  obtain ⟨hiso, hO, hin, -⟩ := hr
  have hw : rmRevLM.{u} ≫ lmProj = rmProj := lmNerveIsoRM.{u}.inv_comp_eq.2 rfl
  have : IsIso rmRevLM.{u} := inferInstanceAs (IsIso lmNerveIsoRM.{u}.inv)
  refine ⟨hiso.comp (isIsofibration_of_isIso _), by rwa [Category.assoc, hw], fun e he => ?_,
    inferInstance⟩
  rw [Category.assoc, hw] at he
  have sq : IsPullback lmNerveIsoRM.{u}.hom lmProj rmProj (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  refine ⟨?_, (isCocartesianEdge_iff _ _).2 (IsCoCartesianEdge.of_isPullback sq ?_)⟩
  · rw [← NatTrans.comp_app_apply, Category.assoc, hw]
    exact (hin e he).1
  · rw [← NatTrans.comp_app_apply, Category.assoc,
      show rmRevLM ≫ lmNerveIsoRM.hom = 𝟙 _ from lmNerveIsoRM.{u}.inv_hom_id, Category.comp_id]
    exact (isCocartesianEdge_iff _ _).1 (hin e he).2

/-- The actions of `A` on `B` from the left are those on the reverse of `B` from the right. -/
theorem exists_rightModuleOfFunctor_iso {A B : SSet.{u}} (q : B ⟶ NDelta.{u} 1) (f : A ⟶ B) :
    ∃ e : leftModuleOfFunctor q f ≅ rightModuleOfFunctor (reversedMonoidal q) f,
      e.hom ≫ rightModuleOfFunctor.toAlgebra _ f = leftModuleOfFunctor.toAlgebra q f ∧
        e.hom ≫ rightModuleOfFunctor.arrow _ f = leftModuleOfFunctor.arrow q f := by
  suffices h : ∀ S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex, S = selfTensored q →
      ∃ e : leftModuleOfFunctor q f ≅ pullback f (S.ι ≫ arrowEnd B 1),
        e.hom ≫ pullback.fst _ _ = leftModuleOfFunctor.toAlgebra q f ∧
          e.hom ≫ pullback.snd _ _ ≫ S.ι = leftModuleOfFunctor.arrow q f from
    h _ ((ModuleReversal.rightSelfTensored_eq_selfTensored _).trans
      (congrArg selfTensored (RightTensored.reversedMonoidal_reversedMonoidal q)))
  rintro S rfl
  exact ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩

/-- The map that sends an object of the construction from the right to its edge of `O`. -/
def rightModuleArrow (r : O ⟶ rmNerve.{u}) :
    rightModuleOfFunctor (reversedMonoidal (totalMap (r ≫ rmRevLM)))
      (algebraInclusion (r ≫ rmRevLM)) ⟶ (ihom (Δ[1] : SSet.{u})).obj O :=
  rightModuleOfFunctor.arrow _ _ ≫
    (ihom (Δ[1] : SSet.{u})).map (pullback.fst (r ≫ rmRevLM) lcutGammaNerve.{u})

/-- The map of the construction from the right to `N(Δᵒᵖ)`. -/
def rightModuleBase (r : O ⟶ rmNerve.{u}) :
    rightModuleOfFunctor (reversedMonoidal (totalMap (r ≫ rmRevLM)))
      (algebraInclusion (r ≫ rmRevLM)) ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  rightModuleOfFunctor.toAlgebra _ _ ≫ pullback.snd _ _

/-- **The universal property of a weak enrichment from the right.**  A map from `K` to the
construction over `N(Δᵒᵖ)` is a map from `Δ[1] × K` to `O` over `RM^⊗` whose edges at the vertices
of `K` are inert. -/
theorem existsUnique_rightModule {r : O ⟶ rmNerve.{u}} (hr : IsFibrationOfOperads rmProj r)
    {K : SSet.{u}} (κ : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ))
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ O) :
    (∃! g : K ⟶ rightModuleOfFunctor (reversedMonoidal (totalMap (r ≫ rmRevLM)))
          (algebraInclusion (r ≫ rmRevLM)),
        g ≫ rightModuleBase r = κ ∧ uncurry (g ≫ rightModuleArrow r) = H) ↔
      H ≫ r = (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ≫ lmRevRM ∧
        ∀ k : K _⦋0⦌, IsInertOver (r ≫ rmProj)
          (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ H)) := by
  have hw : (r ≫ rmRevLM) ≫ lmProj = r ≫ rmProj := by
    rw [Category.assoc, show rmRevLM.{u} ≫ lmProj = rmProj from lmNerveIsoRM.{u}.inv_comp_eq.2 rfl]
  obtain ⟨e, h₁, h₂⟩ := exists_rightModuleOfFunctor_iso (totalMap (r ≫ rmRevLM))
    (algebraInclusion (r ≫ rmRevLM))
  have key := existsUnique_module (isFibrationOfOperads_rmRevLM hr) κ H
  rw [hw] at key
  have hH : H ≫ r ≫ rmRevLM =
      (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ↔
        H ≫ r = (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ≫ lmRevRM := by
    rw [← Category.assoc H, show rmRevLM.{u} = lmNerveIsoRM.{u}.inv from rfl, Iso.comp_inv_eq]
    simp only [Category.assoc]
    rfl
  rw [← hH, ← key]
  have hb : ∀ g : K ⟶ leftModuleOfFunctor _ _, (g ≫ e.hom) ≫ rightModuleBase r =
      g ≫ moduleBase (r ≫ rmRevLM) :=
    fun g => by rw [Category.assoc, rightModuleBase, reassoc_of% h₁]; rfl
  have ha : ∀ g : K ⟶ leftModuleOfFunctor _ _, (g ≫ e.hom) ≫ rightModuleArrow r =
      g ≫ moduleArrow (r ≫ rmRevLM) :=
    fun g => by rw [Category.assoc, rightModuleArrow, reassoc_of% h₂]; rfl
  constructor
  · rintro ⟨g, ⟨hg₁, hg₂⟩, hg⟩
    obtain ⟨g, rfl⟩ : ∃ g', g' ≫ e.hom = g := ⟨g ≫ e.inv, by simp⟩
    rw [hb] at hg₁
    rw [ha] at hg₂
    exact ⟨g, ⟨hg₁, hg₂⟩, fun g' hg' => (cancel_mono e.hom).1
      (hg _ ⟨(hb g').trans hg'.1, (congrArg uncurry (ha g')).trans hg'.2⟩)⟩
  · rintro ⟨g, ⟨hg₁, hg₂⟩, hg⟩
    refine ⟨g ≫ e.hom, ⟨(hb g).trans hg₁, (congrArg uncurry (ha g)).trans hg₂⟩, fun g' hg' => ?_⟩
    obtain ⟨g', rfl⟩ : ∃ g'', g'' ≫ e.hom = g' := ⟨g' ≫ e.inv, by simp⟩
    exact congrArg (· ≫ e.hom) (hg g' ⟨(hb g').symm.trans hg'.1,
      (congrArg uncurry (ha g')).symm.trans hg'.2⟩)

end FurtherTheory.WeakEnrichment
