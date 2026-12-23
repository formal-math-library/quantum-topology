import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.FamilySheaves.Setup
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Colimits and maps of families over a span

Over a tuple a family on correspondences consists of coCartesian sections, and the map of families
over a span restricts them along the map of spaces.  So over each tuple it preserves the small
colimits that this restriction preserves.

## Main results

* `SatakeTheory.restriction_toFamily`: the map of families over a span, on sections over a tuple.
* `SatakeTheory.preservesSmallColimits_fibreMapOver_span`: colimits over a tuple.
-/

universe w v

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain vertexBase vertexSections toFamily toFibre
  toLevel tupleFibre)

noncomputable section

namespace SatakeTheory

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂) (σ₀ : ComposableArrows O 0)

/-- The points over the second value of a tuple under those over the first. -/
abbrev spanPoints : partPoints ω₂ (constantChain (σ₀ ⋙ Ψ₂) 0) ⟶
    partPoints ω₁ (constantChain (σ₀ ⋙ Ψ₁) 0) :=
  partPoints.span ι α hω (constantChain σ₀ 0)

include hβ in
/-- They lie over the same base. -/
theorem spanPoints_base :
    spanPoints ι α hω σ₀ ≫ vertexBase ω₁ β₁ (σ₀ ⋙ Ψ₁) = vertexBase ω₂ β₂ (σ₀ ⋙ Ψ₂) :=
  partPoints.span_base ι α hω hβ (constantChain σ₀ 0)

/-- The map of points keeps the levels. -/
theorem span_toLevel (n : ℕ) :
    partPoints.span ι α hω (constantChain σ₀ n) ≫ toLevel ω₁ (σ₀ ⋙ Ψ₁) n =
      toLevel ω₂ (σ₀ ⋙ Ψ₂) n ≫ spanPoints ι α hω σ₀ ▷ Δ[n] := by
  refine (comp_lift _ _ _).trans (Eq.trans ?_ (lift_whiskerRight _ _ _).symm)
  refine congrArg₂ lift
    (partPoints.restrict_span ι α hω (constantChain σ₀ 0) (OrderHom.const _ 0)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SubOperation.levelMap _)
    (partPoints.span_fst ι α hω _)).trans ((Category.assoc _ _ _).trans rfl))

/-- **Over a tuple the map of families over a span restricts sections** along the map of points. -/
theorem restriction_toFamily
    (w : (SSet.const (σ₀ : (nerve O) _⦋0⦌) : vertexSections ω₁ β₁ p (σ₀ ⋙ Ψ₁) ⟶ _) ≫ nerveMap Ψ₁ =
      toFamily ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ correspondenceFamily.proj ω₁ β₁ p) :
    restriction p (spanPoints ι α hω σ₀) (spanPoints_base ι α hω hβ σ₀) ≫
        toFamily ω₂ β₂ p (σ₀ ⋙ Ψ₂) =
      pullback.lift _ _ w ≫ correspondenceFamily.span ι p α hω hβ := by
  ext ⟨⟨n⟩⟩ x
  let x' : Δ[n] ⟶ vertexSections ω₁ β₁ p (σ₀ ⋙ Ψ₁) := SSet.yonedaEquiv.symm x
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ w) (op ⦋n⦌)) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ w) (op ⦋n⦌)) x
  refine Eq.trans ?_ (correspondenceFamily.span_app ι p α hω hβ ((pullback.lift _ _ w).app _ x)
    (constantChain σ₀ n) h₁ ⟨_, LanglandsSpectral.isCorrespondenceSection_toLevel ω₁ β₁ p _ x'⟩
    h₂).symm
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change toLevel ω₂ (σ₀ ⋙ Ψ₂) n ≫ _ ◁ SSet.yonedaEquiv.symm ((restriction p _ _).app _ x) ≫ _ =
    partPoints.span ι α hω (constantChain σ₀ n) ≫ toLevel ω₁ (σ₀ ⋙ Ψ₁) n ≫ _ ◁ x' ≫ _
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    restriction_family, whisker_exchange_assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _ ◁ x' ≫ _) (span_toLevel ι α hω σ₀ n).symm).trans (Category.assoc _ _ _))

/-- A map preserves small colimits if it does so after an equivalence. -/
theorem preservesSmallColimits_of_isEquivalence_comp {X Y Z : SSet.{w}} [Quasicategory Z]
    {e : X ⟶ Y} (he : IsEquivalence e) {f : Y ⟶ Z} (h : PreservesSmallColimits.{v} (e ≫ f)) :
    PreservesSmallColimits.{v} f := by
  obtain ⟨hX, hY, e', h₁, h₂⟩ := id he
  have he' : IsEquivalence e' := ⟨hY, hX, e, h₂.symm, h₁.symm⟩
  have h₃ := h₂.comp_right f
  rw [Category.assoc, Category.id_comp] at h₃
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₃).1
    (PresentableObj.preservesSmallColimits_comp he'.preservesSmallColimits h)

/-- **The map of families over a span preserves the small colimits over a tuple** that restriction
of sections preserves. -/
theorem preservesSmallColimits_fibreMapOver_span [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) [Quasicategory (tupleFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁))]
    [Quasicategory (tupleFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂))]
    (h : PreservesSmallColimits.{v}
      (restriction p (spanPoints ι α hω σ₀) (spanPoints_base ι α hω hβ σ₀))) :
    PreservesSmallColimits.{v} (fibreMapOver (nerveMap Ψ₂) (correspondenceFamily.span ι p α hω hβ)
      (correspondenceFamily.span_proj ι p α hω hβ) σ₀) := by
  let Q := pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)
  let t : (nerve O) _⦋0⦌ := σ₀
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).flip
    (s := t) (v := (σ₀ ⋙ Ψ₁ : ComposableArrows O₁ 0)) rfl
  have : Quasicategory (fibre (correspondenceFamily.proj ω₂ β₂ p) ((nerveMap Ψ₂).app _ t) :
    SSet.{w}) := ‹Quasicategory (tupleFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂))›
  have hι : e.inv ≫ (fibre Q t).ι ≫ pullback.snd _ _ = (fibre _ _).ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  have w : (SSet.const t : vertexSections ω₁ β₁ p (σ₀ ⋙ Ψ₁) ⟶ _) ≫ nerveMap Ψ₁ =
      toFamily ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ correspondenceFamily.proj ω₁ β₁ p := by
    ext ⟨⟨n⟩⟩ x
    rfl
  have key : (toFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ e.inv) ≫ fibreMapOver (nerveMap Ψ₂)
      (correspondenceFamily.span ι p α hω hβ) (correspondenceFamily.span_proj ι p α hω hβ) t =
        restriction p (spanPoints ι α hω σ₀) (spanPoints_base ι α hω hβ σ₀) ≫
          toFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂) := by
    have hf : (toFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ e.inv) ≫ (fibre Q t).ι = pullback.lift _ _ w := by
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, Category.assoc, fibre_ι_comp, SSet.comp_const]
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, hι]
        exact Subcomplex.lift_ι _ _
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₂ β₂ p) _).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans
      ((restriction_toFamily ι p α hω hβ σ₀ w).symm.trans ?_))
    exact (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm
  have := quasicategory_sectionsOver hp.1 (vertexBase ω₂ β₂ (σ₀ ⋙ Ψ₂))
  refine preservesSmallColimits_of_isEquivalence_comp
    ((LanglandsTheory.LevelFibre.isEquivalence_toFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) hp).comp
      (isEquivalence_of_isIso e.inv)) ?_
  rw [key]
  exact PresentableObj.preservesSmallColimits_comp h
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂) hp).preservesSmallColimits

end SatakeTheory
