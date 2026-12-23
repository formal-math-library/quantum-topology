import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ActingColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.FixedColourArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.AdjunctFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Sections of colours and their values with a further label

Let a colour `C` act on modules with couniversal arrows from `C · F` to `F` with the labels of `C`.
Then the universal colours of `F` are the adjuncts, for the tensor product with `C`, of the
universal colours of `F` with these further labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_furtherSections`: the universal colours as adjuncts.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} {Q : NewLabels.{w} 0}
  {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌}
  (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧
          IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))

include hq hr hcc hid

/-- **The universal colours of a module are the adjuncts of those with a further label**, for the
tensor product with a colour whose action has couniversal arrows. -/
theorem exists_furtherSections {Y : ColourEmbedding q r col} (hY : Y.ActsByConvolution)
    {v : pullback r (nerveMap colour) ⟶ newColours r}
    {T : pullback r (nerveMap colour) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
    (hT : IsTensorWithColour r C v T) {h₁ h₂} {G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk T) G}
    (hadj : adj.IsOver (pullback.snd _ _) (pullback.snd _ _)) {F : (modulesOver q 0) _⦋0⦌}
    (hF : ∀ {b u : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)},
      IsColourAction q col C (HeckeActionOperad.heckeMap Q.card) b →
      Carries q (LabelledOperator.toRelabel.app (alone.obj Q)) (𝟙 _) u →
      ∃ ε : (mapHo b).obj (HomotopyCategory.mk F) ⟶ (mapHo u).obj (HomotopyCategory.mk F),
        IsCouniversalAction q col C ε) :
    let s := lift (𝟙 _) (SSet.const ((fibreMap Y.map Y.map_proj _).app _ F)) ≫
      colourSectionValues r (PlainOperator.moduleObject 0)
    ∃ f : nerve (NewLabels.{w} 0) ⟶
        pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)),
      f ≫ pullback.snd _ _ = 𝟙 _ ∧
      AreNaturallyEquivalentOver r (f ≫ pullback.fst _ _)
        (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union) ≫ s) ∧
      AreNaturallyEquivalentOver r s (f ≫ G.hom ≫ pullback.fst _ _) := by
  intro s
  have := hr.1
  have hs : s ≫ r = nerveMap colour := by
    have h := (SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
      (NewLabels.toFibre (PlainOperator.moduleObject.{w} 0))).comp
    rw [Category.assoc, h, lift_fst_assoc]
    exact (Category.id_comp _).trans (congrArg (fun F => nerveMap F) over_comp_colours)
  have := (IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback r (nerveMap colour.{w})) hr).1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback r
    (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) hr).1
  have w : s ≫ r = 𝟙 _ ≫ nerveMap colour := by rw [hs, Category.id_comp]
  have hS := pullback.lift_fst _ _ w
  have hS' := pullback.lift_snd _ _ w
  have w₁ : (nerveMap (followedBy Q ⋙ union) ≫ s) ≫ r =
      𝟙 _ ≫ nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour) := by
    rw [Category.assoc, hs, Category.id_comp]
    rfl
  have hS₁ := pullback.lift_fst _ _ w₁
  have hS₁' := pullback.lift_snd _ _ w₁
  obtain ⟨b, hb⟩ := exists_isColourAction hq hr.1 hcol
    (fun X => hid X.toModule (fun _ => rfl) Function.bijective_id)
    (HeckeActionOperad.heckeMap Q.card) (C := C)
  obtain ⟨u, hu⟩ := exists_carries hq (LabelledOperator.toRelabel.app (alone.obj Q))
    (𝟙 (modulesOver q 0))
  obtain ⟨ε, hε⟩ := hF hb hu
  obtain ⟨θ, θ₀, θ₁, hθ, hθ'⟩ := exists_couniversal_tensorSections hq hr hcol hcc hid hY hT hb hu hε
    (by
      rw [hS, ← Y.whiskerLeft_colourSectionValues (fibre_ι_comp q
        (nerveEquiv.symm (PlainOperator.moduleObject 0))) (a := fibreMap Y.map Y.map_proj _)
          (Subcomplex.lift_ι _ _), lift_whiskerLeft_assoc, SSet.const_comp]) hS'
    (by rw [hS₁, hS]) hS₁'
  have h := areNaturallyEquivalentOver_of_couniversal hadj hS' hθ θ₀ hθ'
  refine ⟨ι₁ ≫ θ, by rw [Category.assoc, hθ, ι₁_fst_assoc], ?_, ?_⟩
  · have h := areNaturallyEquivalentOver_comp_base (r := r) (pullback.fst _ _)
      pullback.condition θ₁
    rwa [hS₁] at h
  · have h := areNaturallyEquivalentOver_comp_base (r := r) (pullback.fst _ _)
      pullback.condition h
    rwa [hS, Category.assoc, Category.assoc] at h

end SatakeTheory.CoarseFunctor

end
