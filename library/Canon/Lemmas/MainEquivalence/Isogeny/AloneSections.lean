import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.MainEquivalence.Isogeny.AloneLabels

/-!
# Sections of colours from their values for new labels alone

A section of colours over the module without labels is determined by its colours for new labels
alone.  So two functors with the same colours, up to a map of colours, are equivalent.

## Main results

* `SatakeTheory.areNaturallyEquivalent_of_toAloneColours`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement LanglandsTheory Opposite

noncomputable section

namespace SatakeTheory

/-- Equivalent functors have equivalent families of values. -/
theorem areNaturallyEquivalentOver_whiskerLeft {K L S R C : SSet.{w}} {r : R ⟶ C} [InnerFibration r]
    {m : K ⟶ C} {ev : K ⊗ S ⟶ R} (hev : ev ≫ r = fst _ _ ≫ m) {f g : L ⟶ S}
    (h : AreNaturallyEquivalent f g) : AreNaturallyEquivalentOver r (K ◁ f ≫ ev) (K ◁ g ≫ ev) := by
  obtain ⟨φ, h₀, h₁, hφ⟩ := h
  have hι (i : (Δ[1] : SSet.{w}) _⦋0⦌) : lift (𝟙 (K ⊗ L)) (SSet.const i) ≫ (α_ K L Δ[1]).hom =
      K ◁ lift (𝟙 L) (SSet.const i) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  refine areNaturallyEquivalentOver_of_transformation ((α_ K L Δ[1]).hom ≫ K ◁ φ ≫ ev) ?_ ?_ ?_
    fun x => ?_
  · rw [← h₀, whiskerLeft_comp, Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K ◁ φ ≫ ev) (hι _)
  · rw [← h₁, whiskerLeft_comp, Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ K ◁ φ ≫ ev) (hι _)
  · simp [hev]
  · refine isInvertibleEdge_of_edge_eq ?_
      ((hφ x.2).map (lift (SSet.const x.1) (𝟙 S) ≫ ev))
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => ev.app _ (K.map θ.op x.1, _)) (Subsingleton.elim _ _)

variable {N M R₁ R₂ : SSet.{w}} {r₁ : R₁ ⟶ nerve FactorisationOperad.{w}}
  {r₂ : R₂ ⟶ nerve FactorisationOperad.{w}}

/-- **Sections of colours over the module without labels are determined by their colours for new
labels alone**, up to a map `P` of these colours. -/
theorem areNaturallyEquivalent_of_toAloneColours (hr₁ : IsCoCartesianFibration r₁)
    {P : aloneColours r₂ ⟶ aloneColours r₁} (hP : P ≫ pullback.snd _ _ = pullback.snd _ _)
    {a₁ : N ⟶ colourSectionsOver r₁ (PlainOperator.moduleObject 0)}
    {a₂ : N ⟶ colourSectionsOver r₂ (PlainOperator.moduleObject 0)}
    (ha : AreNaturallyEquivalentOver (pullback.snd _ _) (_ ◁ a₁ ≫ toAloneColours r₁)
      (_ ◁ a₂ ≫ toAloneColours r₂ ≫ P))
    {b₁ : M ⟶ colourSectionsOver r₁ (PlainOperator.moduleObject 0)}
    {b₂ : M ⟶ colourSectionsOver r₂ (PlainOperator.moduleObject 0)}
    (hb : AreNaturallyEquivalentOver (pullback.snd _ _) (_ ◁ b₁ ≫ toAloneColours r₁)
      (_ ◁ b₂ ≫ toAloneColours r₂ ≫ P))
    {c : N ⟶ M} (h : AreNaturallyEquivalent a₂ (c ≫ b₂)) : AreNaturallyEquivalent a₁ (c ≫ b₁) := by
  have := hr₁.1
  have hq : IsCoCartesianFibration (pullback.snd r₁ (nerveMap
      (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.colours))) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr₁
  have := hq.1
  have hev : (toAloneColours r₂ ≫ P) ≫ pullback.snd _ _ = fst _ _ ≫ 𝟙 _ := by
    rw [Category.assoc, hP, toAloneColours, pullback.lift_snd, Category.comp_id]
  have h₁ := areNaturallyEquivalentOver_whiskerLeft hev h
  have h₂ := CatTransfer.areNaturallyEquivalentOver_symm hq
    (CatTransfer.areNaturallyEquivalentOver_comp_left (_ ◁ c) hb)
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc] at h₂
  have key := areNaturallyEquivalentOver_comp_base (r := r₁) (pullback.fst _ _) pullback.condition
    (CatTransfer.areNaturallyEquivalentOver_trans hq ha
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂))
  simp only [Category.assoc, toAloneColours, pullback.lift_fst] at key
  exact (SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr₁
    (NewLabels.toFibre (PlainOperator.moduleObject 0))).equivalent key

end SatakeTheory

end
