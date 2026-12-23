import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ImageOfSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FurtherReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# Sheaves over the Ran space at all sets of labels

Let sheaves over the Ran space have the sections of colours of a family of modules without labels.
Then at all non-empty finite sets of labels at once their values are the universal colours of the
modules with these labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.labelledSheaves`: the values of sheaves at sets of labels.
* `SatakeTheory.areNaturallyEquivalentOver_values`: equivalent maps have equivalent values.
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalentOver_labelledSheaves`: the universal colours.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)

noncomputable section

namespace SatakeTheory

/-- Objects of a fibre lie over its point. -/
theorem comp_fibre_ι {M B N : SSet.{w}} {p : M ⟶ B} {s : B _⦋0⦌} (i : N ⟶ fibre p s) :
    (i ≫ (fibre p s).ι) ≫ p = SSet.const s :=
  (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))

/-- **Transport along identities does nothing.** -/
theorem IsTransportOf.equivalent_of_forall_eq {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {t : K ⟶ nerve D} {s e : K ⟶ Y}
    (hq : IsCoCartesianFibration q) (h : IsTransportOf q α t s e)
    (hα : ∀ d, ∃ hd : F.obj d = G.obj d, α.app d = eqToHom hd) :
    AreNaturallyEquivalentOver q s e := by
  obtain rfl : F = G := CategoryTheory.Functor.ext (fun d => (hα d).choose) fun d d' f => by
    have := α.naturality f
    rw [(hα d).choose_spec, (hα d').choose_spec] at this
    rw [← reassoc_of% this]
    simp
  obtain rfl : α = 𝟙 F := NatTrans.ext (funext fun d => (hα d).choose_spec)
  exact h.equivalent_of_id hq

/-- New labels over the module without labels are sets of labels. -/
theorem labelSet_newLabels : NewLabels.toLabelSet.{u} ⋙ newLabels.{u} = 𝟭 _ := by
  have h (J : NewLabels.{u + 1} 0) : ∃ I, newLabels.{u}.obj I = J :=
    ⟨⟨J.card⟩, congrArg (NewLabels.mk J.card) (funext fun i => i.elim0)⟩
  refine Functor.hext (fun J => ?_) fun J J' f => ?_
  · obtain ⟨I, rfl⟩ := h J
    rfl
  · obtain ⟨I, rfl⟩ := h J
    obtain ⟨I', rfl⟩ := h J'
    rfl

/-- Equivalent maps have equivalent values. -/
theorem areNaturallyEquivalentOver_values {R C K L S : SSet.{w}} {r : R ⟶ C} [InnerFibration r]
    {m : K ⟶ C} {ev : S ⊗ K ⟶ R} (hev : ev ≫ r = snd _ _ ≫ m) {f g : L ⟶ S}
    (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalentOver r (f ▷ K ≫ ev) (g ▷ K ≫ ev) := by
  obtain ⟨h, rfl, rfl, hh⟩ := h
  have e (i : (L ⊗ K : SSet.{w}) ⟶ (L ⊗ K) ⊗ Δ[1]) (j : L ⟶ L ⊗ Δ[1])
      (hi : i ≫ fst _ _ = 𝟙 _) (hij : i ≫ fst _ _ ▷ Δ[1] = fst _ _ ≫ j) :
      i ≫ lift (fst _ _ ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ _) ≫ ev = (j ≫ h) ▷ K ≫ ev := by
    rw [comp_lift_assoc, reassoc_of% hij, reassoc_of% hi]
    exact congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  refine areNaturallyEquivalentOver_of_transformation
    (lift (fst _ _ ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ _) ≫ ev) (e _ _ (ι₀_fst _) (ι₀_comp _))
      (e _ _ (ι₁_fst _) (ι₁_comp _)) ?_ fun k => ?_
  · rw [Category.assoc, hev, lift_snd_assoc, Category.assoc, Category.assoc (_ ▷ _), hev,
      whiskerRight_snd_assoc]
  · refine isInvertibleEdge_of_edge_eq ?_ ((hh k.1).map (lift (𝟙 S) (SSet.const k.2) ≫ ev))
    have w := SSet.yonedaEquiv_comp (lift (SSet.const k.1) (𝟙 Δ[1]) ≫ h)
      (lift (𝟙 S) (SSet.const k.2) ≫ ev)
    refine Eq.trans w.symm (congrArg SSet.yonedaEquiv ?_)
    rw [← Category.assoc, ← Category.assoc (lift _ _)]
    refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst,
        lift_whiskerRight_assoc]
      rfl
    · rw [Category.assoc, lift_snd, comp_const, Category.assoc, lift_snd, lift_fst_assoc]
      rfl

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}

/-- Sheaves over the Ran space, at all sets of labels. -/
abbrev labelledSheaves {N : SSet.{u + 1}} (μ : N ⟶ QCoh (ranSpread X BG)) :
    N ⊗ nerve (NewLabels.{u + 1} 0) ⟶ representationFamily X BG :=
  (μ ⊗ₘ nerveMap NewLabels.toLabelSet) ≫ FurtherNotions.ranReading X BG

variable {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {A N : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}} {col : A ⟶ representationFamily X BG}
  (Y : ColourEmbedding q (representationFamily.proj X BG) col)
  (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)))

include ht' in
/-- **Sheaves with the sections of colours of modules** are, at all sets of labels at once, the
universal colours of the modules with these labels. -/
theorem ColourEmbedding.areNaturallyEquivalentOver_labelledSheaves {μ : N ⟶ QCoh (ranSpread X BG)}
    (hμ : Y.HasColourSections ht i μ) :
    AreNaturallyEquivalentOver (representationFamily.proj X BG)
      ((β_ _ _).hom ≫ SatakeTheory.withLabels (comp_fibre_ι i) ≫ Y.restrict ≫ Y.adjoint ≫
        pullback.fst _ _) (labelledSheaves μ) := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  let X₀ : PlainOperator.{u + 1} := PlainOperator.moduleObject 0
  let a : N ⟶ colourSectionsOver (representationFamily.proj X BG) X₀ :=
    i ≫ fibreMap Y.map Y.map_proj _
  let ev₁ : colourSectionsOver (representationFamily.proj X BG) X₀ ⊗ nerve (NewLabels.{u + 1} 0) ⟶
      newColours (representationFamily.proj X BG) :=
    _ ◁ NewLabels.toFibre X₀ ≫ SectionFamily.fibreEval _ _ _
  let ev₂ : lastSections X BG ⊗ nerve (NewLabels.{u + 1} 0) ⟶
      pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X BG) :=
    _ ◁ NewLabels.toFibre X₀ ≫ SectionFamily.fibreEval _ _ _
  have hev {E : SSet.{u + 1}} (p : E ⟶ nerve LabelledOperator.{u + 1}) :
      (_ ◁ NewLabels.toFibre X₀ ≫ SectionFamily.fibreEval (nerveMap LabelledOperator.proj) p
        (nerveEquiv.symm X₀)) ≫ p = snd _ _ ≫ nerveMap (NewLabels.over X₀) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) SectionFamily.fibreEval_comp).trans
      (whiskerLeft_snd_assoc _ _ _))
  have ha : a ≫ (fibre _ _).ι = (i ≫ (fibre _ _).ι) ≫ Y.map :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← Y.whiskerLeft_colourSectionValues (comp_fibre_ι i) ha]
  have e₁ : (β_ _ _).hom ≫ nerve (NewLabels.{u + 1} 0) ◁ a ≫ colourSectionValues _ X₀ =
      (a ▷ _ ≫ ev₁) ≫ pullback.fst _ _ := by
    have e : colourSectionValues (representationFamily.proj X BG) X₀ =
      (β_ _ _).hom ≫ ev₁ ≫ pullback.fst _ _ := rfl
    rw [e, ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
    exact (Category.assoc _ _ _).symm
  have e₃ : (μ ≫ underlyingPullback (markedSpread.toSpread X BG (ULift.{u} (Fin 0))) ≫
      markedColours X BG 0) ▷ _ ≫ ev₂ ≫ pullback.snd _ _ = labelledSheaves μ := by
    have e : markedColours X BG 0 ▷ _ ≫ ev₂ =
        _ ◁ nerveMap (NewLabels.toLabelSet ⋙ labelFiber) ≫ labelledColours X BG 0 := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, l⟩ => ?_
      have w := SectionFamily.app_fibre_eq ((markedColours X BG 0).app n z)
        ((NewLabels.toFibre X₀).app n l)
      have e : ((NewLabels.toFibre X₀).app n l).1 = (nerveMap Functor.Fiber.fiberInclusion).app n
          ((nerveMap (NewLabels.toLabelSet ⋙ labelFiber)).app n l) :=
        (congrArg (fun F : NewLabels.{u + 1} 0 ⥤ NewLabels.{u + 1} 0 =>
          (nerveMap (F ⋙ NewLabels.over X₀)).app n l) labelSet_newLabels).symm
      exact (SectionFamily.eval_congr rfl e w (e ▸ w)).trans (SectionFamily.eval_ofFiber _ _ z _ _)
    have h : labelledColours X BG 0 ≫ pullback.snd _ _ = colourReading X BG 0 :=
      pullback.lift_snd _ _ _
    rw [labelledSheaves, ← colourReading_labelFiber, ← Category.assoc μ, comp_whiskerRight_assoc,
      reassoc_of% e, h]
    rfl
  have e₄ : (i ≫ fibreMap Y.map Y.map_proj _ ≫ fibreMap (SectionFamily.map (toLast ht)
      (pullback.lift_fst _ _ _)) (SectionFamily.map_proj _ _) _) ▷ _ ≫ ev₂ ≫ pullback.snd _ _ =
        (a ▷ _ ≫ ev₁) ≫ t := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, l⟩ => ?_
    refine (congrArg ((pullback.snd (nerveMap LabelledOperator.coloursLast.{u + 1})
      (representationFamily.proj X BG)).app n) (SectionFamily.fibreEval_map (a.app n z)
        ((NewLabels.toFibre X₀).app n l) (pullback.lift_fst _ _ ht.symm))).trans ?_
    have h : toLast ht ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
    exact congrArg (fun f : newColours _ ⟶ _ => f.app n ((a ▷ _ ≫ ev₁).app n (z, l))) h
  have h₁ := ht'.comp_left (a ▷ _ ≫ ev₁)
  have h₂ := areNaturallyEquivalentOver_values (r := representationFamily.proj X BG)
    (ev := ev₂ ≫ pullback.snd _ _) (m := nerveMap (NewLabels.over X₀) ≫ nerveMap _) (by
      have e : ev₂ ≫ pullback.fst _ _ = _ := hev _
      rw [Category.assoc, ← pullback.condition, reassoc_of% e]) hμ
  have e₂ : (a ▷ _ ≫ ev₁) ≫ pullback.snd _ _ = snd _ _ ≫ nerveMap (NewLabels.over X₀) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hev _)).trans (whiskerRight_snd_assoc _ _ _))
  rw [e₃, e₄] at h₂
  rw [e₂] at h₁
  rw [e₁]
  refine CatTransfer.areNaturallyEquivalentOver_trans hr ?_
    (CatTransfer.areNaturallyEquivalentOver_symm hr h₂)
  exact h₁.whiskerLeft.equivalent_of_forall_eq hr fun J => ⟨_, coloursIso_hom_aloneOver J.label⟩

end SatakeTheory

end
