import Canon.Lemmas.SatakeTheory.Tori.ConstantDiagrams
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamiliesOfSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelledPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitFamilies

/-!
# Sections of colours beside a module

A section of colours over an operator is, up to equivalence, a section over the module alone and a
family of colours beside it.  If a family of modules is mapped to the sections of its colours, then
the two parts of the section of an object are the section of its module and its constant colours.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `SatakeTheory.exists_sections_splitting`: the two parts of a section.
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_comp_module` and
  `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_comp_colours`: those of the section of an
  object.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {E R N : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

/-- The sections of colours over an operator. -/
abbrev colourSectionsOver (r : R ⟶ nerve FactorisationOperad.{w}) (X : PlainOperator.{w}) :
    SSet.{w} :=
  fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
    (pullback.snd r (nerveMap LabelledOperator.colours))) (nerveEquiv.symm X)

/-- Their values. -/
abbrev colourSectionValues (r : R ⟶ nerve FactorisationOperad.{w}) (X : PlainOperator.{w}) :
    nerve (NewLabels.{w} X.size) ⊗ colourSectionsOver r X ⟶ R :=
  SectionFamily.values r (nerveMap LabelledOperator.colours) (NewLabels.toFibre X)

theorem quasicategory_colourSectionsOver (hr : IsCoCartesianFibration r) (X : PlainOperator.{w}) :
    Quasicategory (colourSectionsOver r X) :=
  have := (SectionFamily.isCoCartesianFibration_proj (π := LabelledOperator.proj)
    (.of_isPullback (IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours)) hr)).1
  quasicategory_fibre _ _

/-- **Sections of colours over an operator** are a section over the module alone and constant
colours beside it, up to families of these. -/
theorem exists_sections_splitting (hr : IsCoCartesianFibration r)
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T')) (X : PlainOperator.{w}) :
    ∃ (Φ₀ : colourSectionsOver r X ⟶ colourSectionsOver r (PlainOperator.moduleObject X.size))
      (Φ₁ : colourSectionsOver r X ⟶ (ihom (nerve (NewLabels.{w} X.size))).obj
        (fibre r (nerveEquiv.symm X.points) : SSet.{w})),
      IsTransportOf r (Functor.whiskerRight (NewLabels.toModuleAlone X) LabelledOperator.colours)
        (fst _ _) (colourSectionValues r X) (nerve (NewLabels.{w} X.size) ◁ Φ₀ ≫
          colourSectionValues r (PlainOperator.moduleObject X.size)) ∧
      IsTransportOf r (NewLabels.toColours X) (fst _ _) (colourSectionValues r X)
        (_ ◁ Φ₁ ≫ (ihom.ev _).app _ ≫ (fibre r _).ι) ∧ IsEquivalence (lift Φ₀ Φ₁) := by
  have := hr.1
  have := quasicategory_fibre r (nerveEquiv.symm X.points)
  have := quasicategory_colourSectionsOver hr
  refine IsFamilyObject.exists_isEquivalence_lift
    (F := NewLabels.over X ⋙ LabelledOperator.colours)
    (G := NewLabels.over (PlainOperator.moduleObject X.size) ⋙ LabelledOperator.colours) hr
    ?_ ?_ ?_ ?_
  · exact SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
      (NewLabels.toFibre X)
  · exact SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
      (NewLabels.toFibre (PlainOperator.moduleObject X.size))
  · rw [nerveMap_const]
    exact isFamilyObject_const _
  · intro Z
    obtain ⟨T, T', hT, hT', h⟩ := hR ((NewLabels.over X).obj Z)
    have h' := h.iso_comp_iso (Iso.refl _) (β_ _ _)
    rw [Iso.refl_hom, Category.id_comp, lift_braiding_hom] at h'
    exact ⟨T', T, hT', hT, h'⟩

namespace ColourEmbedding

variable (Y : ColourEmbedding q r col)

theorem whiskerLeft_colourSectionValues {X : PlainOperator.{w}} {i : N ⟶ E}
    (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) {a : N ⟶ colourSectionsOver r X}
    (ha : a ≫ (fibre _ _).ι = i ≫ Y.map) :
    nerve (NewLabels.{w} X.size) ◁ a ≫ colourSectionValues r X =
      withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨k, z⟩ => ?_
  have hz : (i.app n z, (nerveMap (NewLabels.over X)).app n k) ∈
    (matchedPairs q (nerveMap LabelledOperator.proj)).obj n := ((withLabels hi).app n (k, z)).2
  have h : (a.app n z).1 = Y.map.app n (i.app n z) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ha n) z
    exact h
  refine congrArg ((pullback.fst r _).app n) ?_
  refine Eq.trans ?_ (Y.eval_map _ _ hz.symm hz)
  exact SectionFamily.eval_congr h rfl
    (hz.symm.trans (congrArg ((SectionFamily.proj _ _).app n) h.symm)) hz.symm

/-- The values at an object over an operator and at its module alone. -/
theorem isTransportOf_value (hr : IsCoCartesianFibration r)
    (hY : ∀ (S : LabelledOperator.{w}) (e : (relabelled q) _⦋1⦌), (pullback.snd q
      (nerveMap LabelledOperator.relabel)).app _ e = ComposableArrows.mk₁ S.toModuleAlone →
        IsCoCartesianEdge (pullback.snd _ _) e →
          IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e)) {X : PlainOperator.{w}}
    {i i₀ : N ⟶ E} (hi : i ≫ q = SSet.const (nerveEquiv.symm X))
    (hi₀ : i₀ ≫ q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject X.size)))
    {H : N ⊗ Δ[1] ⟶ E} (hH : IsCoCartesianTransformation q (nerve.edgeMk X.toModule).edge H)
    (h₀ : ι₀ ≫ H = i) (h₁ : ι₁ ≫ H = i₀) :
    IsTransportOf r (Functor.whiskerRight (NewLabels.toModuleAlone X) LabelledOperator.colours)
      (fst _ _) (withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _)
      (withLabels (X := PlainOperator.moduleObject X.size) hi₀ ≫ Y.restrict ≫ Y.adjoint ≫
        pullback.fst _ _) := by
  obtain ⟨M, hM, hM₀, hM₁, hMe⟩ := exists_withLabels_toModuleAlone hi hi₀ hH h₀ h₁
  have hY' : Y.adjoint ≫ pullback.snd _ _ = pullback.snd _ _ := Y.isOver.2.1
  refine ⟨M ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _, ?_, ?_, ?_, fun k => ?_⟩
  · simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% hY', ← Category.assoc Y.restrict, Y.restrict_comp,
      Category.assoc, reassoc_of% hM, nerveHomotopy_whiskerRight]
  · rw [← hM₀, Category.assoc]
  · rw [← hM₁, Category.assoc]
  · obtain ⟨S, hS⟩ := nerveEquiv.symm.surjective k.1
    let z := SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ M)
    refine hr.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
      (hY ((NewLabels.over X).obj S) (Y.restrict.app _ z) ?_
        (Y.isCoCartesianEdge_restrict z (hMe k)))
    have e := component_nerveHomotopy (NewLabels.toModuleAlone X) S
    rw [hS] at e
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app Y.restrict_comp (op ⦋1⦌)) z).trans
      (Eq.trans ?_ e)
    refine (congrArg (fun φ => SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hM).trans ?_
    rw [lift_whiskerRight_assoc, const_comp]
    rfl

/-- Pulling the module back to other labels changes no colours. -/
theorem areNaturallyEquivalentOver_restrict_colours (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e)) :
    AreNaturallyEquivalentOver r
      ((matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ fst _ _ ≫ col)
      (Y.restrict ≫ pullback.fst _ _ ≫ col) := by
  have := hr.1
  obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := Y.isTransportOf_restrict
  have h : nerveHomotopy LabelledOperator.toRelabel.{w} ≫ nerveMap PlainOperator.colours =
      fst _ _ ≫ nerveMap (LabelledOperator.proj ⋙ PlainOperator.colours) :=
    (nerveHomotopy_whiskerRight _ _).trans ((nerveHomotopy_congr rfl rfl fun _ => HEq.rfl).trans
      (nerveHomotopy_id (LabelledOperator.proj ⋙ PlainOperator.colours)))
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hr).2
    ⟨H ≫ col, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · have w : (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ fst _ _ ≫ q =
        (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ snd _ _ ≫
          nerveMap LabelledOperator.proj :=
      SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => z.2
    rw [Category.assoc, hcol, reassoc_of% hH, h, whiskerRight_fst_assoc, Category.assoc,
      Category.assoc, Category.assoc, hcol, reassoc_of% w]
    rfl
  · exact hcc _ (hHe k)
  · rw [reassoc_of% hH₀]
  · rw [reassoc_of% hH₁]

/-- The colours of the values at an object are those of the object. -/
theorem exists_isTransportOf_value_colours (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e)) {X : PlainOperator.{w}}
    {i : N ⟶ E} (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) :
    ∃ κ, IsTransportOf r (NewLabels.toColours X) (fst _ _)
        (withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _) κ ∧
      AreNaturallyEquivalentOver r κ (snd _ _ ≫ i ≫ col) := by
  have hY' : Y.adjoint ≫ pullback.snd _ _ = pullback.snd _ _ := Y.isOver.2.1
  refine ⟨withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ Y.kept, ?_, ?_⟩
  · have h := Y.isTransportOf_kept.comp_left (withLabels hi ≫ Y.restrict ≫ Y.adjoint)
    simp only [Category.assoc] at h
    rw [hY', Y.restrict_comp, withLabels_snd] at h
    obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := h
    refine ⟨H, ?_, hH₀, hH₁, hHe⟩
    rw [hH, comp_whiskerRight_assoc, nerveMap_whiskerRight_nerveHomotopy]
    rfl
  · have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (withLabels hi ≫ Y.restrict)
      Y.adjoint_kept
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (withLabels hi)
      (Y.areNaturallyEquivalentOver_restrict_colours hr hcol hcc)
    have e := congrArg (· ≫ col) (withLabels_fst hi)
    simp only [Category.assoc] at e h₁ h₂
    rw [e] at h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans hr h₁
      (CatTransfer.areNaturallyEquivalentOver_symm hr h₂)

section Splitting

variable {X : PlainOperator.{w}}
  {Φ₀ : colourSectionsOver r X ⟶ colourSectionsOver r (PlainOperator.moduleObject X.size)}
  {Φ₁ : colourSectionsOver r X ⟶ (ihom (nerve (NewLabels.{w} X.size))).obj
    (fibre r (nerveEquiv.symm X.points) : SSet.{w})} {i i₀ : N ⟶ E}
  (hi : i ≫ q = SSet.const (nerveEquiv.symm X)) {a : N ⟶ colourSectionsOver r X}
  (ha : a ≫ (fibre _ _).ι = i ≫ Y.map)

include hi ha

/-- The part over the module alone of the section of an object. -/
theorem areNaturallyEquivalent_comp_module (hr : IsCoCartesianFibration r)
    (hY : ∀ (S : LabelledOperator.{w}) (e : (relabelled q) _⦋1⦌), (pullback.snd q
      (nerveMap LabelledOperator.relabel)).app _ e = ComposableArrows.mk₁ S.toModuleAlone →
        IsCoCartesianEdge (pullback.snd _ _) e →
          IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e))
    (hΦ : IsTransportOf r
      (Functor.whiskerRight (NewLabels.toModuleAlone X) LabelledOperator.colours)
      (fst _ _) (colourSectionValues r X) (nerve (NewLabels.{w} X.size) ◁ Φ₀ ≫
        colourSectionValues r (PlainOperator.moduleObject X.size)))
    (hi₀ : i₀ ≫ q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject X.size)))
    {a₀ : N ⟶ colourSectionsOver r (PlainOperator.moduleObject X.size)}
    (ha₀ : a₀ ≫ (fibre _ _).ι = i₀ ≫ Y.map)
    {H : N ⊗ Δ[1] ⟶ E} (hH : IsCoCartesianTransformation q (nerve.edgeMk X.toModule).edge H)
    (h₀ : ι₀ ≫ H = i) (h₁ : ι₁ ≫ H = i₀) : AreNaturallyEquivalent (a ≫ Φ₀) a₀ := by
  have := hr.1
  have hF := SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
    (NewLabels.toFibre (PlainOperator.moduleObject X.size))
  refine hF.equivalent ?_
  have h := hΦ.comp_left (nerve (NewLabels.{w} X.size) ◁ a)
  have h' := Y.isTransportOf_value hr hY hi hi₀ hH h₀ h₁
  rw [← Y.whiskerLeft_colourSectionValues hi ha, ← Y.whiskerLeft_colourSectionValues hi₀ ha₀] at h'
  rw [whiskerLeft_fst, ← whiskerLeft_comp_assoc] at h
  exact h.equivalent hr h' (CatTransfer.areNaturallyEquivalentOver_rfl _)

/-- The constant colours in the section of an object are those of the object. -/
theorem areNaturallyEquivalent_comp_colours (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hΦ : IsTransportOf r (NewLabels.toColours X) (fst _ _) (colourSectionValues r X)
      (_ ◁ Φ₁ ≫ (ihom.ev _).app _ ≫ (fibre r _).ι))
    {c : N ⟶ (fibre r (nerveEquiv.symm X.points) : SSet.{w})} (hc : c ≫ (fibre r _).ι = i ≫ col) :
    AreNaturallyEquivalent (a ≫ Φ₁) (c ≫ constFunctor _ _) := by
  have := hr.1
  refine (isFamilyObject_const (K := nerve (NewLabels.{w} X.size)) (r := r)
    (nerveEquiv.symm X.points)).equivalent ?_
  have h := hΦ.comp_left (nerve (NewLabels.{w} X.size) ◁ a)
  obtain ⟨κ, hκ, hκc⟩ := Y.exists_isTransportOf_value_colours hr hcol hcc hi
  rw [← Y.whiskerLeft_colourSectionValues hi ha] at hκ
  rw [whiskerLeft_fst, ← whiskerLeft_comp_assoc] at h
  have h' := CatTransfer.areNaturallyEquivalentOver_trans hr
    (h.equivalent hr hκ (CatTransfer.areNaturallyEquivalentOver_rfl _)) hκc
  have e := congrArg (· ≫ (fibre r (nerveEquiv.symm X.points)).ι)
    (whiskerLeft_constFunctor_ev (K := nerve (NewLabels.{w} X.size)) c)
  have e' : (snd (nerve (NewLabels.{w} X.size)) _ ≫ c) ≫ (fibre r (nerveEquiv.symm X.points)).ι =
      snd _ _ ≫ i ≫ col := (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hc)
  exact ((Category.assoc _ _ _).symm.trans (e.trans e')) ▸ h'

end Splitting

end ColourEmbedding

end SatakeTheory
