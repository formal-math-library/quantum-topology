import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RestrictedOrbits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UnitColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueTransports

/-!
# The embedding by the orbit of the values of a unit

Let colours have values in a family, let `y` be a module without labels, and let a unit at each set
of new labels have the pullback of `y` as its value.  Then a colour acts on `y` by the value of its
product with the unit.  If this product is the colour itself, the values of colours times the unit
are those of an embedding by the orbit of `y`.

## Main results

* `SatakeTheory.CoarseFunctor.isTransportOf_timesUnit`: the action on `y`.
* `SatakeTheory.CoarseFunctor.exists_orbitEmbedding_timesUnit`: the embedding.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Right adjoints of equivalent maps. -/
theorem exists_rightAdjoint_of_equivalent {A B : SSet.{w}} {f f' : A ⟶ B}
    (h : AreNaturallyEquivalent f f')
    (hf : ∃ (h₁ : Quasicategory A) (h₂ : Quasicategory B)
      (G : (⟨B, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨A, h₁⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk f) G)) :
    ∃ (h₁ : Quasicategory A) (h₂ : Quasicategory B) (G : (⟨B, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨A, h₁⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk f') G) := by
  obtain ⟨h₁, h₂, G, ⟨adj⟩⟩ := hf
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (C := ⟨A, h₁⟩) (D := ⟨B, h₂⟩)
    (f := ObjectProperty.homMk f) (g := ObjectProperty.homMk f') h
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  exact ⟨h₁, h₂, G,
    (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 (a.nonempty_of_isoLeft i)⟩

/-- A transport along a transformation of identities does nothing. -/
theorem equivalent_of_nerveHomotopy {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {t : K ⟶ nerve D} {s e : K ⟶ Y}
    (hq : IsCoCartesianFibration q) (h : IsTransportOf q α t s e) (hF : G = F)
    (hα : ∀ X, HEq (α.app X) (𝟙 (F.obj X))) : AreNaturallyEquivalentOver q s e := by
  obtain ⟨H, hH, hH'⟩ := h
  refine IsTransportOf.equivalent_of_id (F := F) hq (t := t) ⟨H, hH.trans ?_, hH'⟩
  exact congrArg (_ ≫ ·) (nerveHomotopy_congr rfl hF hα)

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧
          IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
  {P : newColours r ⟶ relabelled q} (hP : P ≫ pullback.snd _ _ = pullback.snd _ _)
  (hPc : ∀ e, IsCoCartesianEdge (pullback.snd r _) e → IsCoCartesianEdge (pullback.snd q _)
    (P.app _ e)) {κ : newColours r ⟶ R}
  (hPκ : AreNaturallyEquivalentOver r (P ≫ pullback.fst _ _ ≫ col) κ)
  {one : nerve (LabelledOperator.proj.{w}.Fiber (PlainOperator.moduleObject 0)) ⟶ newColours r}
  {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  (hy : IsTransportOf q
    (Functor.whiskerLeft Functor.Fiber.fiberInclusion LabelledOperator.toRelabel) (𝟙 _)
    (SSet.const y ≫ (fibre q _).ι) (one ≫ P ≫ pullback.fst _ _))
  {beside : R ⟶ E} (hb : beside ≫ q = r ≫ nerveMap PlainOperator.besideModule)
  (hbc : AreNaturallyEquivalentOver r (beside ≫ col) (𝟙 R))
  {m : R ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w})}
  (hm : IsTransportOf q PlainOperator.forgetColours r beside (m ≫ (fibre q _).ι))
  (hmy : AreNaturallyEquivalent m (SSet.const y))
  {b e T : newColours r ⟶ newColours r}
  (h₁ : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours))
    LabelledOperator.forgetFree (pullback.snd _ _) b
      (pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one))
  (hbκ : AreNaturallyEquivalentOver r (b ≫ κ) (pullback.fst _ _))
  (h₂ : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) LabelledOperator.actFree
      (pullback.snd _ _) b e)
  (h₃ : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours))
    LabelledOperator.toAtLabels (pullback.snd _ _) T e)

include hq hr hcol hcc hid hP hPc hPκ hy hb hbc hm hmy h₁ hbκ h₂ h₃

/-- **Colours times a unit act on the values of the unit** as colours act on these. -/
theorem isTransportOf_timesUnit : IsTransportOf q LabelledOperator.act (pullback.snd _ _)
    (pullback.fst r (nerveMap LabelledOperator.colours) ≫ beside) (T ≫ P ≫ pullback.fst _ _) := by
  have := hq.1
  have := hr.1
  have sE := IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w})
  -- values of transports of colours
  have key : ∀ {F G : LabelledOperator.{w} ⥤ LabelledOperator.{w}} {α : F ⟶ G}
      {t : newColours r ⟶ nerve LabelledOperator.{w}} {s e : newColours r ⟶ newColours r},
      IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) α t s e →
        IsTransportOf q (Functor.whiskerRight α LabelledOperator.relabel) t
          (s ≫ P ≫ pullback.fst _ _) (e ≫ P ≫ pullback.fst _ _) := fun h => by
    have h' := (h.comp_over hP hPc).comp_right (q' := q) pullback.condition fun e he =>
      hq.isCoCartesianEdge_app_of_isPullback sE he
    simpa only [Category.assoc] using h'
  have hs₀ : (pullback.fst r (nerveMap LabelledOperator.colours) ≫ beside) ≫ q =
      pullback.snd _ _ ≫ nerveMap (LabelledOperator.freeLabels ⋙ LabelledOperator.proj) := by
    rw [Category.assoc, hb, pullback.condition_assoc]
    rfl
  obtain ⟨z, hz⟩ := exists_isTransportOf hq
    (Functor.whiskerLeft LabelledOperator.freeLabels LabelledOperator.toRelabel) _ _ hs₀
  have hzb : AreNaturallyEquivalentOver q z (b ≫ P ≫ pullback.fst _ _) := by
    obtain ⟨z', hz'⟩ := exists_isTransportOf hq
      (Functor.whiskerRight LabelledOperator.forgetFree LabelledOperator.relabel) z _ hz.comp_eq
    refine areNaturallyEquivalentOver_of_isTransportOf (δ := Functor.whiskerRight
      LabelledOperator.forgetFree LabelledOperator.relabel) hcol hq hr hcc
      (fun d => ?_) hz' (key h₁) ?_ ?_
    · exact hid (LabelledOperator.relabel.map (LabelledOperator.freeLabels.obj d).toModuleAlone)
        (fun _ => rfl) Function.bijective_id
    · have h := hz.comp_right hcol hcc
      have hα : Functor.whiskerRight (Functor.whiskerLeft LabelledOperator.freeLabels.{w}
          LabelledOperator.toRelabel) PlainOperator.colours = 𝟙 (LabelledOperator.freeLabels ⋙
            LabelledOperator.proj ⋙ PlainOperator.colours) := NatTrans.ext (funext fun _ => rfl)
      have h' : IsTransportOf r (𝟙 (LabelledOperator.freeLabels ⋙ LabelledOperator.proj ⋙
        PlainOperator.colours)) _ _ _ := hα ▸ h
      refine CatTransfer.areNaturallyEquivalentOver_trans hr
        (CatTransfer.areNaturallyEquivalentOver_symm hr (h'.equivalent_of_id hr)) ?_
      have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
        (pullback.fst r (nerveMap LabelledOperator.colours)) hbc
      have e₂ := CatTransfer.areNaturallyEquivalentOver_comp_left b hPκ
      rw [Category.comp_id] at e₁
      simp only [Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_trans hr e₁
        (CatTransfer.areNaturallyEquivalentOver_symm hr
          (CatTransfer.areNaturallyEquivalentOver_trans hr e₂ hbκ))
    · have h := hz.comp hq.1 hz'
      rw [Functor.whiskerLeft_comp_whiskerRight] at h
      have k₁ : IsTransportOf q (Functor.whiskerRight LabelledOperator.forgetFree
          LabelledOperator.proj) (pullback.snd _ _)
            (pullback.fst r (nerveMap LabelledOperator.colours) ≫ beside)
            (pullback.fst r (nerveMap LabelledOperator.colours) ≫ m ≫ (fibre q _).ι) :=
        ((hm.comp_left _).of_eq pullback.condition rfl rfl).whiskerLeft
      have k₂ : IsTransportOf q (Functor.whiskerLeft (LabelledOperator.onlyLabels ⋙
          Functor.Fiber.fiberInclusion) LabelledOperator.toRelabel)
            (pullback.snd r (nerveMap LabelledOperator.colours))
            (pullback.fst r (nerveMap LabelledOperator.colours) ≫ SSet.const y ≫ (fibre q _).ι)
            ((pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one) ≫ P ≫
              pullback.fst _ _) := by
        have h' := hy.comp_left (pullback.snd r (nerveMap LabelledOperator.colours) ≫
          nerveMap LabelledOperator.onlyLabels)
        exact (h'.of_eq (t' := pullback.snd r _ ≫ nerveMap LabelledOperator.onlyLabels)
          (Category.comp_id _) rfl (by simp only [Category.assoc])).whiskerLeft
      have k₃ : AreNaturallyEquivalentOver q (pullback.fst r (nerveMap LabelledOperator.colours) ≫
          m ≫ (fibre q _).ι) (pullback.fst r (nerveMap LabelledOperator.colours) ≫
            SSet.const y ≫ (fibre q _).ι) :=
        CatTransfer.areNaturallyEquivalentOver_comp_left _ hmy.comp_fibre_ι
      exact h.equivalent hq ((k₁.congr_right hq k₃).comp hq.1 k₂)
        (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have h₄ := (hz.congr_right hq hzb).comp hq.1 (key h₂)
  rw [LabelledOperator.toRelabel_comp_actFree] at h₄
  obtain ⟨w, hw⟩ := exists_isTransportOf hq LabelledOperator.act _ _ hs₀
  obtain ⟨w', hw'⟩ := exists_isTransportOf hq
    (Functor.whiskerRight LabelledOperator.toAtLabels LabelledOperator.relabel) w _ hw.comp_eq
  have h₅ := (hw.comp hq.1 hw').equivalent hq h₄ (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hF : LabelledOperator.atLabels.{w} ⋙ LabelledOperator.relabel = LabelledOperator.relabel :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f =>
      (LabelledOperator.relabelMap_mapLabelled f).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hid' : ∀ {s e : newColours r ⟶ E}, IsTransportOf q (Functor.whiskerRight
      LabelledOperator.toAtLabels LabelledOperator.relabel) (pullback.snd _ _) s e →
        AreNaturallyEquivalentOver q s e := fun h =>
    equivalent_of_nerveHomotopy hq h hF fun X =>
      heq_of_eq (LabelledOperator.relabelMap_toLabelled X)
  exact hw.congr_right hq (CatTransfer.areNaturallyEquivalentOver_trans hq (hid' hw')
    (CatTransfer.areNaturallyEquivalentOver_trans hq h₅
      (CatTransfer.areNaturallyEquivalentOver_symm hq (hid' (key h₃)))))

variable (hR : ∀ X : LabelledOperator.{w},
    ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm X.operator.points))
      (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
          IsEquivalence (CartesianMonoidalCategory.lift T T'))
  (hκ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
    (pullback.snd _ _) (pullback.fst _ _) κ)
  (hadj : ∀ X : LabelledOperator.{w}, ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
    (G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap P hP (nerveEquiv.symm X.moduleAlone))) G))
  (hT : T ≫ pullback.snd _ _ = pullback.snd _ _)
  (hTc : ∀ e, IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e →
      IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) (T.app _ e))
  (hTid : ∀ X : LabelledOperator.{w}, AreNaturallyEquivalent
    (fibreMap T hT (nerveEquiv.symm X.moduleAlone)) (𝟙 _))

include hR hκ hadj hTc hTid

omit hb hbc hm hmy in
/-- **The embedding by the values of a unit**, if colours times the unit are these colours. -/
theorem exists_orbitEmbedding_timesUnit : ∃ Y : OrbitEmbedding q r col y, Y.orbit = T ≫ P := by
  obtain ⟨beside, hb, hbe, hbc, H, m, hH, hH₀, hH₁, hHe, hm⟩ :=
    exists_constantModule hcol rfl PlainOperator.forgetColours hq hr hcc
      (fun c => hid (PlainOperator.forgetColours.app c) (fun _ => rfl) Function.bijective_id) y
  have hPT := isTransportOf_timesUnit hq hr hcol hcc hid hP hPc hPκ hy hb hbc
    ⟨H, hH, hH₀, hH₁, hHe⟩ hm h₁ hbκ h₂ h₃
  have hP' : (T ≫ P) ≫ pullback.snd _ _ = pullback.snd _ _ := by rw [Category.assoc, hP, hT]
  have hadj' : ∀ X : LabelledOperator.{w}, ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
      (G : (⟨_, h₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap (T ≫ P) hP' (nerveEquiv.symm X.moduleAlone))) G) :=
    fun X => exists_rightAdjoint_of_equivalent (by
      have := (hq.of_isPullback
        (IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w}))).1
      have := quasicategory_fibre (pullback.snd q (nerveMap LabelledOperator.relabel.{w}))
        (nerveEquiv.symm X.moduleAlone)
      have e := ((hTid X).comp_right (fibreMap P hP (nerveEquiv.symm X.moduleAlone))).symm
      rwa [Category.id_comp] at e) (hadj X)
  obtain ⟨Y, hY⟩ := exists_colourEmbedding hq hr hcol hid hR hP' (fun e he => hPc _ (hTc e he)) hκ
    (by
      rw [Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_trans hr
        (CatTransfer.areNaturallyEquivalentOver_comp_left T hPκ) (timesUnit_kept hκ hr hbκ h₂ h₃))
    hadj'
  refine ⟨⟨Y, beside, hb, hbe _, hbc, m, ⟨H, hH, hH₀, hH₁, hHe⟩, hm, ?_⟩, hY⟩
  rw [hY, Category.assoc]
  exact hPT

end SatakeTheory.CoarseFunctor

end
