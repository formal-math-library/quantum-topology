import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.TensorPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RestrictedOrbits

/-!
# The action of a fixed colour, for all labels at once

A colour `C` with labels `Q` gives a map from the modules with labels `J` to those with labels `J`
and `Q`, over the category of all `J`.  It takes the values of colours to those of their tensor
products with `C`, and the pullbacks `F_J` of a module without labels to those of the value `C · F`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.labelledModules`, `SatakeTheory.CoarseFunctor.furtherModules`: the modules
  with labels `J`, or `J` and `Q`.
* `SatakeTheory.CoarseFunctor.exists_colourAction`: the map.
* `SatakeTheory.CoarseFunctor.equivalent_tensor_orbit`: its values on values of colours.
* `SatakeTheory.CoarseFunctor.equivalent_addedLabels`: its values on modules without labels.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- What is carried along an arrow is transported along a constant transformation. -/
theorem Carries.isTransportOf {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K L Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {X X' : O} {f : X ⟶ X'}
    {a : K ⟶ (fibre q (nerveEquiv.symm X) : SSet.{w})}
    {b : K ⟶ (fibre q (nerveEquiv.symm X') : SSet.{w})} (h : Carries q f a b)
    (hF : F = (Functor.const D).obj X) (hG : G = (Functor.const D).obj X')
    (hα : ∀ j, HEq (α.app j) f) (s : L ⟶ K) (t : L ⟶ nerve D) :
    IsTransportOf q α t (s ≫ a ≫ (fibre q _).ι) (s ≫ b ≫ (fibre q _).ι) := by
  obtain ⟨H, ⟨hH, hHe⟩, h₀, h₁⟩ := h
  refine ⟨s ▷ Δ[1] ≫ H, ?_, by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁], fun k => ?_⟩
  · rw [nerveHomotopy_congr (β := (Functor.const D).map f) hF hG hα, nerveHomotopy_const_map,
      Category.assoc, hH, whiskerRight_snd_assoc, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHe _

namespace CoarseFunctor

open NewLabels

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

section Squares

variable {D : Type w} [Category.{0} D] (u : D ⥤ LabelledOperator.{w})

variable (r) in
/-- The colours with given labels among the new colours. -/
theorem exists_isPullback_colours {ν : D ⥤ FactorisationOperad.{w}}
    (h : u ⋙ LabelledOperator.colours = ν) :
    ∃ k : pullback r (nerveMap ν) ⟶ newColours r, k ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      IsPullback k (pullback.snd _ _) (pullback.snd _ _) (nerveMap u) := by
  subst h
  exact exists_isPullback_newColours r u

variable (q) in
/-- The modules with given labels among those with new labels. -/
theorem exists_isPullback_modules :
    ∃ l : pullback q (nerveMap (u ⋙ LabelledOperator.relabel)) ⟶ relabelled q,
      l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        IsPullback l (pullback.snd _ _) (pullback.snd _ _) (nerveMap u) := by
  have h : IsPullback (pullback.fst q (nerveMap (u ⋙ LabelledOperator.relabel))) (pullback.snd _ _)
    q (nerveMap u ≫ nerveMap LabelledOperator.relabel) := IsPullback.of_hasPullback _ _
  exact ⟨_, IsPullback.lift_fst _ _ _ _, .of_right' h (.of_hasPullback _ _)⟩

end Squares

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧
          IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
  {Q : NewLabels.{w} 0} (C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌)

/-- The modules with labels `J`. -/
abbrev labelledModules (q : E ⟶ nerve PlainOperator.{w}) : SSet.{w} :=
  pullback q (nerveMap (alone ⋙ LabelledOperator.relabel))

/-- The modules with labels `J` and `Q`. -/
abbrev furtherModules (q : E ⟶ nerve PlainOperator.{w}) (Q : NewLabels.{w} 0) : SSet.{w} :=
  pullback q (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel))

include hq hr hcol hcc hid

/-- **A fixed colour acts on the modules with labels `J`**, naturally in `J`. -/
theorem exists_colourAction :
    ∃ (x : labelledModules q ⟶ E) (A : labelledModules q ⟶ furtherModules q Q),
      IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel)
        (pullback.snd _ _) x (pullback.fst _ _) ∧
      AreNaturallyEquivalentOver r (x ≫ col) (SSet.const C.1) ∧
      IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) (pullback.snd _ _) x
        (A ≫ pullback.fst _ _) ∧ A ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have hc : (SSet.const C.1 : labelledModules q ⟶ R) ≫ r = pullback.snd q _ ≫
      nerveMap ((followedBy Q ⋙ besideColour ⋙ LabelledOperator.relabel) ⋙
        PlainOperator.colours) := by
    have h : (followedBy Q ⋙ besideColour ⋙ LabelledOperator.relabel) ⋙ PlainOperator.colours =
        (Functor.const _).obj (colour.obj Q) :=
      CategoryTheory.Functor.hext (fun J => rfl) fun J J' f => heq_of_eq (colour.map_id Q)
    refine Eq.trans ?_ ((congrArg (pullback.snd q _ ≫ nerveMap ·) h).trans
      ((congrArg (_ ≫ ·) (nerveMap_const _)).trans (comp_const _ _))).symm
    exact (congrArg (SSet.const C ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  obtain ⟨x, hx, hxc, -⟩ := exists_isTransportOf_of_colours (δ := Functor.whiskerRight
    (forgetBeside Q) LabelledOperator.relabel) hcol hq hr hcc (fun J => hid
      (LabelledOperator.relabel.map ((forgetBeside Q).app J)) (fun _ => rfl) Function.bijective_id)
        hc (pullback.condition (f := q))
  obtain ⟨a, ha⟩ := exists_isTransportOf hq (Functor.whiskerLeft (followedBy Q) actBeside) x _
    hx.start_comp_eq
  exact ⟨x, pullback.lift a _ ha.comp_eq, hx, hxc, by rwa [pullback.lift_fst],
    pullback.lift_snd _ _ _⟩

/-- **The tensor product with a colour acts on the values of colours** as this colour acts on
modules with labels. -/
theorem equivalent_tensor_orbit {Y : ColourEmbedding q r col} (hY : Y.ActsByConvolution)
    {v : pullback r (nerveMap colour) ⟶ newColours r}
    {T : pullback r (nerveMap colour) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
    (hT : IsTensorWithColour r C v T) {x : labelledModules q ⟶ E}
    {A : labelledModules q ⟶ furtherModules q Q}
    (hx : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel)
        (pullback.snd _ _) x (pullback.fst _ _))
    (hxc : AreNaturallyEquivalentOver r (x ≫ col) (SSet.const C.1))
    (ha : IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) (pullback.snd _ _) x
        (A ≫ pullback.fst _ _)) (hA : A ≫ pullback.snd _ _ = pullback.snd _ _)
    {k : pullback r (nerveMap colour) ⟶ newColours r}
    (hk : k ≫ pullback.fst _ _ = pullback.fst _ _)
    (hk' : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap alone)
    {k₁ : pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)) ⟶ newColours r}
    (hk₁ : k₁ ≫ pullback.fst _ _ = pullback.fst _ _)
    (hk₁' : k₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap (followedBy Q ⋙ union ⋙ alone))
    {l : labelledModules q ⟶ relabelled q} (hl : l ≫ pullback.fst _ _ = pullback.fst _ _)
    {l₁ : furtherModules q Q ⟶ relabelled q} (hl₁ : l₁ ≫ pullback.fst _ _ = pullback.fst _ _)
    {F : pullback r (nerveMap colour) ⟶ labelledModules q} (hF : F ≫ l = k ≫ Y.orbit)
    (hF' : F ≫ pullback.snd _ _ = pullback.snd _ _)
    {F₁ : pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)) ⟶
      furtherModules q Q} (hF₁ : F₁ ≫ l₁ = k₁ ≫ Y.orbit)
    (hF₁' : F₁ ≫ pullback.snd _ _ = pullback.snd _ _) :
    AreNaturallyEquivalentOver (pullback.snd _ _) (T ≫ F₁) (F ≫ A) := by
  have := hq.1
  have e₁ : (T ≫ F₁) ≫ pullback.fst _ _ = (T ≫ k₁) ≫ Y.orbit ≫ pullback.fst _ _ := by
    rw [← hl₁, Category.assoc, reassoc_of% hF₁, Category.assoc]
  have e₂ : k ≫ Y.orbit ≫ pullback.fst _ _ = F ≫ pullback.fst _ _ := by
    rw [← hl, reassoc_of% hF]
  refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback q _) hq ?_ ?_
  · rw [Category.assoc, Category.assoc, hF₁', hA, hF', hT.comp_snd]
  rw [e₁]
  refine CatTransfer.areNaturallyEquivalentOver_symm hq ?_
  refine areNaturallyEquivalentOver_orbit_convolve hq hr hcol hcc hid hY (c := SSet.const C.1)
    (x := F ≫ x) (t := pullback.snd r (nerveMap colour)) (hT.isTransportOf_forgetBeside hk hk')
    (hT.equivalent_kept hr Y) ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, hk₁', ← Category.assoc, hT.comp_snd]
  · rw [Category.assoc, hk₁]
    exact hT.convolve.whiskerLeft
  · rw [e₂, ← hF']
    exact hx.comp_left F
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left F hxc
    rwa [comp_const, ← Category.assoc] at h
  · have h := ha.comp_left F
    rwa [hF', ← Category.assoc] at h

omit hr hcol hcc hid in
/-- Modules with the labels `Q` get further labels in front of these. -/
theorem exists_addedLabels : ∃ Ψ : nerve (NewLabels.{w} 0) ⊗ modulesOver q (Q.card + 1) ⟶
      furtherModules q Q,
    IsTransportOf q (addInFront Q) (fst _ _) (snd _ _ ≫ (fibre q _).ι) (Ψ ≫ pullback.fst _ _) ∧
      Ψ ≫ pullback.snd _ _ = fst _ _ := by
  obtain ⟨z, hz⟩ := exists_isTransportOf hq (addInFront Q)
    (snd (nerve (NewLabels.{w} 0)) (modulesOver q (Q.card + 1)) ≫ (fibre q _).ι) (fst _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      ((comp_const _ _).trans ((congrArg (_ ≫ ·) (nerveMap_const _)).trans
        (comp_const _ _)).symm)))
  exact ⟨pullback.lift z _ hz.comp_eq, by rwa [pullback.lift_fst], pullback.lift_snd _ _ _⟩

/-- **Labels are added before or after a fixed colour acts**, naturally in the labels and in the
modules without labels. -/
theorem equivalent_addedLabels {b : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)}
    (hb : IsColourAction q col C (HeckeActionOperad.heckeMap Q.card) b) {x : labelledModules q ⟶ E}
    {A : labelledModules q ⟶ furtherModules q Q}
    (hx : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel)
        (pullback.snd _ _) x (pullback.fst _ _))
    (hxc : AreNaturallyEquivalentOver r (x ≫ col) (SSet.const C.1))
    (ha : IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) (pullback.snd _ _) x
        (A ≫ pullback.fst _ _)) (hA : A ≫ pullback.snd _ _ = pullback.snd _ _)
    {P : nerve (NewLabels.{w} 0) ⊗ modulesOver q 0 ⟶ labelledModules q}
    (hP : IsTransportOf q (Functor.whiskerLeft alone LabelledOperator.toRelabel) (fst _ _)
      (snd _ _ ≫ (fibre q _).ι) (P ≫ pullback.fst _ _)) (hP' : P ≫ pullback.snd _ _ = fst _ _)
    {Ψ : nerve (NewLabels.{w} 0) ⊗ modulesOver q (Q.card + 1) ⟶ furtherModules q Q}
    (hΨ : IsTransportOf q (addInFront Q) (fst _ _) (snd _ _ ≫ (fibre q _).ι)
      (Ψ ≫ pullback.fst _ _)) (hΨ' : Ψ ≫ pullback.snd _ _ = fst _ _) :
    AreNaturallyEquivalentOver (pullback.snd _ _) (P ≫ A) (_ ◁ b ≫ Ψ) := by
  have := hq.1
  obtain ⟨g, hg, hgc, hgb⟩ := hb
  refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback q _) hq ?_ ?_
  · rw [Category.assoc, Category.assoc, hA, hP', hΨ', whiskerLeft_fst]
  rw [Category.assoc, Category.assoc]
  have hF : (followedBy Q ⋙ besideColour) ⋙ LabelledOperator.proj =
      (Functor.const _).obj (⟨colour.obj Q, 0⟩ : PlainOperator.{w}) :=
    CategoryTheory.Functor.hext (fun J => rfl) fun J J' f => heq_of_eq
      ((congrArg PlainOperator.besideModule.map (colour.map_id Q)).trans
        (PlainOperator.besideModule.map_id _))
  refine areNaturallyEquivalentOver_addInFront hq hr hcol hcc hid (Q := Q) (c := SSet.const C.1)
    (t := fst _ _) (x := P ≫ x) (x₀ := snd _ _ ≫ g ≫ (fibre q _).ι)
    (a₀ := snd _ _ ≫ b ≫ (fibre q _).ι) hP ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hP']
    exact hx.comp_left P
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left P hxc
    rwa [comp_const, ← Category.assoc] at h
  · rw [← hP']
    exact ha.comp_left P
  · have h := hg.isTransportOf (α := Functor.whiskerRight (forgetBeside Q) LabelledOperator.proj)
      hF (CategoryTheory.Functor.hext (fun J => rfl) fun J J' f => HEq.rfl) (fun J => HEq.rfl)
        (snd (nerve (NewLabels.{w} 0)) _) (fst _ _)
    rwa [Category.id_comp] at h
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (snd (nerve (NewLabels.{w} 0)) (modulesOver q 0)) hgc
    rwa [comp_const] at h
  · exact hgb.isTransportOf (α := actAlone Q) hF rfl (fun J => HEq.rfl)
        (snd (nerve (NewLabels.{w} 0)) _) (fst _ _)
  · have h := hΨ.comp_left (_ ◁ b)
    rwa [whiskerLeft_fst, whiskerLeft_snd_assoc] at h

omit hr hcol hcc hid in
/-- A module without labels gets the labels `Q` and further ones in front of these. -/
theorem equivalent_giveLabels {u : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)}
    (hu : Carries q (LabelledOperator.toRelabel.app (alone.obj Q)) (𝟙 _) u)
    {P₁ : nerve (NewLabels.{w} 0) ⊗ modulesOver q 0 ⟶ furtherModules q Q}
    (hP₁ : IsTransportOf q (Functor.whiskerLeft (followedBy Q ⋙ union ⋙ alone)
      LabelledOperator.toRelabel) (fst _ _) (snd _ _ ≫ (fibre q _).ι) (P₁ ≫ pullback.fst _ _))
    (hP₁' : P₁ ≫ pullback.snd _ _ = fst _ _)
    {Ψ : nerve (NewLabels.{w} 0) ⊗ modulesOver q (Q.card + 1) ⟶ furtherModules q Q}
    (hΨ : IsTransportOf q (addInFront Q) (fst _ _) (snd _ _ ≫ (fibre q _).ι)
      (Ψ ≫ pullback.fst _ _)) (hΨ' : Ψ ≫ pullback.snd _ _ = fst _ _) :
    AreNaturallyEquivalentOver (pullback.snd _ _) (_ ◁ u ≫ Ψ) P₁ := by
  have := hq.1
  refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback q _) hq ?_ ?_
  · rw [Category.assoc, hΨ', whiskerLeft_fst, hP₁']
  have h₁ := hu.isTransportOf (α := giveLabels Q)
    (CategoryTheory.Functor.hext (fun J => rfl) fun J J' f => HEq.rfl) rfl (fun J => HEq.rfl)
      (snd (nerve (NewLabels.{w} 0)) _) (fst _ _)
  have h₂ := hΨ.comp_left (_ ◁ u)
  rw [whiskerLeft_fst, whiskerLeft_snd_assoc] at h₂
  have h := h₁.comp hq.1 h₂
  rw [giveLabels_comp_addInFront, Category.id_comp] at h
  rw [Category.assoc]
  exact h.equivalent hq hP₁ (CatTransfer.areNaturallyEquivalentOver_rfl _)

end CoarseFunctor

end SatakeTheory
