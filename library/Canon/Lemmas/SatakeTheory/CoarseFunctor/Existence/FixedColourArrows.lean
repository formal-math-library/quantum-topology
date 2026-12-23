import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ActionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ArrowFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Arrows from tensor products with a fixed colour

Let `s (J)` be the universal colours with labels `J` that have an arrow from their value to a module
`F` without labels, and let `C` be a colour with labels `Q`.  A couniversal arrow from the value
`C · F` to `F` with the labels `Q` gives arrows `s (J) ⊗ C ⟶ s (J + Q)`, natural in `J`, that are
couniversal for the tensor product with `C`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.isColourAction_fibre`: the action of `C` at one set of labels.
* `SatakeTheory.CoarseFunctor.exists_couniversal_family`: the arrows of modules, for all `J`.
* `SatakeTheory.CoarseFunctor.exists_couniversal_tensorSections`: those of universal colours.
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
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

/-- Modules without labels are pulled back to given labels. -/
theorem exists_givenLabels (Y : ColourEmbedding q r col) {D : Type w} [Category.{0} D]
    {u : D ⥤ NewLabels.{w} 0} {ν : D ⥤ LabelledOperator.{w}} (hν : u ⋙ alone = ν)
    {l : pullback q (nerveMap (ν ⋙ LabelledOperator.relabel)) ⟶ relabelled q}
    (hl : l ≫ pullback.fst _ _ = pullback.fst _ _)
    (sl : IsPullback l (pullback.snd _ _) (pullback.snd _ _) (nerveMap ν)) :
    ∃ P : nerve D ⊗ modulesOver q 0 ⟶ pullback q (nerveMap (ν ⋙ LabelledOperator.relabel)),
      P ≫ l = nerveMap u ▷ _ ≫ withLabels (X := PlainOperator.moduleObject 0) (fibre_ι_comp q _) ≫
        Y.restrict ∧ P ≫ pullback.snd _ _ = fst _ _ ∧
      IsTransportOf q (Functor.whiskerLeft ν LabelledOperator.toRelabel) (fst _ _)
        (snd _ _ ≫ (fibre q _).ι) (P ≫ pullback.fst _ _) := by
  subst hν
  have hi := fibre_ι_comp q (nerveEquiv.symm (PlainOperator.moduleObject.{w} 0))
  have w : (nerveMap u ▷ _ ≫ withLabels (X := PlainOperator.moduleObject 0) hi ≫ Y.restrict) ≫
      pullback.snd _ _ = fst _ _ ≫ nerveMap (u ⋙ alone) := by
    rw [Category.assoc, Category.assoc, Y.restrict_comp, withLabels_snd, whiskerRight_fst_assoc]
    rfl
  refine ⟨sl.lift _ _ w, sl.lift_fst _ _ w, sl.lift_snd _ _ w, ?_⟩
  have h := Y.isTransportOf_restrict.comp_left (nerveMap u ▷ _ ≫
    withLabels (X := PlainOperator.moduleObject 0) hi)
  rw [← hl, sl.lift_fst_assoc]
  refine IsTransportOf.whiskerLeft (h.of_eq ?_ ?_ ?_)
  · rw [Category.assoc, withLabels_snd, whiskerRight_fst_assoc]
    rfl
  · rw [Category.assoc, withLabels_fst, whiskerRight_snd_assoc]
  · simp only [Category.assoc]

variable {Q : NewLabels.{w} 0} {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌}

/-- **The action of a fixed colour on the modules with labels `J`**, for one `J`. -/
theorem isColourAction_fibre {x : labelledModules q ⟶ E}
    {A : labelledModules q ⟶ furtherModules q Q}
    (hx : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel)
        (pullback.snd _ _) x (pullback.fst _ _))
    (hxc : AreNaturallyEquivalentOver r (x ≫ col) (SSet.const C.1))
    (ha : IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) (pullback.snd _ _) x
        (A ≫ pullback.fst _ _)) (hA : A ≫ pullback.snd _ _ = pullback.snd _ _) (J : NewLabels.{w} 0)
    {e : (fibre (pullback.snd q (nerveMap (alone ⋙ LabelledOperator.relabel)))
      (nerveEquiv.symm J) : SSet.{w}) ≅ modulesOver q (J.card + 1)}
    (he : e.hom ≫ (fibre q _).ι = (fibre _ _).ι ≫ pullback.fst _ _)
    {e₁ : (fibre (pullback.snd q (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙
      LabelledOperator.relabel))) (nerveEquiv.symm J) : SSet.{w}) ≅
        modulesOver q (J.card + Q.card + 1 + 1)}
    (he₁ : e₁.hom ≫ (fibre q _).ι = (fibre _ _).ι ≫ pullback.fst _ _) :
    IsColourAction q col C (actBeside.app (J, Q))
      (e.inv ≫ fibreMap A hA (nerveEquiv.symm J) ≫ e₁.hom) := by
  let p : modulesOver q (J.card + 1) ⟶ labelledModules q := e.inv ≫ (fibre _ _).ι
  have hp : p ≫ pullback.fst _ _ = (fibre q _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hp' : p ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm J) :=
    (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  have hpx : (p ≫ x) ≫ q =
      SSet.const (nerveEquiv.symm (⟨colour.obj Q, J.card + 1⟩ : PlainOperator.{w})) := by
    rw [Category.assoc, hx.start_comp_eq, reassoc_of% hp']
    exact (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  let g : modulesOver q (J.card + 1) ⟶
      fibre q (nerveEquiv.symm (⟨colour.obj Q, J.card + 1⟩ : PlainOperator.{w})) :=
    Subcomplex.lift (p ≫ x) (range_le_fibre _ _ _ hpx)
  have hg : g ≫ (fibre q _).ι = p ≫ x := Subcomplex.lift_ι _ _
  refine ⟨g, ?_, ?_, ?_⟩
  · exact ((hx.comp_left p).of_eq hp' hg.symm (hp.trans (Category.id_comp _).symm)).carries
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left p hxc
    rwa [comp_const, ← Category.assoc, ← hg, Category.assoc] at h
  · have h : fibreMap A hA (nerveEquiv.symm J) ≫ (fibre _ _).ι = (fibre _ _).ι ≫ A :=
      Subcomplex.lift_ι _ _
    have h' : p ≫ A ≫ pullback.fst _ _ =
        (e.inv ≫ fibreMap A hA (nerveEquiv.symm J) ≫ e₁.hom) ≫ (fibre q _).ι := by
      simp only [p, Category.assoc, he₁, reassoc_of% h]
    exact ((ha.comp_left p).of_eq hp' hg.symm h').carries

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

include hq hr hcol hcc hid

/-- **One couniversal arrow from `C · F`** to `F` with the labels `Q` gives such arrows for all sets
of labels `J`, from the value of `C` at `F` with the labels `J` to `F` with the labels `J` and
`Q`. -/
theorem exists_couniversal_family
    {b u : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)}
    (hb : IsColourAction q col C (HeckeActionOperad.heckeMap Q.card) b)
    {F : (modulesOver q 0) _⦋0⦌} {ε : (mapHo b).obj (HomotopyCategory.mk F) ⟶
      (mapHo u).obj (HomotopyCategory.mk F)} (hε : IsCouniversalAction q col C ε)
    {x : labelledModules q ⟶ E} {A : labelledModules q ⟶ furtherModules q Q}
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
    ∃ κ : nerve (NewLabels.{w} 0) ⊗ Δ[1] ⟶ furtherModules q Q,
      ι₀ ≫ κ = (lift (𝟙 _) (SSet.const F) ≫ P) ≫ A ∧
      ι₁ ≫ κ = lift (𝟙 _) (SSet.const F) ≫ _ ◁ u ≫ Ψ ∧
      κ ≫ pullback.snd _ _ = fst _ _ ≫ 𝟙 _ ∧
      ∀ (k s : (nerve (NewLabels.{w} 0)) _⦋0⦌)
        (z : (fibre (pullback.snd q (nerveMap (alone ⋙ LabelledOperator.relabel))) s :
          SSet.{w}) _⦋0⦌), (lift (𝟙 _) (SSet.const F) ≫ P).app _ k = z.1 →
        ∀ (w) (e : Edge ((fibreMap A hA s).app _ z) w),
          e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ κ) →
          ∀ V, Function.Bijective fun
            g : V ⟶ HomotopyCategory.mk (V := (truncation 2).obj (fibre _ s : SSet.{w})) z =>
            (mapHo (fibreMap A hA s)).map g ≫ HomotopyCategory.homMk e.toTruncated := by
  have := hq.1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q
    (nerveMap (alone ⋙ LabelledOperator.relabel))) hq).1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q
    (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel))) hq).1
  have := quasicategory_fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))
  have := quasicategory_fibre q (nerveEquiv.symm (PlainOperator.moduleObject (Q.card + 1)))
  have : Quasicategory (furtherModules q Q) := quasicategory_of_innerFibration
    (pullback.snd q (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel)))
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq ε
  obtain ⟨κ, κ₀, κ₁, hκ, h⟩ := exists_family_of_arrow hA hP' hΨ' (equivalent_addedLabels hq hr hcol
    hcc hid _ hb hx hxc ha hA hP hP' hΨ hΨ') (F := F) (G := u.app _ F) ε
  refine ⟨κ, κ₀, ?_, hκ, fun k s z hz w e he => ?_⟩
  · rw [κ₁, lift_whiskerLeft_assoc, const_comp]
  obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q
    (nerveMap (alone ⋙ LabelledOperator.relabel))) (s := nerveEquiv.symm J)
      (v := nerveEquiv.symm (PlainOperator.moduleObject (J.card + 1))) (ComposableArrows.ext₀ rfl)
  obtain ⟨i₁, hi₁⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q
    (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel)))
      (s := nerveEquiv.symm J) (v := nerveEquiv.symm (PlainOperator.moduleObject
        (J.card + Q.card + 1 + 1))) (ComposableArrows.ext₀ rfl)
  have hJ {M X : SSet.{w}} {n : X ⟶ nerve (NewLabels.{w} 0)} {P : nerve (NewLabels.{w} 0) ⊗ M ⟶ X}
      (hP : P ≫ n = fst _ _) : ∃ p : M ⟶ fibre n (nerveEquiv.symm J),
        p ≫ (fibre n _).ι = lift (SSet.const (nerveEquiv.symm J)) (𝟙 _) ≫ P :=
    ⟨_, Subcomplex.lift_ι _ (range_le_fibre _ _ _ (by rw [Category.assoc, hP, lift_fst]))⟩
  obtain ⟨p, hp⟩ := hJ hP'
  obtain ⟨ψ, hψ⟩ := hJ hΨ'
  refine h k _ z hz w e he i i₁ hp hψ (hε J ?_ ?_ (isColourAction_fibre hx hxc ha hA J hi hi₁))
  · have e : lift (SSet.const (nerveEquiv.symm J)) (𝟙 _) ≫ P ≫ pullback.fst _ _ =
        (p ≫ i.hom) ≫ (fibre q _).ι := by rw [Category.assoc, hi, reassoc_of% hp]
    exact ((hP.comp_left _).of_eq (lift_fst _ _) (lift_snd_assoc _ _ _) e).carries
  · have e : lift (SSet.const (nerveEquiv.symm J)) (𝟙 _) ≫ Ψ ≫ pullback.fst _ _ =
        (ψ ≫ i₁.hom) ≫ (fibre q _).ι := by rw [Category.assoc, hi₁, reassoc_of% hψ]
    exact ((hΨ.comp_left _).of_eq (lift_fst _ _) (lift_snd_assoc _ _ _) e).carries

/-- **Couniversal arrows from tensor products with a fixed colour.**  The section `S` consists of
the universal colours of `F` with the labels `J`, and `S₁` of those with the labels `J` and `Q`. -/
theorem exists_couniversal_tensorSections {Y : ColourEmbedding q r col} (hY : Y.ActsByConvolution)
    {v : pullback r (nerveMap colour) ⟶ newColours r}
    {T : pullback r (nerveMap colour) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
    (hT : IsTensorWithColour r C v T) {b u : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)}
    (hb : IsColourAction q col C (HeckeActionOperad.heckeMap Q.card) b)
    (hu : Carries q (LabelledOperator.toRelabel.app (alone.obj Q)) (𝟙 _) u)
    {F : (modulesOver q 0) _⦋0⦌} {ε : (mapHo b).obj (HomotopyCategory.mk F) ⟶
      (mapHo u).obj (HomotopyCategory.mk F)} (hε : IsCouniversalAction q col C ε)
    {S : nerve (NewLabels.{w} 0) ⟶ pullback r (nerveMap colour)}
    (hS : S ≫ pullback.fst _ _ = lift (𝟙 _) (SSet.const F) ≫ withLabels (fibre_ι_comp q _) ≫
      Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _) (hS' : S ≫ pullback.snd _ _ = 𝟙 _)
    {S₁ : nerve (NewLabels.{w} 0) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
    (hS₁ : S₁ ≫ pullback.fst _ _ = nerveMap (followedBy Q ⋙ union) ≫ S ≫ pullback.fst _ _)
    (hS₁' : S₁ ≫ pullback.snd _ _ = 𝟙 _) :
    ∃ θ : nerve (NewLabels.{w} 0) ⊗ Δ[1] ⟶
        pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)),
      ι₀ ≫ θ = S ≫ T ∧ AreNaturallyEquivalentOver (pullback.snd _ _) (ι₁ ≫ θ) S₁ ∧
      θ ≫ pullback.snd _ _ = fst _ _ ≫ 𝟙 _ ∧
      ∀ k : (nerve (NewLabels.{w} 0)) _⦋0⦌,
        ∃ (x : (fibre (pullback.snd r (nerveMap colour)) k : SSet.{w}) _⦋0⦌)
          (y : (fibre (pullback.snd r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙
            colour))) k : SSet.{w}) _⦋0⦌)
          (e : Edge ((fibreMap T hT.comp_snd k).app _ x) y), x.1 = S.app _ k ∧
          e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ) ∧
          ∀ z, Function.Bijective fun
            f : HomotopyCategory.mk (V := (truncation 2).obj (fibre _ k : SSet.{w})) z ⟶
              HomotopyCategory.mk x =>
            (mapHo (fibreMap T hT.comp_snd k)).map f ≫ HomotopyCategory.homMk e.toTruncated := by
  have := (IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback r (nerveMap colour.{w})) hr).1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback r
    (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) hr).1
  have hE := IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q (nerveMap (alone ⋙ LabelledOperator.relabel))) hq
  have hE₁ := IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q
    (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel))) hq
  have := hE.1
  have := hE₁.1
  have hqR := quasicategory_of_innerFibration (pullback.snd r (nerveMap colour.{w}))
  have hqR₁ := quasicategory_of_innerFibration
    (pullback.snd r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)))
  have hqE := quasicategory_of_innerFibration
    (pullback.snd q (nerveMap (alone ⋙ LabelledOperator.relabel)))
  have hqE₁ := quasicategory_of_innerFibration
    (pullback.snd q (nerveMap ((followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel)))
  obtain ⟨k, hk, sk⟩ := exists_isPullback_colours r (u := alone.{w}) over_comp_colours
  obtain ⟨k₁, hk₁, sk₁⟩ := exists_isPullback_colours r (u := followedBy Q ⋙ union ⋙ alone.{w})
    (congrArg (followedBy Q ⋙ union ⋙ ·) over_comp_colours)
  obtain ⟨l, hl, sl⟩ := exists_isPullback_modules q alone.{w}
  obtain ⟨l₁, hl₁, sl₁⟩ := exists_isPullback_modules q (followedBy Q ⋙ union ⋙ alone.{w})
  obtain ⟨O, G, adj, hadj, hO, hG, -⟩ :=
    Y.isOver.exists_of_isPullback (C' := ⟨_, hqR⟩) (D' := ⟨_, hqE⟩) sk sl
  obtain ⟨O₁, G₁, adj₁, hadj₁, hO₁, hG₁, -⟩ :=
    Y.isOver.exists_of_isPullback (C' := ⟨_, hqR₁⟩) (D' := ⟨_, hqE₁⟩) sk₁ sl₁
  obtain ⟨x, A, hx, hxc, ha, hA⟩ := exists_colourAction hq hr hcol hcc hid _
  have h := equivalent_tensor_orbit hq hr hcol hcc hid _ hY hT hx hxc ha hA hk sk.w hk₁ sk₁.w hl hl₁
    hO hadj.1 hO₁ hadj₁.1
  obtain ⟨P, hPl, hP', hP⟩ := exists_givenLabels Y
    (CategoryTheory.Functor.id_comp alone.{w}) hl sl
  obtain ⟨P₁, hPl₁, hP₁', hP₁⟩ := exists_givenLabels Y
    (CategoryTheory.Functor.assoc (followedBy Q) union alone) hl₁ sl₁
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_addedLabels hq (Q := Q)
  have hg := equivalent_giveLabels hq hu hP₁ hP₁' hΨ hΨ'
  obtain ⟨κ, κ₀, κ₁, hκ, hβ⟩ :=
    exists_couniversal_family hq hr hcol hcc hid hb hε hx hxc ha hA hP hP' hΨ hΨ'
  have hρ : (lift (𝟙 _) (SSet.const F) ≫ P) ≫ pullback.snd _ _ = 𝟙 _ := by
    rw [Category.assoc, hP', lift_fst]
  obtain ⟨θ, θ₀, θ₁, hθ, hθu⟩ := exists_adjunct_family hadj hadj₁ hT.comp_snd hA h hρ κ₀ κ₁ hκ
    fun k s z hz w e he v => hβ k s z hz w e he _
  have hG' : G.hom ≫ pullback.fst _ _ = l ≫ Y.adjoint ≫ pullback.fst _ _ := by
    rw [← hk, reassoc_of% hG]
    rfl
  have hG₁' : G₁.hom ≫ pullback.fst _ _ = l₁ ≫ Y.adjoint ≫ pullback.fst _ _ := by
    rw [← hk₁, reassoc_of% hG₁]
    rfl
  have eS : (lift (𝟙 _) (SSet.const F) ≫ P) ≫ G.hom = S := by
    refine pullback.hom_ext ?_ ?_
    · rw [hS, Category.assoc, Category.assoc, hG', reassoc_of% hPl, lift_whiskerRight_assoc]
      exact congrArg (fun g => lift g (SSet.const F) ≫ _) (Category.id_comp _)
    · rw [Category.assoc, hadj.2.1, hρ, hS']
  refine ⟨θ, ?_, ?_, hθ, ?_⟩
  · exact θ₀.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) eS))
  · rw [θ₁]
    have h₁ := LanglandsTheory.areNaturallyEquivalentOver_comp_base (r := pullback.snd _ _)
      (m := 𝟙 _) G₁.hom (by rw [hadj₁.2.1, Category.comp_id])
        (CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const F)) hg)
    have eS₁ : (lift (𝟙 _) (SSet.const F) ≫ P₁) ≫ G₁.hom = S₁ := by
      refine pullback.hom_ext ?_ ?_
      · rw [hS₁, hS, Category.assoc, Category.assoc, hG₁', reassoc_of% hPl₁,
          lift_whiskerRight_assoc, comp_lift_assoc]
        exact congrArg (fun g => lift g (SSet.const F) ≫ _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      · rw [Category.assoc, Category.assoc, hadj₁.2.1, hP₁', lift_fst, hS₁']
    rwa [eS₁] at h₁
  · rw [← eS]
    exact hθu

end SatakeTheory.CoarseFunctor
