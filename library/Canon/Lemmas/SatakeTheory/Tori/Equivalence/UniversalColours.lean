import Canon.Lemmas.SatakeTheory.Tori.Mates.OneColour
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport
import Canon.Lemmas.SatakeTheory.Tori.StrictStructure

/-!
# Universal colours of two embedded families

Let a map between two families that are embedded in the sections of colours agree with their
embeddings.  Then it carries the universal colours of an object to those of its image, for all
modules with labels: these are the values of the sections at the labels of the module.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.LabelledOperator.atLabels`: a module with labels, these being the new ones.
* `SatakeTheory.ColourEmbedding.relabelledMap`: a map of families on modules with labels.
* `SatakeTheory.ColourEmbedding.equivalent_adjoint`: it carries universal colours to such.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

namespace LabelledOperator

/-- The module with the new labels, which are its own. -/
def atLabels : LabelledOperator.{w} ⥤ LabelledOperator.{w} where
  obj X := labelled X.operator.points X.card
  map f := mapLabelled f
  map_id X := Hom.ext (relabel.map_id X) rfl
  map_comp f g := Hom.ext (relabel.map_comp f g) rfl

/-- The module is pulled back to the new labels. -/
def toAtLabels : 𝟭 LabelledOperator.{w} ⟶ atLabels where
  app X := toLabelled X
  naturality _ _ f := toLabelled_naturality f

/-- The pullback to the new labels does nothing to a module that has them. -/
theorem relabelMap_toLabelled (X : LabelledOperator.{w}) :
    relabelMap (toLabelled X) =
      𝟙 (⟨X.operator.points, MarkedFin.of 0, X.card + 1⟩ : HeckeActionOperad.{w}) :=
  HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
    fun _ _ => Iff.rfl

/-- The pullback to the new labels changes no colours. -/
theorem colours_map_toLabelled_eq_id (X : LabelledOperator.{w}) :
    colours.map (toLabelled X) = 𝟙 (colours.obj X) := by
  have h := withModuleMap_congr (relabelMap_toLabelled X) Function.surjective_id
    Function.surjective_id
  exact h.trans (withModuleMap_id Function.surjective_id)

/-- An operation on modules with new labels, when these are all labels. -/
theorem relabelMap_mapLabelled {X Y : LabelledOperator.{w}} (f : X ⟶ Y) :
    relabelMap (mapLabelled f) = relabelMap f :=
  HeckeActionOperad.Hom.ext_of rfl rfl (fun _ => congrFun Option.map_id _) rfl fun _ _ => Iff.rfl

/-- The colours beside a module do not depend on its labels. -/
theorem atLabels_comp_colours : atLabels.{w} ⋙ colours = colours :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    have h := withModuleMap_congr (relabelMap_mapLabelled f) (Hom.surjective f) (Hom.surjective f)
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The pullback of a module to the new labels, with these labels. -/
theorem whiskerRight_toAtLabels : Functor.whiskerRight toAtLabels.{w} relabel =
    Functor.whiskerLeft atLabels toRelabel :=
  NatTrans.ext (funext fun _ => HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i)
    (fun _ => rfl) rfl fun _ _ => Iff.rfl)

end LabelledOperator

/-- **Maps that keep the coCartesian edges over the arrows of a transformation keep transports along
it.** -/
theorem IsTransportOf.comp_keeps {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K Y Y' : SSet.{w}} {q : Y ⟶ nerve O} {q' : Y' ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G}
    {t : K ⟶ nerve D} {s e : K ⟶ Y} (h : IsTransportOf q α t s e) {g : Y ⟶ Y'} (hg : g ≫ q' = q)
    (hc : ∀ X, KeepsTransports q q' g (α.app X)) : IsTransportOf q' α t (s ≫ g) (e ≫ g) := by
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  refine ⟨H ≫ g, by rw [Category.assoc, hg, hH], (Category.assoc _ _ _).symm,
    (Category.assoc _ _ _).symm, fun k => ?_⟩
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective (t.app _ k)
  refine hc X (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) ?_ (hHe k)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, const_comp, ← hX]
  exact component_nerveHomotopy α X

/-- Values at equal arguments. -/
theorem SectionFamily.valueMap_congr {S T E K : SSet.{w}} {t : T ⟶ S} {p : E ⟶ T}
    {f f' : K ⟶ sectionFamily t p} {y y' : K ⟶ T} (hf : f = f') (hy : y = y') (h h') :
    valueMap f y h = valueMap f' y' h' := by
  subst hf hy
  rfl

open LabelledOperator

variable {E R : SSet.{w}}

namespace ColourEmbedding

/-- The objects of a family with labels, with these as the new labels. -/
def withLabels (q : E ⟶ nerve PlainOperator.{w}) :
    relabelled q ⟶ (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ nerveMap atLabels)) (show Subcomplex.range _ ≤ _ by
      rintro n _ ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := q) (g := nerveMap LabelledOperator.relabel)) n) x)

/-- The object and its labels. -/
theorem withLabels_ι (q : E ⟶ nerve PlainOperator.{w}) :
    withLabels q ≫ (matchedPairs q (nerveMap LabelledOperator.proj)).ι =
      CartesianMonoidalCategory.lift (pullback.fst q (nerveMap relabel))
        (pullback.snd q (nerveMap relabel) ≫ nerveMap atLabels) :=
  Subcomplex.lift_ι _ _

/-- The labels. -/
theorem withLabels_snd (q : E ⟶ nerve PlainOperator.{w}) :
    withLabels q ≫ (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ snd _ _ =
      pullback.snd q (nerveMap relabel) ≫ nerveMap atLabels := by
  rw [← Category.assoc, withLabels_ι, lift_snd]

/-- The object. -/
theorem withLabels_fst (q : E ⟶ nerve PlainOperator.{w}) :
    withLabels q ≫ (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ fst _ _ =
      pullback.fst q (nerveMap relabel) := by
  rw [← Category.assoc, withLabels_ι, lift_fst]

variable {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col)

/-- The pullback of a module to its labels is a transport. -/
theorem isTransportOf_restrict_withLabels :
    IsTransportOf (pullback.snd q (nerveMap LabelledOperator.relabel)) toAtLabels
      (pullback.snd _ _) (𝟙 _) (withLabels q ≫ Y.restrict) := by
  refine .of_isPullback (IsPullback.of_hasPullback q (nerveMap relabel)) ?_ (Category.id_comp _) ?_
  · rw [whiskerRight_toAtLabels, Category.id_comp, Category.assoc]
    obtain ⟨H, hH, h₀, h₁, hc⟩ := Y.isTransportOf_restrict.comp_left (withLabels q)
    rw [withLabels_snd] at hH
    rw [withLabels_fst] at h₀
    have h : nerveMap atLabels.{w} ▷ Δ[1] ≫ nerveHomotopy toRelabel = _ :=
      nerveMap_whiskerRight_nerveHomotopy atLabels toRelabel
    refine ⟨H, hH.trans ((comp_whiskerRight_assoc (pullback.snd q (nerveMap relabel)) _ Δ[1]
      _).trans (congrArg (pullback.snd q (nerveMap relabel) ▷ Δ[1] ≫ ·) h)), h₀, h₁, hc⟩
  · rw [Category.assoc, Y.restrict_comp]
    rfl

/-- The universal colours of a module with labels are those of its pullback to these. -/
theorem equivalent_adjoint_withLabels (hr : IsCoCartesianFibration r)
    (hkeep : ∀ X : LabelledOperator.{w}, Y.Keeps X.toLabelled) :
    AreNaturallyEquivalentOver r (Y.adjoint ≫ pullback.fst _ _)
      ((withLabels q ≫ Y.restrict) ≫ Y.adjoint ≫ pullback.fst _ _) := by
  have ha : Y.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y.isOver.2.1
  have h := (Y.isTransportOf_restrict_withLabels.comp_keeps ha hkeep).comp_right
    (q' := r) (A := colours) pullback.condition fun e he =>
      hr.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback r (nerveMap colours)) he
  obtain ⟨H, hH, h₀, h₁, hc⟩ := h
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hr).2
    ⟨H, ⟨?_, hc⟩, ?_, ?_⟩
  · have h : nerveHomotopy (Functor.whiskerRight toAtLabels.{w} colours) =
        fst _ _ ≫ nerveMap colours := by
      rw [← nerveHomotopy_id]
      exact nerveHomotopy_congr rfl atLabels_comp_colours fun X =>
        heq_of_eq (colours_map_toLabelled_eq_id X)
    rw [hH, h, whiskerRight_fst_assoc, Category.assoc, pullback.condition,
      reassoc_of% ha]
  · rw [h₀, Category.id_comp]
  · rw [h₁, Category.assoc]

/-- The value of a section over a module with labels at these. -/
def valueAtLabels (r : R ⟶ nerve FactorisationOperad.{w}) :
    relabelled (SectionFamily.proj (nerveMap LabelledOperator.proj)
      (pullback.snd r (nerveMap colours))) ⟶ newColours r :=
  SectionFamily.valueMap (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap atLabels)
    pullback.condition

/-- A map of families on the modules with the new labels. -/
def relabelledMap {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
    {q₂ : E₂ ⟶ nerve PlainOperator.{w}} (Φ : E₁ ⟶ E₂) (hΦ : Φ ≫ q₂ = q₁) :
    relabelled q₁ ⟶ relabelled q₂ :=
  pullback.lift (pullback.fst _ _ ≫ Φ) (pullback.snd _ _)
    (by rw [Category.assoc, hΦ, pullback.condition])

/-- The value of the section of an object at its labels. -/
theorem relabelledMap_map_valueAtLabels :
    relabelledMap Y.map Y.map_proj ≫ valueAtLabels r = withLabels q ≫ Y.restrict ≫ Y.adjoint := by
  have h₁ : relabelledMap Y.map Y.map_proj ≫ pullback.fst _ _ =
      pullback.fst q (nerveMap relabel) ≫ Y.map := pullback.lift_fst _ _ _
  have h₂ : relabelledMap Y.map Y.map_proj ≫ pullback.snd _ _ ≫ nerveMap atLabels =
      pullback.snd q (nerveMap relabel) ≫ nerveMap atLabels := by
    rw [relabelledMap, pullback.lift_snd_assoc]
  have h : (pullback.fst q (nerveMap relabel) ≫ Y.map) ≫ SectionFamily.proj _ _ =
      (pullback.snd q (nerveMap relabel) ≫ nerveMap atLabels) ≫ nerveMap LabelledOperator.proj := by
    rw [Category.assoc, Y.map_proj]
    exact pullback.condition
  refine (SectionFamily.valueMap_congr (f := relabelledMap Y.map Y.map_proj ≫ pullback.fst _ _)
    h₁ h₂ (h₁ ▸ h₂ ▸ h) h).trans ?_
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  have hz : ((pullback.fst q (nerveMap relabel)).app n z,
      (pullback.snd q (nerveMap relabel) ≫ nerveMap atLabels).app n z) ∈
        (matchedPairs q (nerveMap LabelledOperator.proj)).obj n := ((withLabels q).app n z).2
  exact Y.eval_map _ _ hz.symm hz

/-- **The universal colours are kept** by a map between two families that agrees with their maps to
the sections. -/
theorem equivalent_adjoint (hr : IsCoCartesianFibration r) {E₁ E₂ : SSet.{w}}
    {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R}
    {col₂ : E₂ ⟶ R} (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)
    (hk₁ : ∀ X : LabelledOperator.{w}, Y₁.Keeps X.toLabelled)
    (hk₂ : ∀ X : LabelledOperator.{w}, Y₂.Keeps X.toLabelled) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (h : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map) :
    AreNaturallyEquivalentOver (pullback.snd r (nerveMap LabelledOperator.colours))
      (relabelledMap Φ hΦ ≫ Y₂.adjoint) Y₁.adjoint := by
  have := hr.1
  have hr' : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := SectionFamily.innerFibration_proj (π := LabelledOperator.proj) hr'.1
  have a₁ : Y₁.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y₁.isOver.2.1
  have a₂ : Y₂.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y₂.isOver.2.1
  refine Tori.areNaturallyEquivalentOver_of_fst ?_ (by
    rw [Category.assoc, a₂, a₁, relabelledMap, pullback.lift_snd])
  -- the values at the labels
  have h₁ : AreNaturallyEquivalentOver (pullback.snd _ (nerveMap relabel))
      (relabelledMap Φ hΦ ≫ relabelledMap Y₂.map Y₂.map_proj)
      (relabelledMap Y₁.map Y₁.map_proj) := by
    refine Tori.areNaturallyEquivalentOver_of_fst ?_ ?_
    · have := CatTransfer.areNaturallyEquivalentOver_comp_left
        (pullback.fst q₁ (nerveMap relabel)) h
      simpa only [relabelledMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using
        this
    · simp only [relabelledMap, Category.assoc, pullback.lift_snd]
  have h₂ := areNaturallyEquivalentOver_comp_base (r := r)
    (m := nerveMap atLabels ≫ nerveMap colours) (valueAtLabels r ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ nerveMap colours) (SectionFamily.valueMap_comp _ _ _)) h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (relabelledMap Φ hΦ)
    (Y₂.equivalent_adjoint_withLabels hr hk₂)
  have h₄ := Y₁.equivalent_adjoint_withLabels hr hk₁
  have e₁ := Y₁.relabelledMap_map_valueAtLabels
  have e₂ := Y₂.relabelledMap_map_valueAtLabels
  simp only [Category.assoc, reassoc_of% e₁, reassoc_of% e₂] at h₂ h₃ h₄ ⊢
  exact CatTransfer.areNaturallyEquivalentOver_trans hr h₃
    (CatTransfer.areNaturallyEquivalentOver_trans hr h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hr h₄))

end ColourEmbedding

end SatakeTheory

end
