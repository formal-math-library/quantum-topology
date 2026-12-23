/-
The central structure of a model of gluing data.
-/
import Canon.Lemmas.TensorCat.GradedCover
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelLineators

/-!
# The central structure of a model

The exchange isomorphisms of the components of a model extend to half-braidings of all objects of
the extension with the trivial component.

* `TensorCat.ModuleGluingData.Model.central`: the central structure.
* `TensorCat.ModuleGluingData.Model.central_β_incl`: at an object of the trivial component given
  as `ι b` it is `exchange X b`.
* `TensorCat.ModuleGluingData.Model.central_β_comp`: on the component of degree `g` that is
  `exchangeIso`, the inverse right lineator followed by the left one.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal GradedExtension

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G] {D : ModuleGluingData C G}

namespace ModuleGluingData.Model

variable (P : D.Model)

/-- The components of a model cover its grading. -/
theorem isCover : P.extension.grading.IsCover P.compFunctor where
  full g := P.comp_full g
  mem g m := (P.comp_essImage g _).2 (Functor.obj_mem_essImage _ m)
  exists_iso g X hX := (P.comp_essImage g X).1 hX

/-- The exchange with an object of `C` extends to all objects. -/
theorem exists_exchange (b : C.carrier) :
    ∃ T : tensorRight (P.extension.incl.obj b) ≅ tensorLeft (P.extension.incl.obj b),
      ∀ g m, T.hom.app ((P.compFunctor g).obj m) = (P.exchangeIso g m b).hom :=
  P.isCover.exists_natIso (tensorRight (P.extension.incl.obj b))
    (tensorLeft (P.extension.incl.obj b)) (fun g m => P.exchangeIso g m b)
    fun g {_ _} f => P.exchangeIso_naturality_left g f b

/-- The exchange of any object with an object of `C`. -/
def exchange (X : P.extension.total.carrier) (b : C.carrier) :
    X ⊗ P.extension.incl.obj b ≅ P.extension.incl.obj b ⊗ X :=
  (P.exists_exchange b).choose.app X

/-- On a component it is the exchange given by the lineators. -/
theorem exchange_comp (g : G) (m : (D.module g).revBimod.carrier) (b : C.carrier) :
    (P.exchange ((P.compFunctor g).obj m) b).hom = (P.exchangeIso g m b).hom :=
  (P.exists_exchange b).choose_spec g m

theorem exchange_naturality_left {X Y : P.extension.total.carrier} (f : X ⟶ Y) (b : C.carrier) :
    f ▷ P.extension.incl.obj b ≫ (P.exchange Y b).hom =
      (P.exchange X b).hom ≫ P.extension.incl.obj b ◁ f :=
  (P.exists_exchange b).choose.hom.naturality f

theorem exchange_naturality_left_assoc {X Y Z : P.extension.total.carrier} (f : X ⟶ Y)
    (b : C.carrier) (h : P.extension.incl.obj b ⊗ Y ⟶ Z) :
    f ▷ P.extension.incl.obj b ≫ (P.exchange Y b).hom ≫ h =
      (P.exchange X b).hom ≫ P.extension.incl.obj b ◁ f ≫ h := by
  rw [← Category.assoc, P.exchange_naturality_left, Category.assoc]

theorem exchange_naturality_right (X : P.extension.total.carrier) {b b' : C.carrier}
    (f : b ⟶ b') :
    X ◁ P.extension.incl.map f ≫ (P.exchange X b').hom =
      (P.exchange X b).hom ≫ P.extension.incl.map f ▷ X := by
  refine P.isCover.hom_ext (tensorRight (P.extension.incl.obj b)) fun g m i => ?_
  change i ▷ P.extension.incl.obj b ≫ _ = i ▷ P.extension.incl.obj b ≫ _
  rw [← whisker_exchange_assoc, P.exchange_naturality_left,
    P.exchange_naturality_left_assoc, whisker_exchange, P.exchange_comp, P.exchange_comp,
    ← Category.assoc, P.exchangeIso_naturality_right g m f, Category.assoc]

theorem exchange_naturality_right_assoc {X Z : P.extension.total.carrier} {b b' : C.carrier}
    (f : b ⟶ b') (h : P.extension.incl.obj b' ⊗ X ⟶ Z) :
    X ◁ P.extension.incl.map f ≫ (P.exchange X b').hom ≫ h =
      (P.exchange X b).hom ≫ P.extension.incl.map f ▷ X ≫ h := by
  rw [← Category.assoc, P.exchange_naturality_right, Category.assoc]

theorem exchange_tensor_right (X : P.extension.total.carrier) (b b' : C.carrier) :
    (P.exchange X (b ⊗ b')).hom ≫ δ P.extension.incl b b' ▷ X =
      X ◁ δ P.extension.incl b b' ≫
        (α_ _ _ _).inv ≫ (P.exchange X b).hom ▷ P.extension.incl.obj b' ≫ (α_ _ _ _).hom ≫
          P.extension.incl.obj b ◁ (P.exchange X b').hom ≫ (α_ _ _ _).inv := by
  refine P.isCover.hom_ext (tensorRight (P.extension.incl.obj (b ⊗ b'))) fun g m i => ?_
  change i ▷ P.extension.incl.obj (b ⊗ b') ≫ _ = i ▷ P.extension.incl.obj (b ⊗ b') ≫ _
  rw [P.exchange_naturality_left_assoc, whisker_exchange, P.exchange_comp,
    ← Category.assoc (P.exchangeIso g m (b ⊗ b')).hom, P.exchangeIso_tensor g m b b']
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    P.exchange_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, P.exchange_naturality_left, P.exchange_comp, P.exchange_comp,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

theorem exchange_tensor_right_assoc {X Z : P.extension.total.carrier} (b b' : C.carrier)
    (h : (P.extension.incl.obj b ⊗ P.extension.incl.obj b') ⊗ X ⟶ Z) :
    (P.exchange X (b ⊗ b')).hom ≫ δ P.extension.incl b b' ▷ X ≫ h =
      X ◁ δ P.extension.incl b b' ≫
        (α_ _ _ _).inv ≫ (P.exchange X b).hom ▷ P.extension.incl.obj b' ≫ (α_ _ _ _).hom ≫
          P.extension.incl.obj b ◁ (P.exchange X b').hom ≫ (α_ _ _ _).inv ≫ h := by
  rw [← Category.assoc, P.exchange_tensor_right]
  simp only [Category.assoc]

theorem exchange_tensor (X Y : P.extension.total.carrier) (b : C.carrier) :
    (P.exchange (X ⊗ Y) b).hom =
      (α_ X Y _).hom ≫ X ◁ (P.exchange Y b).hom ≫ (α_ X _ Y).inv ≫
        (P.exchange X b).hom ▷ Y ≫ (α_ _ X Y).hom := by
  refine P.isCover.hom_ext (tensorRight Y ⋙ tensorRight (P.extension.incl.obj b))
    fun g m i => ?_
  change (i ▷ Y) ▷ P.extension.incl.obj b ≫ _ = (i ▷ Y) ▷ P.extension.incl.obj b ≫ _
  rw [P.exchange_naturality_left, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, P.exchange_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]
  refine P.isCover.hom_ext (tensorLeft _ ⋙ tensorRight (P.extension.incl.obj b))
    fun h n j => ?_
  change ((P.compFunctor g).obj m ◁ j) ▷ P.extension.incl.obj b ≫ _ =
    ((P.compFunctor g).obj m ◁ j) ▷ P.extension.incl.obj b ≫ _
  rw [P.exchange_naturality_left_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, P.exchange_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp only [← Category.assoc]
  congr 2
  refine (cancel_epi (((P.comparison (rfl : g * h = g * h)).iso m n).hom ▷
    P.extension.incl.obj b)).1 ?_
  rw [P.exchange_naturality_left, P.exchange_comp, P.exchange_comp, P.exchange_comp]
  simp only [Category.assoc]
  exact (P.exchangeIso_comparison _ m n b).symm

/-- On the trivial component the exchange is the inverse braiding of `C`. -/
theorem exchange_incl (a b : C.carrier) :
    (P.exchange (P.extension.incl.obj a) b).hom =
      μ P.extension.incl a b ≫ P.extension.incl.map (β_ b a).inv ≫ δ P.extension.incl b a := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso 1 (𝟙_ P.extension.total.carrier)
    P.extension.grading.unit_mem
  have h := P.exchange_naturality_left (leftLineator (P.comp 1) a m) b
  rw [P.exchange_comp, P.exchange_tensor, P.exchange_comp,
    ← P.exchangeIso_action 1 a m b] at h
  erw [cancel_epi, cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h
  have h₁ := congrArg (fun φ => φ ≫ _ ◁ e.hom) h
  erw [← whisker_exchange, ← whisker_exchange, cancel_epi] at h₁
  exact (whiskerRight_iff _ _).1 h₁

/-- An object of `C` naming an object of the trivial component. -/
def preimageObj (U : P.extension.total.carrier) (hU : P.extension.grading.component 1 U) :
    C.carrier :=
  haveI := P.extension.ι_isEquivalence
  P.extension.ι.objPreimage ⟨U, hU⟩

/-- An object of the trivial component is the image of the object of `C` that names it. -/
def preimageIso (U : P.extension.total.carrier) (hU : P.extension.grading.component 1 U) :
    P.extension.incl.obj (P.preimageObj U hU) ≅ U :=
  haveI := P.extension.ι_isEquivalence
  (P.extension.grading.component 1).ι.mapIso (P.extension.ι.objObjPreimageIso ⟨U, hU⟩)

/-- The half-braiding of an object with an object of the trivial component. -/
def centralIso (X U : P.extension.total.carrier) (hU : P.extension.grading.component 1 U) :
    X ⊗ U ≅ U ⊗ X :=
  whiskerLeftIso X (P.preimageIso U hU).symm ≪≫ P.exchange X (P.preimageObj U hU) ≪≫
    whiskerRightIso (P.preimageIso U hU) X

/-- A morphism from `ι b` carries the exchange to the half-braiding. -/
theorem whiskerLeft_centralIso {U : P.extension.total.carrier}
    (hU : P.extension.grading.component 1 U) {b : C.carrier} (f : P.extension.incl.obj b ⟶ U)
    (X : P.extension.total.carrier) :
    X ◁ f ≫ (P.centralIso X U hU).hom = (P.exchange X b).hom ≫ f ▷ X := by
  have := P.extension.ι_isEquivalence
  obtain ⟨f', hf⟩ := P.extension.incl.map_surjective (f ≫ (P.preimageIso U hU).inv)
  simp only [centralIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← whiskerLeft_comp_assoc, ← hf, P.exchange_naturality_right_assoc, ← comp_whiskerRight,
    hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem whiskerLeft_centralIso_assoc {U : P.extension.total.carrier}
    (hU : P.extension.grading.component 1 U) {b : C.carrier} (f : P.extension.incl.obj b ⟶ U)
    {X Z : P.extension.total.carrier} (h : U ⊗ X ⟶ Z) :
    X ◁ f ≫ (P.centralIso X U hU).hom ≫ h = (P.exchange X b).hom ≫ f ▷ X ≫ h := by
  rw [← Category.assoc, P.whiskerLeft_centralIso, Category.assoc]

/-- The half-braiding of an object with the trivial component. -/
def halfBraiding (X : P.extension.total.carrier) :
    RelativeHalfBraiding (P.extension.grading.component 1) X where
  β U hU := P.centralIso X U hU
  monoidal V V' hV hV' h := by
    let e := P.preimageIso V hV
    let e' := P.preimageIso V' hV'
    refine (cancel_epi (X ◁ (δ P.extension.incl _ _ ≫ (e.hom ⊗ₘ e'.hom)))).1 ?_
    rw [P.whiskerLeft_centralIso, comp_whiskerRight,
      P.exchange_tensor_right_assoc, whiskerLeft_comp_assoc, cancel_epi,
      MonoidalCategory.tensorHom_def, comp_whiskerRight, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, P.whiskerLeft_centralIso,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      P.whiskerLeft_centralIso, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← associator_inv_naturality_left_assoc, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle, ← whisker_exchange_assoc]
  naturality {V V'} hV hV' f := by
    refine (cancel_epi (X ◁ (P.preimageIso V hV).hom)).1 ?_
    rw [← whiskerLeft_comp_assoc, P.whiskerLeft_centralIso,
      P.whiskerLeft_centralIso_assoc hV, comp_whiskerRight]

/-- The central structure of a model. -/
def central : P.extension.CentralStructure where
  σ := P.halfBraiding
  naturality {X Y} f U hU := by
    refine (cancel_epi (X ◁ (P.preimageIso U hU).hom)).1 ?_
    change _ ≫ f ▷ U ≫ (P.centralIso Y U hU).hom =
      _ ≫ (P.centralIso X U hU).hom ≫ U ◁ f
    rw [whisker_exchange_assoc, P.whiskerLeft_centralIso,
      P.whiskerLeft_centralIso_assoc hU, P.exchange_naturality_left_assoc,
      whisker_exchange]
  tensor X Y U hU := by
    refine (cancel_epi ((X ⊗ Y) ◁ (P.preimageIso U hU).hom)).1 ?_
    change _ ≫ (P.centralIso (X ⊗ Y) U hU).hom = _ ≫ (α_ X Y U).hom ≫
      X ◁ (P.centralIso Y U hU).hom ≫ (α_ X U Y).inv ≫ (P.centralIso X U hU).hom ▷ Y ≫
        (α_ U X Y).hom
    rw [P.whiskerLeft_centralIso, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      P.whiskerLeft_centralIso, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, P.whiskerLeft_centralIso, comp_whiskerRight_assoc,
      associator_naturality_left, P.exchange_tensor]
    simp only [Category.assoc]
  braiding a b := by
    have h := P.whiskerLeft_centralIso (P.extension.ι.obj b).property (𝟙 _)
      (P.extension.incl.obj a)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id,
      P.exchange_incl] at h
    exact h

/-- The central structure at an object of the trivial component given as `ι b`. -/
theorem central_β_incl (X : P.extension.total.carrier) (b : C.carrier) :
    ((P.central.σ X).β (P.extension.incl.obj b) (P.extension.ι.obj b).property).hom =
      (P.exchange X b).hom := by
  have h := P.whiskerLeft_centralIso (P.extension.ι.obj b).property (𝟙 _) X
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight,
    Category.comp_id] at h
  exact h

/-- On the component of degree `g` the central structure is the exchange of the lineators. -/
theorem central_β_comp (g : G) (m : (D.module g).revBimod.carrier) (b : C.carrier) :
    ((P.central.σ ((P.compFunctor g).obj m)).β (P.extension.incl.obj b)
      (P.extension.ι.obj b).property).hom = (P.exchangeIso g m b).hom :=
  (P.central_β_incl _ b).trans (P.exchange_comp g m b)

end ModuleGluingData.Model

end TensorCat

end
