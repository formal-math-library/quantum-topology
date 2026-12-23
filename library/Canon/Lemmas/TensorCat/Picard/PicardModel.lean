/-
The Picard categorical group of a non-degenerate braided fusion category exists.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.InvertibleOfAlpha
import Canon.Lemmas.TensorCat.Picard.PicardTensorator
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.Lemmas.TensorCat.Picard.RealisationUnique
import Canon.TensorCat.Picard
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# A presentation of the Picard categorical group

Over a non-degenerate braided fusion category the invertible module categories, with the
isomorphisms of their braided autoequivalences as morphisms, present the Picard categorical
group.

* `TensorCat.SemisimpleModuleCat.TransportData.isEquivalent_of_hom`: module categories with
  isomorphic autoequivalences are equivalent.
* `TensorCat.PicardModel`: the category, with `TensorCat.picardModelPresentation`.
* `TensorCat.exists_picardPresentation`: **the Picard categorical group exists**.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open SemisimpleModuleCat (TransportData IsModuleFunctor IsModuleComposite)

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

namespace SemisimpleModuleCat

/-- Module categories whose braided autoequivalences are isomorphic are equivalent. -/
theorem TransportData.isEquivalent_of_hom (hC : HasTrivialMugerCenter C.carrier)
    {M N : SemisimpleModuleCat k C} (hM : M.IsInvertible) (hN : N.IsInvertible)
    {d : TransportData M} {d' : TransportData N} (f : d.aut ⟶ d'.aut) : M.IsEquivalent N := by
  have := d.isEquivalence_alphaMinus
  have := d'.isEquivalence_alphaMinus
  have := (hM.isEquivalence_alpha hC).1
  have := (hN.isEquivalence_alpha hC).1
  let _ : d.functor.Braided := { d.monoidal with braided := d.transport.braided }
  let _ : d'.functor.Braided := { d'.monoidal with braided := d'.transport.braided }
  have : NatTrans.IsMonoidal (asIso (untwist f)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (untwist f))
  exact isEquivalent_of_transportIso hC d.transport d'.transport (asIso (untwist f))

end SemisimpleModuleCat

open SemisimpleModuleCat

/-- Rearranging the coherence of two tensorators and an associator. -/
theorem inv_comp_whiskerRight_inv_comp {D : Type*} [Category D] [MonoidalCategory D]
    {A B P K X Y : D} (a : A ⊗ B ≅ P) (b : P ⊗ K ≅ X) {h : X ⟶ Y}
    {r : (A ⊗ B) ⊗ K ⟶ Y} (H : a.hom ▷ K ≫ b.hom ≫ h = r) : b.inv ≫ a.inv ▷ K ≫ r = h := by
  subst H
  simp

variable (hC : HasTrivialMugerCenter C.carrier)

/-- The chosen transport data of an invertible module category. -/
def picardData (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) : TransportData M.1 :=
  (M.2.exists_transportData hC).some

/-- The braided autoequivalence of an invertible module category. -/
def picardAut (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    BraidedAutGroupoid k C.carrier :=
  (picardData hC M).aut

/-- Invertible module categories with the isomorphisms of their braided autoequivalences. -/
abbrev PicardModel : Type (w + 2) :=
  ULiftHom.{w + 2} (InducedCategory (BraidedAutGroupoid k C.carrier) (picardAut hC))

/-- An isomorphism class of braided autoequivalences is that of an invertible module category. -/
theorem exists_picardAut_iso (G : BraidedAutGroupoid k C.carrier) :
    ∃ M, Nonempty (picardAut hC M ≅ G) := by
  obtain ⟨N, d, ⟨i⟩⟩ := TransportData.exists_functorAut_iso hC
    (G ⊗ BraidedEquivalenceGroupoid.inv (twistAut C))
  have := d.isEquivalence_alphaMinus
  have := SemisimpleModuleCat.isEquivalence_alphaPlus N hC
  let M : { M : SemisimpleModuleCat k C // M.IsInvertible } :=
    ⟨N, SemisimpleModuleCat.isInvertible_of_isEquivalence_alpha hC⟩
  obtain ⟨f, -⟩ := TransportData.exists_names (d := picardData hC M) (d' := d) (𝟙 N.toBimod)
    (TransportData.isEquivalence_id N)
  exact ⟨M, ⟨(Groupoid.isoEquivHom _ _).symm f ≪≫ whiskerRightIso i (twistAut C) ≪≫ α_ _ _ _ ≪≫
    MonoidalCategory.whiskerLeftIso G (show BraidedEquivalenceGroupoid.inv (twistAut C) ⊗ twistAut C ≅
        𝟙_ _ from BraidedEquivalenceGroupoid.compInvIso (twistAut C)) ≪≫
      ρ_ G⟩⟩

namespace PicardModel

variable {hC}

/-- The module category of an object. -/
abbrev toSub (X : PicardModel hC) : { M : SemisimpleModuleCat k C // M.IsInvertible } :=
  ULiftHom.objDown X

variable (hC) in
/-- The functor to braided autoequivalences. -/
def toAut : PicardModel hC ⥤ BraidedAutGroupoid k C.carrier :=
  ULiftHom.down ⋙ inducedFunctor _

variable (hC) in
/-- It is fully faithful. -/
def toAutFullyFaithful : (toAut hC).FullyFaithful :=
  ULiftHom.equiv.fullyFaithfulInverse.comp (fullyFaithfulInducedFunctor _)

instance : (toAut hC).Faithful := (toAutFullyFaithful hC).faithful

variable (hC) in
/-- A chosen product of two invertible module categories. -/
def prod (M N : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    { M : SemisimpleModuleCat k C // M.IsInvertible } :=
  ⟨(exists_product M.1 N.1).choose,
    isInvertible_product hC (exists_product M.1 N.1).choose_spec.some M.2 N.2⟩

variable (hC) in
/-- Its presentation. -/
def prodPresentation (M N : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    Product M.1 N.1 (prod hC M N).1 :=
  (exists_product M.1 N.1).choose_spec.some

variable (hC) in
/-- The tensorator of a chosen product. -/
def ν (M N : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    picardAut hC M ⊗ picardAut hC N ≅ picardAut hC (prod hC M N) :=
  (Groupoid.isoEquivHom _ _).symm (TransportData.exists_tensors (picardData hC M) (picardData hC N)
    (picardData hC (prod hC M N)) (prodPresentation hC M N).1).choose

theorem tensors_ν (M N : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    TransportData.Tensors (picardData hC M) (picardData hC N) (picardData hC (prod hC M N))
      (prodPresentation hC M N).1 (ν hC M N).hom :=
  (TransportData.exists_tensors (picardData hC M) (picardData hC N)
    (picardData hC (prod hC M N)) (prodPresentation hC M N).1).choose_spec

variable (C) in
/-- The unit object. -/
def unit : { M : SemisimpleModuleCat k C // M.IsInvertible } :=
  ⟨self C, isInvertible_self⟩

variable (hC) in
/-- The autoequivalence of the unit is the identity, being idempotent. -/
def unitIso : 𝟙_ (BraidedAutGroupoid k C.carrier) ≅ picardAut hC (unit C) :=
  (tensorRight (picardAut hC (unit C))).preimageIso (λ_ _ ≪≫
    ((Groupoid.isoEquivHom _ _).symm (TransportData.exists_tensors (picardData hC (unit C))
      (picardData hC (unit C)) (picardData hC (unit C)) (selfComposite (self C))).choose).symm)

variable (hC) in
/-- The preimage of an isomorphism of autoequivalences. -/
def lift {X Y : PicardModel hC} (f : (toAut hC).obj X ≅ (toAut hC).obj Y) : X ≅ Y :=
  (toAutFullyFaithful hC).preimageIso f

variable (hC) in
/-- The tensorator, as an isomorphism of images. -/
def μIso (X Y : PicardModel hC) : (toAut hC).obj X ⊗ (toAut hC).obj Y ≅
    (toAut hC).obj (ULiftHom.objUp (prod hC (toSub X) (toSub Y))) :=
  ν hC (toSub X) (toSub Y)

instance : MonoidalCategoryStruct (PicardModel hC) where
  tensorObj X Y := ULiftHom.objUp (prod hC (toSub X) (toSub Y))
  whiskerLeft X Y₁ Y₂ f := (toAutFullyFaithful hC).preimage
    ((μIso hC X Y₁).inv ≫ (toAut hC).obj X ◁ (toAut hC).map f ≫ (μIso hC X Y₂).hom)
  whiskerRight {X₁ X₂} f Y := (toAutFullyFaithful hC).preimage
    ((μIso hC X₁ Y).inv ≫ (toAut hC).map f ▷ (toAut hC).obj Y ≫ (μIso hC X₂ Y).hom)
  tensorHom {X₁ Y₁ X₂ Y₂} f g := (toAutFullyFaithful hC).preimage
    ((μIso hC X₁ X₂).inv ≫ ((toAut hC).map f ⊗ₘ (toAut hC).map g) ≫ (μIso hC Y₁ Y₂).hom)
  tensorUnit := ULiftHom.objUp (unit C)
  associator X Y Z := lift hC
    (((μIso hC (ULiftHom.objUp (prod hC (toSub X) (toSub Y))) Z).symm ≪≫
        ((μIso hC X Y).symm ⊗ᵢ .refl _)) ≪≫ α_ _ _ _ ≪≫
      (.refl _ ⊗ᵢ μIso hC Y Z) ≪≫ μIso hC X (ULiftHom.objUp (prod hC (toSub Y) (toSub Z))))
  leftUnitor X := lift hC
    (((μIso hC (ULiftHom.objUp (unit C)) X).symm ≪≫ ((unitIso hC).symm ⊗ᵢ .refl _)) ≪≫ λ_ _)
  rightUnitor X := lift hC
    (((μIso hC X (ULiftHom.objUp (unit C))).symm ≪≫ (.refl _ ⊗ᵢ (unitIso hC).symm)) ≪≫ ρ_ _)

variable (hC) in
/-- The data of the induced monoidal structure. -/
def inducingData : Monoidal.InducingFunctorData (toAut hC) where
  μIso X Y := μIso hC X Y
  εIso := unitIso hC
  whiskerLeft_eq _ _ _ _ := (toAutFullyFaithful hC).map_preimage _
  whiskerRight_eq _ _ := (toAutFullyFaithful hC).map_preimage _
  tensorHom_eq _ _ := (toAutFullyFaithful hC).map_preimage _
  associator_eq _ _ _ := (toAutFullyFaithful hC).map_preimage _
  leftUnitor_eq _ := (toAutFullyFaithful hC).map_preimage _
  rightUnitor_eq _ := (toAutFullyFaithful hC).map_preimage _

instance : MonoidalCategory (PicardModel hC) :=
  Monoidal.induced (toAut hC) (inducingData hC)

theorem exists_map {X Y : PicardModel hC} (f : X ⟶ Y) :
    ∃ F : (toSub X).1.toBimod ⟶ (toSub Y).1.toBimod, IsModuleFunctor F ∧
      F.toFunctor.IsEquivalence ∧
        TransportData.Names (picardData hC (toSub X)) (picardData hC (toSub Y)) F
          ((toAut hC).map f) :=
  TransportData.exists_equivalence_names hC
    (TransportData.isEquivalent_of_hom hC (toSub X).2 (toSub Y).2 ((toAut hC).map f)) _

/-- The module equivalence of a morphism. -/
def functor {X Y : PicardModel hC} (f : X ⟶ Y) : (toSub X).1.toBimod ⟶ (toSub Y).1.toBimod :=
  (exists_map f).choose

theorem functor_spec {X Y : PicardModel hC} (f : X ⟶ Y) :
    IsModuleFunctor (functor f) ∧ (functor f).toFunctor.IsEquivalence ∧
      TransportData.Names (picardData hC (toSub X)) (picardData hC (toSub Y)) (functor f)
        ((toAut hC).map f) :=
  (exists_map f).choose_spec

/-- A module equivalence naming the image of a morphism is isomorphic to its functor. -/
theorem nonempty_iso_functor {X Y : PicardModel hC} (f : X ⟶ Y)
    {G : (toSub X).1.toBimod ⟶ (toSub Y).1.toBimod} (hG : IsModuleFunctor G)
    (hG' : G.toFunctor.IsEquivalence) {g : picardAut hC (toSub X) ⟶ picardAut hC (toSub Y)}
    (h : TransportData.Names (picardData hC (toSub X)) (picardData hC (toSub Y)) G g)
    (hg : (toAut hC).map f = g) : Nonempty (functor f ≅ G) :=
  TransportData.nonempty_iso_of_names hC (functor_spec f).1 hG (functor_spec f).2.1 hG'
    (functor_spec f).2.2 (hg ▸ h)

/-- The Picard category of a non-degenerate braided fusion category is a categorical group. -/
instance isCategoricalGroup : IsCategoricalGroup (PicardModel hC) where
  all_isIso {X Y} f := (toAutFullyFaithful hC).isIso_of_isIso_map f
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    let A := (toAut hC).obj X
    obtain ⟨M, ⟨i⟩⟩ := exists_picardAut_iso hC (BraidedEquivalenceGroupoid.inv A)
    let Y : PicardModel hC := ULiftHom.objUp M
    let e₁ : X ⊗ Y ≅ 𝟙_ (PicardModel hC) := lift hC ((μIso hC X Y).symm ≪≫
      MonoidalCategory.whiskerLeftIso A i ≪≫ BraidedEquivalenceGroupoid.invCompIso A ≪≫
        unitIso hC)
    let e₂ : Y ⊗ X ≅ 𝟙_ (PicardModel hC) := lift hC ((μIso hC Y X).symm ≪≫
      MonoidalCategory.whiskerRightIso i A ≪≫ BraidedEquivalenceGroupoid.compInvIso A ≪≫
        unitIso hC)
    refine isUnit_iff_exists.2 ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e₁⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e₂⟩

end PicardModel

open PicardModel

/-- The model presents the Picard categorical group. -/
def picardModelPresentation : PicardPresentation k C hC (PicardModel hC) where
  isCategoricalGroup := inferInstance
  obj X := toSub X
  map f := functor f
  map_isEquiv f := ⟨⟨(functor_spec f).1, (functor_spec f).2.1⟩, (functor_spec f).2.1⟩
  map_id X := nonempty_iso_functor _ (isModuleFunctor_id _) (TransportData.isEquivalence_id _)
    (TransportData.names_id _) ((toAut hC).map_id X)
  map_comp f g := nonempty_iso_functor _ (isModuleFunctor_comp (functor_spec f).1 (functor_spec g).1)
    (have := (functor_spec f).2.1
     have := (functor_spec g).2.1
     inferInstanceAs ((functor f).toFunctor ⋙ (functor g).toFunctor).IsEquivalence)
    ((functor_spec f).2.2.comp (functor_spec g).2.2) ((toAut hC).map_comp f g)
  map_injective {X Y f g} := fun ⟨i⟩ => (toAut hC).map_injective
    (TransportData.Names.unique (functor_spec g).2.1 ((functor_spec f).2.2.of_iso i)
      (functor_spec g).2.2)
  map_surjective {X Y} F hF := by
    obtain ⟨g, hg⟩ := TransportData.exists_names (d := picardData hC (toSub X))
      (d' := picardData hC (toSub Y)) F hF.2
    exact ⟨(toAutFullyFaithful hC).preimage g, nonempty_iso_functor _ hF.1.1 hF.2 hg
      ((toAutFullyFaithful hC).map_preimage g)⟩
  exists_obj M := ⟨ULiftHom.objUp M, 𝟙 M.1.toBimod, (picardClass k C hC).isHom_id M,
    TransportData.isEquivalence_id M.1⟩
  exists_unit := ⟨𝟙 (self C).toBimod, (picardClass k C hC).isHom_id _,
    TransportData.isEquivalence_id _⟩
  tensor X Y := (prodPresentation hC (toSub X) (toSub Y)).1
  tensor_isComposite X Y := (prodPresentation hC (toSub X) (toSub Y)).2
  map_tensor {X X' Y Y'} f g := by
    obtain ⟨hf, hf', hfn⟩ := functor_spec f
    obtain ⟨hg, hg', hgn⟩ := functor_spec g
    obtain ⟨H, hH, hH'⟩ := (prodPresentation hC (toSub X) (toSub Y)).1.exists_isInduced_isEquivalence
      (prodPresentation hC (toSub X') (toSub Y')).1 (functor f) (functor g) hf' hg'
    obtain ⟨h, hh⟩ := TransportData.exists_names
      (d := picardData hC (prod hC (toSub X) (toSub Y)))
      (d' := picardData hC (prod hC (toSub X') (toSub Y'))) H hH'
    have hn := TransportData.tensors_naturality hf hH' hH hfn hgn hh (tensors_ν _ _) (tensors_ν _ _)
    obtain ⟨e⟩ := nonempty_iso_functor (f ⊗ₘ g)
      (isModuleFunctor_of_isInduced (prodPresentation hC _ _).2 (prodPresentation hC _ _).2 hf hg hH)
      hH' hh (((inducingData hC).tensorHom_eq f g).trans ((Iso.inv_comp_eq _).2 hn.symm))
    have : (prodPresentation hC (toSub X) (toSub Y)).1.IsInduced
        (prodPresentation hC (toSub X') (toSub Y')).1 (functor f) (functor g) (functor (f ⊗ₘ g)) :=
      IsInducedFunctor.of_iso e.symm hH
    exact this
  map_associator X Y Z := by
    let cP := prodPresentation hC (toSub X) (toSub Y)
    let cX := prodPresentation hC (prod hC (toSub X) (toSub Y)) (toSub Z)
    let cQ := prodPresentation hC (toSub Y) (toSub Z)
    let cY := prodPresentation hC (toSub X) (prod hC (toSub Y) (toSub Z))
    obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ :=
      FinBimodCat.Composite.exists_isAssociator cP.1 cX.1 cQ.1 cY.1
    have ha' : a.toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' a'.toFunctor (FinBimodCat.toFunctorIso η).symm
        (FinBimodCat.toFunctorIso ε)
    obtain ⟨h, hh⟩ := TransportData.exists_names
      (d := picardData hC (prod hC (prod hC (toSub X) (toSub Y)) (toSub Z)))
      (d' := picardData hC (prod hC (toSub X) (prod hC (toSub Y) (toSub Z)))) a ha'
    have hn := TransportData.tensors_associativity cP.2 ha ha' hh (tensors_ν _ _) (tensors_ν _ _)
      (tensors_ν _ _) (tensors_ν _ _)
    obtain ⟨e⟩ := nonempty_iso_functor (α_ X Y Z).hom
      (isModuleFunctor_of_isAssociator cP.2 cX.2 cQ.2 cY.2 ha) ha' hh
      (((inducingData hC).associator_eq X Y Z).trans (by
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          id_tensorHom, Category.assoc]
        exact inv_comp_whiskerRight_inv_comp _ _ hn))
    have : FinBimodCat.Composite.IsAssociator cP.1 cX.1 cQ.1 cY.1 (functor (α_ X Y Z).hom) :=
      IsAssociator.of_iso e.symm ha
    exact this
  exists_unitor := FinBimodCat.Composite.exists_unitor_equivalence
    (prodPresentation hC (toSub (𝟙_ (PicardModel hC))) (toSub (𝟙_ (PicardModel hC)))).1
    (functor (λ_ (𝟙_ (PicardModel hC))).hom) (functor_spec _).2.1 (selfToRegular C)
    (inferInstanceAs (𝟭 C.carrier).IsEquivalence)

/-- **The Picard categorical group of a non-degenerate braided fusion category exists.** -/
theorem exists_picardPresentation (hC : HasTrivialMugerCenter C.carrier) :
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
      Nonempty (PicardPresentation k C hC P) :=
  ⟨PicardModel hC, inferInstance, inferInstance, ⟨picardModelPresentation hC⟩⟩

end TensorCat

end
