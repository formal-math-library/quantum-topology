import Canon.Lemmas.LanglandsSatake.Convolution.ExchangeRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.SatakeTheory.Realisations.SupportedEquivalence

/-!
# Modules on which a map is injective

Let `p : X ⟶ Y` be smooth and proper and injective off an open `V`. The part of the inverse image of
modules supported off `V`, in degree zero, is an additive and linear functor on all modules. If the
direct image along `p` and the inverse image exchange two classes of holonomic modules, it is an
equivalence between them.

## Main definitions

* `SatakeTheory.supportedLift`: the functor.
* `SatakeTheory.ExchangesModules`: the condition on the classes.

## Main results

* `SatakeTheory.ExchangesModules.full_and_faithful`, `SatakeTheory.ExchangesModules.lift_mem`,
  `SatakeTheory.ExchangesModules.exists_lift_iso`: the equivalence.
* `SatakeTheory.ExchangesModules.isZeroOn_lift`: its supports.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake ClassicalLanglands.ProperComparison

namespace SatakeTheory

section Abstract

variable {A B : Type*} [Category* A] [Category* B] {V : ObjectProperty A} {W : ObjectProperty B}
  {P : A ⥤ B} {p : B ⥤ A}

/-- A functor on a class of objects that has a left inverse is faithful. -/
theorem faithful_of_iso (a : W.ι ⋙ p ⋙ P ≅ W.ι) : (W.ι ⋙ p).Faithful :=
  .of_comp_iso (G := P) a

/-- The objects of the class are recovered from their images. -/
def recoverIso (a : W.ι ⋙ p ⋙ P ≅ W.ι) (K : W.FullSubcategory) : P.obj (p.obj K.obj) ≅ K.obj :=
  a.app K

/-- A functor between two classes of objects that has an inverse is fully faithful. -/
theorem full_and_faithful_of_isos (a : W.ι ⋙ p ⋙ P ≅ W.ι) (b : V.ι ⋙ P ⋙ p ≅ V.ι)
    (h : ∀ X, V X → W (P.obj X)) : (V.ι ⋙ P).Full ∧ (V.ι ⋙ P).Faithful := by
  have := faithful_of_iso a
  let L : V.FullSubcategory ⥤ W.FullSubcategory := W.lift (V.ι ⋙ P) fun X => h _ X.property
  let b' : L ⋙ W.ι ⋙ p ≅ V.ι := b
  have : L.Full := .of_comp_faithful_iso b'
  have : L.Faithful := .of_comp_iso b'
  exact ⟨inferInstanceAs (L ⋙ W.ι).Full, inferInstanceAs (L ⋙ W.ι).Faithful⟩

/-- A functor is fully faithful if it is, up to fully faithful functors, one that is. -/
theorem full_and_faithful_of_comp {T M D E : Type*} [Category* T] [Category* M] [Category* D]
    [Category* E] {F : T ⥤ M} {s : M ⥤ D} [s.Faithful] {g : T ⥤ A} {v : B ⥤ D} [v.Full]
    [v.Faithful] {u : A ⥤ E} [u.Faithful] {t : T ⥤ E} [t.Full] [t.Faithful]
    (hP : (V.ι ⋙ P).Full ∧ (V.ι ⋙ P).Faithful) (hg : ∀ X, V (g.obj X)) (e : g ⋙ u ≅ t)
    (c : F ⋙ s ≅ g ⋙ P ⋙ v) : F.Full ∧ F.Faithful := by
  obtain ⟨_, _⟩ := hP
  let L : T ⥤ V.FullSubcategory := V.lift g hg
  let e' : L ⋙ V.ι ⋙ u ≅ t := e
  have : L.Full := .of_comp_faithful_iso e'
  have : L.Faithful := .of_comp_iso e'
  let c' : F ⋙ s ≅ L ⋙ (V.ι ⋙ P) ⋙ v := c
  exact ⟨.of_comp_faithful_iso c', .of_comp_iso c'⟩

end Abstract

variable {k : Type u} [Field k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {X Y : SmoothVariety k} (p : X ⟶ Y) (V : X.obj.left.Opens)

/-- The part of the inverse image of modules supported off an open, in degree zero. -/
def supportedLift : SheafOfModules.{u} (differentialOperatorSheaf Y.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X.obj) :=
  DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback p.hom ⋙
    derivedSupportedSections V.compl (differentialOperatorSheaf X.obj) ⋙
      DerivedCategory.homologyFunctor _ 0

instance additive_supportedLift : (supportedLift p V).Additive := by
  have := Y.property.1
  have := additive_derivedSupportedSections (X := X.obj) V.compl
  unfold supportedLift
  infer_instance

instance linear_supportedLift [Smooth (toSchemeHom p)] : (supportedLift p V).Linear k := by
  have := X.property.1
  have := X.property.2.2
  have := Y.property.1
  have : Smooth p.hom.left := ‹Smooth (toSchemeHom p)›
  have := linear_singleFunctor_shriekPullback p.hom
  have := additive_derivedSupportedSections (X := X.obj) V.compl
  have := linear_derivedSupportedSections (k := k) (X := X.obj) V.compl
  have := linear_homologyFunctor (k := k) (X := X.obj) 0
  unfold supportedLift
  exact Functor.linear_of_iso k (Functor.associator (DerivedCategory.singleFunctor _ 0)
    (shriekPullback p.hom) _)

variable [IsAlgClosed k] {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q)
  (W : Y.obj.left.Opens)

/-- Classes of holonomic modules on `X` that vanish on `V` and on `Y` that vanish on `W`, exchanged
by the direct image along `p`, a smooth proper map that is a bijection off these opens, and by the
cohomology of the supported part of the inverse image. -/
structure ExchangesModules
    (S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X.obj)))
    (T : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))) : Prop where
  smooth : Smooth (toSchemeHom p)
  isProper : IsProper (toSchemeHom p)
  isBijectiveOff : IsBijectiveOff p V W
  /-- The modules on `X` are holonomic and vanish on `V`. -/
  source (M) (hM : S M) : haveI := X.property.1; IsHolonomicDModule M ∧ IsZeroOn M V
  /-- The modules on `Y` are holonomic and vanish on `W`. -/
  target (M) (hM : T M) : haveI := Y.property.1; IsHolonomicDModule M ∧ IsZeroOn M W
  /-- The direct image takes the first to the second. -/
  push (M) (hM : S M) : ∃ M', T M' ∧ Nonempty ((directImage p.hom).obj
    ((DerivedCategory.singleFunctor _ 0).obj M) ≅ (DerivedCategory.singleFunctor _ 0).obj M')
  /-- The inverse image takes the second to complexes with cohomology in the first. -/
  pull (K : Hol.{w} Y) (M) (hM : T M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (i : ℤ) : S ((DerivedCategory.homologyFunctor _ i).obj
      ((pullSupport I.operations p V).obj K).obj)

namespace ExchangesModules

variable {p V I W} {S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
  {T : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
  (h : ExchangesModules p V I W S T)

/-- The complexes of the modules on `Y`. -/
def targetComplex : T.FullSubcategory ⥤ Hol.{w} Y :=
  haveI := Y.property.1
  (holonomicComplexes Y.obj).lift (T.ι ⋙ DerivedCategory.singleFunctor _ 0)
    fun M => holonomicComplexes_of_module (h.target M.obj M.property).1

/-- The complexes of the modules on `Y`, among all complexes. -/
def targetComplexIso : h.targetComplex ⋙ (holonomicComplexes Y.obj).ι ≅
    T.ι ⋙ DerivedCategory.singleFunctor _ 0 :=
  ObjectProperty.liftCompιIso _ _ _

/-- The complex of a module on `X`. -/
def sourceComplex {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : S M) :
    (I.operations.vanishesOn X V).FullSubcategory :=
  haveI := X.property.1
  ⟨⟨(DerivedCategory.singleFunctor _ 0).obj M, holonomicComplexes_of_module (h.source M hM).1⟩,
    (vanishesOn_single_iff I V _ (h.source M hM).1.1.1 (Iso.refl _)).2 (h.source M hM).2⟩

/-- The complexes of the modules on `Y` vanish where the modules do. -/
theorem vanishesOn_targetComplex (M : T.FullSubcategory) {U : Y.obj.left.Opens}
    (hU : IsZeroOn M.obj U) : I.operations.vanishesOn Y U (h.targetComplex.obj M) :=
  haveI := Y.property.1
  (vanishesOn_single_iff I U _ (h.target M.obj M.property).1.1.1 (Iso.refl _)).2 hU

include h

/-- The direct image and the supported part of the inverse image are inverse to each other. -/
theorem nonempty_isos :
    Nonempty ((I.operations.vanishesOn X V).ι ⋙ I.operations.push p ⋙
        pullSupport I.operations p V ≅ (I.operations.vanishesOn X V).ι) ∧
      Nonempty ((I.operations.vanishesOn Y W).ι ⋙ pullSupport I.operations p V ⋙
        I.operations.push p ≅ (I.operations.vanishesOn Y W).ι) :=
  haveI := h.smooth
  haveI := h.isProper
  h.isBijectiveOff.nonempty_holonomic_isos I

/-- A module on `X` with zero direct image is zero. -/
theorem isZero_of_isZero_push {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : S M)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor _ 0).obj ((directImage p.hom).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)))) : IsZero M := by
  obtain ⟨M', -, ⟨e⟩⟩ := h.push M hM
  obtain ⟨⟨i⟩, -⟩ := h.nonempty_isos
  have hM' : IsZero M' := h₀.of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app M' ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso e.symm)
  have := faithful_of_iso i
  let K := h.sourceComplex hM
  have hK : IsZero ((I.operations.push p).obj K.obj) :=
    isZero_hol_of_isZero_obj (((DerivedCategory.singleFunctor _ 0).map_isZero hM').of_iso e)
  have hK' : 𝟙 K = ObjectProperty.homMk 0 :=
    ((I.operations.vanishesOn X V).ι ⋙ I.operations.push p).map_injective (hK.eq_of_src _ _)
  exact IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor _ 0) M
    ((holonomicComplexes _).ι.map_isZero ((IsZero.iff_id_eq_zero K.obj).2
      (congrArg (fun f => f.hom) hK')))

/-- The supported part of the inverse image of a module on `Y` is in degree zero. -/
theorem isZero_homology_pull (M : T.FullSubcategory) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((pullSupport I.operations p V).obj (h.targetComplex.obj M)).obj) := by
  let K := h.targetComplex.obj M
  let K' := (pullSupport I.operations p V).obj K
  let F := directImage p.hom
  let R : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :=
    fun Z => (F.obj ((DerivedCategory.singleFunctor _ 0).obj Z)).IsGE 0 ∧
      (F.obj ((DerivedCategory.singleFunctor _ 0).obj Z)).IsLE 0
  have hS (j : ℤ) : S ((DerivedCategory.homologyFunctor _ j).obj K'.obj) :=
    h.pull K M.obj M.property (Iso.refl _) j
  have : R.IsClosedUnderIsomorphisms := ⟨fun {Z Z'} a hZ => by
    let a' := F.mapIso ((DerivedCategory.singleFunctor _ 0).mapIso a)
    obtain ⟨hZ, hZ'⟩ := hZ
    exact ⟨DerivedCategory.TStructure.t.isGE_of_iso a' 0,
      DerivedCategory.TStructure.t.isLE_of_iso a' 0⟩⟩
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := K'.property
  obtain ⟨-, ⟨c⟩⟩ := h.nonempty_isos
  obtain ⟨f⟩ := DerivedCategory.nonempty_homology_obj_iso F (S := R) (fun _ hZ => hZ.1)
    (fun _ hZ => hZ.2) (fun Z hZ =>
      have hF := F.map_isZero ((DerivedCategory.singleFunctor _ 0).map_isZero hZ)
      ⟨DerivedCategory.TStructure.t.isGE_of_isZero hF 0,
        DerivedCategory.TStructure.t.isLE_of_isZero hF 0⟩) ha hb (fun j => by
      obtain ⟨M', -, ⟨e⟩⟩ := h.push _ (hS j)
      exact ⟨DerivedCategory.TStructure.t.isGE_of_iso e.symm 0,
        DerivedCategory.TStructure.t.isLE_of_iso e.symm 0⟩) i
  refine h.isZero_of_isZero_push (hS i) (IsZero.of_iso ?_ f.symm)
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso
    ((holonomicComplexes _).ι.mapIso (recoverIso c ⟨h.targetComplex.obj M,
      h.vanishesOn_targetComplex M (h.target M.obj M.property).2⟩) ≪≫ h.targetComplexIso.app M))
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ 0).obj M.obj) 0 i hi
  · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj M.obj) 0 i hi

/-- **The lift of modules is the supported part of the inverse image of complexes.** -/
theorem nonempty_lift_iso :
    Nonempty ((T.ι ⋙ supportedLift p V) ⋙ DerivedCategory.singleFunctor _ 0 ≅
      h.targetComplex ⋙ pullSupport I.operations p V ⋙ (holonomicComplexes X.obj).ι) := by
  obtain ⟨eS⟩ := nonempty_supportFunctor_iso I V.compl V (Opens.compl_compl _).symm
  have h₂ : I.operations.pull p ⋙ (holonomicComplexes X.obj).ι ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback p.hom :=
    ObjectProperty.liftCompιIso _ _ _
  let e := liftConjugateIso h.targetComplexIso h₂ eS (Iso.refl _)
  obtain ⟨b⟩ := nonempty_comp_iso_homology_single (ι := T.ι)
    (F := DerivedCategory.singleFunctor _ 0) (G₁ := shriekPullback p.hom)
    (G₂ := derivedSupportedSections V.compl (differentialOperatorSheaf X.obj)) 0
    fun M i hi => (h.isZero_homology_pull M i hi).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (e.symm.app M))
  exact ⟨b.symm ≪≫ e.symm ≪≫ Functor.associator _ _ _⟩

/-- The lift is fully faithful on the modules on `Y`. -/
theorem full_and_faithful :
    (T.ι ⋙ supportedLift p V).Full ∧ (T.ι ⋙ supportedLift p V).Faithful := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := h.nonempty_isos
  obtain ⟨c⟩ := h.nonempty_lift_iso
  have hP := full_and_faithful_of_isos a b fun K _ => vanishesOn_pullSupport I.operations p K
  exact full_and_faithful_of_comp (V := I.operations.vanishesOn Y W)
    (P := pullSupport I.operations p V) (s := DerivedCategory.singleFunctor _ 0)
    (g := h.targetComplex) (u := (holonomicComplexes Y.obj).ι) (v := (holonomicComplexes X.obj).ι)
    (t := T.ι ⋙ DerivedCategory.singleFunctor _ 0) hP
    (fun M => h.vanishesOn_targetComplex M (h.target M.obj M.property).2) h.targetComplexIso c

/-- **The lift of a module on `Y` is a module on `X`** of the class. -/
theorem lift_mem [S.IsClosedUnderIsomorphisms]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : T M) :
    S ((supportedLift p V).obj M) := by
  obtain ⟨c⟩ := h.nonempty_lift_iso
  exact S.prop_of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso (c.symm.app ⟨M, hM⟩) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)
    (h.pull (h.targetComplex.obj ⟨M, hM⟩) M hM (Iso.refl _) 0)

/-- **Each module on `X` of the class is such a lift.** -/
theorem exists_lift_iso {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : S M) :
    ∃ M', T M' ∧ Nonempty ((supportedLift p V).obj M' ≅ M) := by
  obtain ⟨c⟩ := h.nonempty_lift_iso
  obtain ⟨⟨a⟩, -⟩ := h.nonempty_isos
  obtain ⟨M', hM', ⟨e⟩⟩ := h.push M hM
  let K := h.sourceComplex hM
  let e' : h.targetComplex.obj ⟨M', hM'⟩ ≅ (I.operations.push p).obj K.obj :=
    ObjectProperty.isoMk _ e.symm
  let f : (pullSupport I.operations p V).obj (h.targetComplex.obj ⟨M', hM'⟩) ≅ K.obj :=
    (pullSupport I.operations p V).mapIso e' ≪≫ recoverIso a K
  let g : (DerivedCategory.singleFunctor _ 0).obj ((supportedLift p V).obj M') ≅
      (DerivedCategory.singleFunctor _ 0).obj M :=
    c.app ⟨M', hM'⟩ ≪≫ (holonomicComplexes X.obj).ι.mapIso f
  exact ⟨M', hM', ⟨(DerivedCategory.singleFunctor _ 0).preimageIso g⟩⟩

/-- The lift of a module that vanishes on an open vanishes on its inverse image. -/
theorem isZeroOn_lift [S.IsClosedUnderIsomorphisms]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : T M) {U : Y.obj.left.Opens}
    (hU : IsZeroOn M U) : IsZeroOn ((supportedLift p V).obj M) (toSchemeHom p ⁻¹ᵁ U) := by
  have := X.property.1
  obtain ⟨c⟩ := h.nonempty_lift_iso
  let K := (pullSupport I.operations p V).obj (h.targetComplex.obj ⟨M, hM⟩)
  exact (vanishesOn_single_iff I _ K (h.source _ (h.lift_mem hM)).1.1.1 (c.symm.app ⟨M, hM⟩)).1
      (vanishesOn_pullSupport_of_vanishesOn I.operations p
        (h.vanishesOn_targetComplex ⟨M, hM⟩ hU))

end ExchangesModules

end SatakeTheory

end
