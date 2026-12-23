import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordModules
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordTurns
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SamePairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemSpaces

/-!
# Values of words as sheaves on local systems with points

Let words of labels act on modules, whose values are read as sheaves on the local systems with
points of the curve.  The value of a word on a module is the tensor product of the colour of the
word with the sheaf of the module at the first point.  This commutes with the maps of words, and a
further factor of the first label of a word acts first.

## Main results

* `MainEquivalence.LabelWord.sameIso_wordMap`: maps of words.
* `MainEquivalence.LabelWord.exists_systemWords`: the values of words are tensor products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Opposite
open DerivedGeometry hiding moduleObject
open CategoryTheory.Functor.LaxMonoidal (μ)
open CategoryTheory.Functor.OplaxMonoidal (δ)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open SatakeTheory.MainEquivalence.SystemOp (relabel_restrict systemRelabel_comp)

namespace MainEquivalence.LabelWord

private theorem comp_of_eq_id {𝒜 : Type*} [Category* 𝒜] {a b c d : 𝒜} {f : a ⟶ b} {p : b ⟶ c}
    {q : c ⟶ d} {r : b ⟶ d} {t : a ⟶ d} (h : p ≫ q = 𝟙 b ≫ r) (h' : f ≫ r = t) :
    f ≫ p ≫ q = t := by
  rw [h, Category.id_comp, h']

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X} {𝒱 𝒳 𝒴 𝒵 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒪 : ℕ → Type*} [∀ n, Category* (𝒪 n)]
  {O : ∀ n, 𝒪 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X B P O}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {T : SystemReading R P₁ c₁ Z} {F : 𝒴 ⥤ 𝒵} (hF : ColouredFunctor P P' c P₁ c₁ F)
  {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}
  (A : ActingWords P' c (R.sheafColours rfl) x V U M W)
  {S : 𝒞 ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsWithTuples X B (Labels.{u} 0))}
  {m : M ⋙ F ≅ S ⋙ T.module 1}
  (hm : ∀ Y, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (m.hom.app Y))

/-- Maps of modules over a map of labels, on local systems with points. -/
theorem sheafHom_eq_labelHom {p q : ℕ} {φ : Fin p → Fin q}
    {K : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X B (ULift.{u} (Fin p)))}
    {K' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X B (ULift.{u} (Fin q)))}
    {g : (T.module p).obj K ⟶ (T.module q).obj K'}
    (hg : P₁.IsHomLift (CommonSlots.changeLabels φ).1 g) :
    BundleRead.sheafHom (T := T.bundleRead) hg = SystemReading.labelHom hg :=
  BundleRead.sheafHom_eq hg (SystemReading.ofModule_labelled hg)

/-- The colour of a map of words. -/
theorem colours_eq_restrictColour {a b : LabelWord x 𝒱} (i : a.Hom b) :
    (colours (x := x) (R.sheafColours rfl) V).map
        (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) (Quiver.Hom.toPath (V := LabelWord x 𝒱) i)) =
      restrictColour R i.surjective_labelMap (b.colour V) ≫ (R.colour a.length).map i.colourMap :=
  colours_toPath (x := x) (R.sheafColours rfl) V i

/-- **Maps of words** commute with the actions of their colours. -/
theorem sameIso_wordMap {a b : LabelWord x 𝒱} (i : a.Hom b) (Y : 𝒞)
    {K : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X B (ULift.{u} (Fin (b.length + 1))))}
    {K' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X B (ULift.{u} (Fin (a.length + 1))))}
    {n : F.obj ((atWord 𝒞 b ⋙ A.value).obj Y) ≅ (T.module (b.length + 1)).obj K}
    (hn : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (b.length + 1))) n.hom)
    {n' : F.obj ((atWord 𝒞 a ⋙ A.value).obj Y) ≅ (T.module (a.length + 1)).obj K'}
    (hn' : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) n'.hom)
    {g : (T.module (b.length + 1)).obj K ⟶ (T.module (a.length + 1)).obj K'}
    (hg : n.hom ≫ g = F.map (A.value.map ((BundleRead.atWordMap 𝒞 i).app Y)) ≫ n'.hom)
    (hg' : P₁.IsHomLift (CommonSlots.changeLabels i.labelMap).1 g) :
    μ (systemRelabel i.labelMap) _ _ ≫
        (systemRelabel i.labelMap).map
          (hF.sameIso (wordAction A b Y) (j := m.app Y) (hm Y) hn).hom ≫
            SystemReading.labelHom hg' =
      (eqToHom (relabel_restrict i.labelMap (b.colour V)).symm ≫
          (systemRestrict _ X B a.length).map i.colourMap ⊗ₘ
        eqToHom (systemRelabel_comp (φ := firstLabel b.length) (χ := i.labelMap)
          (ω := firstLabel a.length) (fun _ => rfl) (S.obj Y)).symm) ≫
            (hF.sameIso (wordAction A a Y) (j := m.app Y) (hm Y) hn').hom := by
  let f := (BundleRead.atWordMap 𝒞 i).app Y
  have hp := A.colourValues.isHomLift_pair f
  have hc := A.colourValues.colour.hom.naturality f
  have ht := A.colourValues.toModule.naturality f
  have ha := A.colourValues.act.naturality f
  have h₁ := colours_eq_restrictColour (R := R) (V := V) i
  have h₂ := labelSets_toPath (x := x) (𝒱 := 𝒱) 1 i
  refine hF.sameIso_square (wordAction A b Y) (j := m.app Y) (hm Y) hn (φ := i.labelMap)
    i.surjective_labelMap (fun _ => rfl) (wordAction A a Y) (f := i.colourMap)
      (p := A.colourValues.pair.map f) ?_ ?_ ?_ ha.symm hn' hg hg'
  · exact (congrArg (P'.IsHomLift · _) (congrArg (NewLabels.besideMarked 1).map h₂)).mp hp
  · exact hc.trans (congrArg (_ ≫ ·) h₁)
  · exact ht.trans ((congrArg (_ ≫ ·) (M.map_id Y)).trans (Category.comp_id _))

variable {D : T.bundleRead.WordModules x U W}
  {e : ∀ a, D.obj a ⋙ T.module (a.length + 1) ≅ atWord 𝒞 a ⋙ A.value ⋙ F}
  (he : ∀ (a : LabelWord x 𝒱) (Y : 𝒞),
    P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((e a).hom.app Y))
  (hD : ∀ {a b : LabelWord x 𝒱} (f : a.Hom b), D.map f ≫ (e a).hom =
    (e b).hom ≫ Functor.whiskerRight (BundleRead.atWordMap 𝒞 f) (A.value ⋙ F))
  (hD' : ∀ (a : LabelWord x 𝒱) (Y : 𝒞),
    (T.module (a.length + 1)).map ((D.step a).app Y) ≫ (e a).hom.app (W.obj Y) =
      (e ((mul U).obj a)).hom.app Y ≫ F.map ((A.step a).inv.app Y))

include hD hD' in
/-- **The values of words** are the tensor products of their colours with the sheaves of modules at
the first point.  This commutes with the maps of words, and a further factor of the first label of
a word acts first. -/
theorem exists_systemWords (hP : HasTuples P) :
    ∃ ν : ∀ a : LabelWord x 𝒱, S ⋙ systemRelabel (firstLabel a.length) ⋙
        tensorLeft ((systemRestrict _ X B a.length).obj (a.colour V)) ≅ D.obj a,
      (∀ (a : LabelWord x 𝒱) (Y : 𝒞), (ν a).app Y =
        hF.sameIso (wordAction A a Y) (j := m.app Y) (hm Y) (m := ((e a).app Y).symm)
          (@IsHomLift.lift_id_inv _ _ _ _ P₁ _ _ _ ((e a).app Y) (he a Y))) ∧
      (∀ {a b : LabelWord x 𝒱} (i : a.Hom b) (Y : 𝒞),
        μ (systemRelabel i.labelMap) _ _ ≫ (systemRelabel i.labelMap).map ((ν b).hom.app Y) ≫
            (BundleRead.sheafTrans (D.isHomLift_map i)).app Y =
          (eqToHom (relabel_restrict i.labelMap (b.colour V)).symm ≫
              (systemRestrict _ X B a.length).map i.colourMap ⊗ₘ
            eqToHom (systemRelabel_comp (φ := firstLabel b.length) (χ := i.labelMap)
              (ω := firstLabel a.length) (fun _ => rfl) (S.obj Y)).symm) ≫ (ν a).hom.app Y) ∧
      ∀ (a : LabelWord x 𝒱) (Y : 𝒞),
        (systemRestrict _ X B a.length).map (a.colourMul V U) ▷ _ ≫
            (ν ((mul U).obj a)).hom.app Y ≫ (D.step a).app Y =
          δ (systemRestrict _ X B a.length) _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
            _ ◁ ((eqToHom (restrict_firstValue a.length _) ⊗ₘ 𝟙 _) ≫
              μ (systemRelabel (firstLabel a.length)) _ _ ≫
                (systemRelabel (firstLabel a.length)).map (hF.labelValue hm A.labelValues Y)) ≫
                  (ν a).hom.app (W.obj Y) := by
  have hn (a : LabelWord x 𝒱) (Y : 𝒞) :=
    @IsHomLift.lift_id_inv _ _ _ _ P₁ _ _ _ ((e a).app Y) (he a Y)
  refine ⟨fun a => NatIso.ofComponents (fun Y => hF.sameIso (wordAction A a Y) (j := m.app Y)
    (hm Y) (m := ((e a).app Y).symm) (hn a Y)) fun {Y Y'} f => ?_, fun a Y => rfl,
      fun {a b} i Y => ?_, fun a Y => ?_⟩
  · have h := hF.sameIso_naturality (wordAction A a Y) (j := m.app Y) (hm Y)
      (m := ((e a).app Y).symm) (hn a Y) (isMap_wordAction A a f) (j' := m.app Y') (hm Y')
        (m' := ((e a).app Y').symm) (hn a Y') (m.hom.naturality f).symm
          ((e a).inv.naturality f).symm
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
    exact h.symm
  · have h := sameIso_wordMap hF A hm i Y (n := ((e b).app Y).symm) (hn b Y)
      (n' := ((e a).app Y).symm) (hn a Y) (g := (D.map i).app Y) ?_ (D.isHomLift_map i Y)
    · exact (congrArg (μ (systemRelabel i.labelMap) _ _ ≫ (systemRelabel i.labelMap).map _ ≫ ·)
        (sheafHom_eq_labelHom (D.isHomLift_map i Y))).trans h
    · exact ((Iso.inv_comp_eq ((e b).app Y)).mpr (((Iso.eq_comp_inv ((e a).app Y)).mpr
        (NatTrans.congr_app (hD i) Y)).trans (Category.assoc _ _ _)))
  · let b := (mul U).obj a
    let n' : F.obj ((atWord 𝒞 b ⋙ A.value).obj Y) ≅
        (T.module (a.length + 1)).obj ((D.obj a).obj (W.obj Y)) :=
      F.mapIso ((A.step a).app Y).symm ≪≫ ((e a).app (W.obj Y)).symm
    have hs : P'.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1)))
        ((A.step a).app Y).hom := (A.isWordStep a).isHomLift Y
    have hs' := hF.keepsLifts.isHomLift (@IsHomLift.lift_id_inv _ _ _ _ P' _ _ _ _ hs)
    have hn' : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) n'.hom :=
      hs'.comp_right_id (hn a (W.obj Y))
    have h := hF.sameIso_naturality (wordAction A b Y) (j := m.app Y) (hm Y)
      (m := ((e b).app Y).symm) (hn b Y) (isMap_wordAction A b (𝟙 Y)) (j' := m.app Y) (hm Y)
        (m' := n') hn' (m.hom.naturality (𝟙 Y)).symm (κ := (D.step a).app Y) ?_
    · have hi : F.map ((A.step a).hom.app Y) ≫ n'.hom = ((e a).app (W.obj Y)).symm.hom :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e a).inv.app (W.obj Y))
          ((F.map_comp _ _).symm.trans ((congrArg F.map ((A.step a).hom_inv_id_app Y)).trans
            (F.map_id _)))).trans (Category.id_comp _))
      have step := sameIso_wordStep hF A hm hP a Y (hn a (W.obj Y)) hn' hi
      rw [S.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        id_tensorHom_id] at h
      exact comp_of_eq_id h step
    · exact ((Iso.inv_comp_eq ((e b).app Y)).mpr (((Iso.eq_comp_inv ((e a).app (W.obj Y))).mpr
        (hD' a Y)).trans (Category.assoc _ _ _))).trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) ((atWord 𝒞 b ⋙ A.value ⋙ F).map_id Y).symm))

end MainEquivalence.LabelWord

end
