import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Hexagonators

/-!
# Braidings have matched inverses

The square of the exchange of two letters cancels against the opposite one by the involution, so
their syllepsis is matched when involutions are in the congruence. Along the splittings, every
braiding of words then has a matched inverse.

## Main results

* `SymmetricMonoidalComputad.LayerReading.isMatched_syllepsis_letters`.
* `SymmetricMonoidalComputad.LayerReading.hasMatchedInverse_braiding`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t

/-- Two opposite equivalence squares cancel as the composite of their cancellations. -/
theorem BicatSquare.isNatural_equivalenceSquare_cancel {B : Type u} [Bicategory.{w, v} B]
    {a a' b b' : B} (α : a ≌ b) (α' : a' ≌ b') {f : a ⟶ a'} {g : a' ⟶ a} (p : f ≫ g ≅ 𝟙 a) :
    BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.equivalenceSquare α f α'.hom)
        (BicatSquare.equivalenceSquare α' g α.hom))
      (BicatSquare.idSides α.hom) p.hom (cancelIso₃ α.counit p α'.unit.symm).hom := by
  simp only [BicatSquare.IsNatural]
  dsimp [BicatSquare.equivalenceSquare, cancelIso₃, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ f ◁ α'.unit.hom ▷ (g ≫ α.hom) ⊗≫
        (α.unit.hom ▷ (f ≫ (α'.hom ≫ α'.inv) ≫ g ≫ α.hom) ≫
          (α.hom ≫ α.inv) ◁ (f ◁ α'.unit.inv ▷ (g ≫ α.hom))) ⊗≫
        (α.hom ≫ α.inv) ◁ p.hom ▷ α.hom ⊗≫ α.hom ◁ α.counit.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (α'.unit.hom ≫ α'.unit.inv) ▷ (g ≫ α.hom) ⊗≫
        (α.unit.hom ▷ ((f ≫ g) ≫ α.hom) ≫ (α.hom ≫ α.inv) ◁ (p.hom ▷ α.hom)) ⊗≫
        α.hom ◁ α.counit.hom ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p.hom ▷ α.hom ⊗≫ leftZigzag α.unit.hom α.counit.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, ← whisker_exchange]
        simp only [leftZigzag]
        bicategory
    _ = _ := by rw [α.left_triangle_hom]; bicategory

namespace SymmetricMonoidalComputad.LayerReading

section

open SymmetricMonoidalBicategory

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type t}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {gen : ∀ {a b : Word O}, H a b → ∀ l : List O, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word O} (h : H a b) (l : List O),
    BicatSquare (a.reading obj l) (b.reading obj l) (tensorHom (hom h) (𝟙 (nest obj l)))
      ((gen h l).eval obj layerHom)}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- The syllepsis of two letters is matched by their involution. -/
theorem isMatched_syllepsis_letters (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (x y : O) (hinv : ∀ l, P ((Move.involution x y l).eval obj layerHom)) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .id (.tensor (.of x) (.of y))) (g := .comp (.braiding (.of x) (.of y))
        (.braiding (.of y) (.of x))) (syllepsis (obj x) (obj y)) := fun l => by
  refine ⟨((Move.involution x y l).eval obj layerHom).symm, h.symm (hinv l), ?_⟩
  simp only [Matches, square]
  refine BicatSquare.IsNatural.inv_cells
    (p := tensorIso (syllepsis (obj x) (obj y)).symm (Iso.refl (𝟙 (nest obj l))))
    (q := (Move.involution x y l).eval obj layerHom) ?_
  simp only [braidReading, letterBraidReading, PathReading.swap]
  have core : BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.changeEnds (associatorReadingIso (obj x) (obj y) (nest obj l)).symm
          (associatorReadingIso (obj y) (obj x) (nest obj l)).symm
          (BicatSquare.changeSides (Iso.refl _) (ρ_ (swapHead (obj x) (obj y) (nest obj l))).symm
            (swapHeadSquare (obj x) (obj y) (nest obj l))))
        (BicatSquare.changeEnds (associatorReadingIso (obj y) (obj x) (nest obj l)).symm
          (associatorReadingIso (obj x) (obj y) (nest obj l)).symm
          (BicatSquare.changeSides (Iso.refl _) (ρ_ (swapHead (obj y) (obj x) (nest obj l))).symm
            (swapHeadSquare (obj y) (obj x) (nest obj l)))))
      (BicatSquare.idSides ((associator (obj x) (obj y) (nest obj l)).hom ≫
        tensorHom (𝟙 (obj x)) (𝟙 (tensorObj (obj y) (nest obj l))) ≫ 𝟙 _))
      (cancelTensorRight (syllepsis (obj x) (obj y)).symm (nest obj l)).hom
      ((whiskerRightIso (ρ_ (swapHead (obj x) (obj y) (nest obj l))) _ ≪≫
        whiskerLeftIso _ (ρ_ (swapHead (obj y) (obj x) (nest obj l))) ≪≫
        swapHeadInvolution (obj x) (obj y) (nest obj l))).hom := by
    refine BicatSquare.IsNatural.congr
      ((BicatSquare.isCompatible_changeEnds _ _ _).comp (BicatSquare.isCompatible_changeEnds _ _ _))
      (BicatSquare.isCompatible_idSides _) ?_
    rw [BicatSquare.comp_changeSides, swapHeadInvolution_eq,
      ← BicatSquare.changeSides_refl (BicatSquare.idSides _)]
    refine (BicatSquare.isNatural_equivalenceSquare_cancel (associator (obj x) (obj y) (nest obj l))
      (associator (obj y) (obj x) (nest obj l))
      (cancelTensorRight (syllepsis (obj x) (obj y)).symm (nest obj l))).changeSides ?_ ?_
    · simp [whiskerLeftIso, whiskerRightIso]
    · simp [whiskerLeftIso, whiskerRightIso]
  refine core.changeSides ?_ ?_
  · simp
  · change ((whiskerLeftIso _ (λ_ _).symm ≪≫ (α_ _ _ _).symm) : _ ≅ _).symm.hom ≫
      (whiskerLeftIso _ (ρ_ _) ≪≫ swapHeadInvolution (obj x) (obj y) (nest obj l)).hom = _
    generalize swapHeadInvolution (obj x) (obj y) (nest obj l) = W
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_inv, Iso.symm_inv, Iso.trans_inv]
    bicategory

end

section

open SymmetricMonoidalPresentation

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B} {G : List Q.Obj → List Q.Obj → Type t}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  {gen : ∀ {a b : Word Q.Obj}, Q.Hom a b → ∀ l : List Q.Obj, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (l : List Q.Obj),
      BicatSquare (a.reading I.obj l) (b.reading I.obj l) (tensorHom (I.hom h) (𝟙 (nest I.obj l)))
        ((gen h l).eval I.obj layerHom)}
  [hR : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P]

include hR

/-- The splitting of the braiding with a product in the second place is matched. -/
instance isMatchedClass_braidingSplitForward (a b c : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingSplitForward a b c).hom := by
  simp only [braidingSplitForward, hexagonExchange, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  infer_instance

set_option maxHeartbeats 4000000 in
-- The value of the class unfolds to that of the cell.
/-- The unit cell of the braiding of the unit with itself is matched. -/
theorem isMatchedClass_braidingUnitSplit_unit :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitSplit (unit : ModelWords I)).hom :=
  ⟨⟨_, isMatched_braidingUnitSplit_unit hR.congruence, rfl⟩⟩

set_option maxHeartbeats 4000000 in
-- The value of the class unfolds to that of the cell.
/-- The unit cell of the braiding of a letter with the unit is matched. -/
theorem isMatchedClass_braidingUnitSplit_letter (x : Q.Obj) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitSplit (ClassWords.mk (.of x) : ModelWords I)).hom :=
  ⟨⟨_, isMatched_braidingUnitSplit_letter hR.congruence x, rfl⟩⟩

set_option maxHeartbeats 4000000 in
-- The value of the class unfolds to that of the cell.
/-- The cell of the braiding of the unit with a letter is matched. -/
theorem isMatchedClass_unitBraidingSplit (x : Q.Obj) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (unitBraidingSplit (ClassWords.mk (.of x) : ModelWords I)).hom :=
  ⟨⟨_, isMatched_unitBraidingSplit hR.congruence x, rfl⟩⟩

variable (hinv : ∀ (x y : Q.Obj) (l : List Q.Obj),
    P ((Move.involution x y l).eval I.obj layerHom))

include hinv

/-- The syllepsis of two letters is matched. -/
theorem isMatchedClass_syllepsis_letters (x y : Q.Obj) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis (ClassWords.mk (.of x) : ModelWords I) (ClassWords.mk (.of y))).hom :=
  ⟨⟨_, isMatched_syllepsis_letters hR.congruence x y (hinv x y), rfl⟩⟩

/-- Every braiding has a matched inverse. -/
theorem hasMatchedInverse_braiding : ∀ a b : ModelWords I,
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).HasMatchedInverse P (braiding a b)
  | ⟨v⟩, ⟨w⟩ => by
    induction v generalizing w with
    | tensor p q hp hq =>
      let a : ModelWords I := ⟨p⟩
      let b : ModelWords I := ⟨q⟩
      let c : ModelWords I := ⟨w⟩
      have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (hexagonatorSplit a b c).hom :=
        ⟨⟨_, isMatched_hexagonatorSplit hR.congruence p q w, rfl⟩⟩
      have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (hexagonatorSplit a b c).inv := isMatchedClass_inv _
      have h := ((hasMatchedInverse_associator a b c).comp
        ((((hasMatchedInverse_id a).tensor (hq w)).comp
            ((hasMatchedInverse_associatorInv a c b).comp
              ((hp w).tensor (hasMatchedInverse_id b)))).comp
          (hasMatchedInverse_associator c a b))).of_iso (hexagonatorSplit a b c).symm
      exact h
    | unit =>
      induction w with
      | unit =>
        have := isMatchedClass_braidingUnitSplit_unit (gen := gen) (genSquare := genSquare)
          (P := P)
        exact ((hasMatchedInverse_rightUnitorInv _).comp (hasMatchedInverse_leftUnitorInv _)).of_iso
          (braidingUnitSplit (unit : ModelWords I)).symm
      | of x =>
        have := isMatchedClass_unitBraidingSplit (gen := gen)
          (genSquare := genSquare) (P := P) x
        exact ((hasMatchedInverse_leftUnitor _).comp (hasMatchedInverse_rightUnitor _)).of_iso
          (unitBraidingSplit (ClassWords.mk (.of x) : ModelWords I)).symm
      | tensor p q hp hq =>
        let a : ModelWords I := (unit : ModelWords I)
        let b : ModelWords I := ⟨p⟩
        let c : ModelWords I := ⟨q⟩
        have h := (((hasMatchedInverse_associatorInv a b c).comp
          ((hp.tensor (hasMatchedInverse_id c)).comp (hasMatchedInverse_associator b a c))).comp
          (((hasMatchedInverse_id b).tensor hq).comp
              (hasMatchedInverse_associatorInv b c a))).of_iso
            (braidingSplitForward a b c).symm
        exact h
    | of x =>
      induction w with
      | unit =>
        have := isMatchedClass_braidingUnitSplit_letter (gen := gen)
          (genSquare := genSquare) (P := P) x
        exact ((hasMatchedInverse_rightUnitorInv _).comp (hasMatchedInverse_leftUnitorInv _)).of_iso
          (braidingUnitSplit (ClassWords.mk (.of x) : ModelWords I)).symm
      | of y =>
        exact .of_weakInverse (braidingInverse _ _) 
          (hu := isMatchedClass_syllepsis_letters hinv x y)
          (hv := isMatchedClass_inv _ (hη := isMatchedClass_syllepsis_letters hinv y x))
      | tensor p q hp hq =>
        let a : ModelWords I := (ClassWords.mk (.of x) : ModelWords I)
        let b : ModelWords I := ⟨p⟩
        let c : ModelWords I := ⟨q⟩
        have h := (((hasMatchedInverse_associatorInv a b c).comp
          ((hp.tensor (hasMatchedInverse_id c)).comp (hasMatchedInverse_associator b a c))).comp
          (((hasMatchedInverse_id b).tensor hq).comp
              (hasMatchedInverse_associatorInv b c a))).of_iso
            (braidingSplitForward a b c).symm
        exact h

end

end SymmetricMonoidalComputad.LayerReading

end Canon
