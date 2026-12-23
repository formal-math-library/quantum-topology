import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Inverses
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.NaturalityStructure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.NaturalityUnit

/-!
# The squares of the braiding are matched

When the syllepsis is matched, so is the square of the braiding at any two sentences, provided it
is at a braiding of two letters with a third letter and at each generator with a letter.

## Main results

* `isMatchedClass_braidingNat`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t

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
  [hσ : ∀ a b : ModelWords I,
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P (syllepsis a b).hom]

include hR hσ

/-- The square at the left unitor of the unit is matched. -/
theorem isMatchedClass_braidingNat_leftUnitor_one (c : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom
      (𝟙 c)).hom := by
  obtain ⟨w⟩ := c
  induction w with
  | unit =>
    have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitSplit (unit : ModelWords I)).hom :=
      isMatchedClass_braidingUnitSplit_unit
    have := isMatchedClass_braidingUnitIso_of_braidingUnitSplit (gen := gen)
      (genSquare := genSquare)
      (P := P) (unit : ModelWords I)
    have := isMatchedClass_braidingNat_unit_leftUnitor
      (gen := gen) (genSquare := genSquare) (P := P) (unit : ModelWords I) this
    exact isMatchedClass_braidingNat_idRight _ _
  | of x =>
    have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitSplit (ClassWords.mk (.of x) : ModelWords I)).hom :=
      isMatchedClass_braidingUnitSplit_letter x
    have := isMatchedClass_braidingUnitIso_of_braidingUnitSplit (gen := gen)
      (genSquare := genSquare)
      (P := P) (ClassWords.mk (.of x) : ModelWords I)
    have := isMatchedClass_braidingNat_unit_leftUnitor
      (gen := gen) (genSquare := genSquare) (P := P) (ClassWords.mk (.of x) : ModelWords I) this
    exact isMatchedClass_braidingNat_idRight _ _
  | tensor p q hp hq => exact isMatchedClass_braidingNat_idTensor _ ⟨p⟩ ⟨q⟩

/-- The comparison of the braiding with the unit is matched. -/
theorem isMatchedClass_braidingUnitIso_word (a : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a).hom :=
  have := isMatchedClass_braidingNat_leftUnitor_one (gen := gen) (genSquare := genSquare) (P := P) a
  have := isMatchedClass_braidingNat_idLeft (R := LayerReading.ofGenerators gen genSquare) (P := P)
    (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom a
  isMatchedClass_braidingUnitIso_of_nat a (hasMatchedInverse_braiding_of_syllepsis a unit)

/-- A square is matched at every word behind when it is at every letter. -/
theorem isMatchedClass_braidingNat_of_letters {a a' : ModelWords I} (f : a ⟶ a')
    (hf : ∀ z : Q.Obj, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat f (𝟙 (ClassWords.mk (.of z) : ModelWords I))).hom)
    (c : ModelWords I) : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat f (𝟙 c)).hom := by
  obtain ⟨w⟩ := c
  induction w with
  | unit =>
    have := isMatchedClass_braidingUnitIso_word (gen := gen) (genSquare := genSquare) (P := P) a
    have := isMatchedClass_braidingUnitIso_word (gen := gen) (genSquare := genSquare) (P := P) a'
    exact isMatchedClass_braidingNat_unit f
  | of z => exact hf z
  | tensor p q hp hq => exact isMatchedClass_braidingNat_idTensor f ⟨p⟩ ⟨q⟩

/-- The squares at braidings are matched when they are at those of two letters with a third. -/
theorem isMatchedClass_braidingNat_braiding
    (h₃ : ∀ x y z : Q.Obj, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 (ClassWords.mk (.of x) : ModelWords I))
        (braiding (ClassWords.mk (.of y) : ModelWords I)
          (ClassWords.mk (.of z) : ModelWords I))).hom)
    (a b c : ModelWords I) : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass
      P (braidingNat (braiding a b) (𝟙 c)).hom := by
  let R := LayerReading.ofGenerators (obj := I.obj) gen genSquare
  have hl := isMatchedClass_braidingNat_leftUnitor_id (R := R) (P := P)
    isMatchedClass_braidingNat_leftUnitor_one
  have hr := isMatchedClass_braidingNat_rightUnitor (R := R) (P := P)
    isMatchedClass_braidingNat_leftUnitor_one
  have hla := fun x c => have := hl x c
    isMatchedClass_braidingNat_inverse (R := R) (P := P)
      (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor x)) c
  have hra := fun x c => have := hr x c
    isMatchedClass_braidingNat_inverse (R := R) (P := P)
      (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor x)) c
  have ha := isMatchedClass_braidingNat_associator (R := R) (P := P)
  have hai := isMatchedClass_braidingNat_associatorInv (R := R) (P := P)
  have hsplit : ∀ (p : ModelWords I),
      (∀ q r : ModelWords I, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass
        P (braidingSplitForward p q r).hom) →
      ∀ q r : ModelWords I, ∀ c,
        (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (braidingNat (braiding p q) (𝟙 c)).hom →
        (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (braidingNat (braiding p r) (𝟙 c)).hom →
        (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (braidingNat (braiding p (tensorObj q r)) (𝟙 c)).hom := by
    intro p hp q r c hq hr'
    have := hp q r
    have := hai p q r c
    have := ha q p r c
    have := hai q r p c
    have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (braiding p q) (𝟙 r) c
    have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (𝟙 q) (braiding p r) c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
      (tensorHom (braiding p q) (𝟙 r)) (associator q p r).hom c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P) (associator p q r).inv
      (tensorHom (braiding p q) (𝟙 r) ≫ (associator q p r).hom) c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
      (tensorHom (𝟙 q) (braiding p r)) (associator q r p).inv c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
      ((associator p q r).inv ≫ tensorHom (braiding p q) (𝟙 r) ≫ (associator q p r).hom)
      (tensorHom (𝟙 q) (braiding p r) ≫ (associator q r p).inv) c
    exact isMatchedClass_braidingNat_of_iso (braidingSplitForward p q r).symm (Iso.refl (𝟙 c))
  obtain ⟨w⟩ := a
  induction w generalizing b c with
  | unit =>
    obtain ⟨v⟩ := b
    induction v generalizing c with
    | unit =>
      have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (braidingUnitSplit (unit : ModelWords I)).hom :=
        isMatchedClass_braidingUnitSplit_unit
      have := hla unit c
      have := hra unit c
      have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
        (SymmetricMonoidalBicategoryData.rightUnitor (unit : ModelWords I)).inv
        (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).inv c
      exact isMatchedClass_braidingNat_of_iso (braidingUnitSplit (unit : ModelWords I)).symm
        (Iso.refl (𝟙 c))
    | of x =>
      have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (unitBraidingSplit (ClassWords.mk (.of x) : ModelWords I)).hom :=
        isMatchedClass_unitBraidingSplit x
      have := hl (ClassWords.mk (.of x) : ModelWords I) c
      have := hr (ClassWords.mk (.of x) : ModelWords I) c
      have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
        (SymmetricMonoidalBicategoryData.leftUnitor (ClassWords.mk (.of x) : ModelWords I)).hom
        (SymmetricMonoidalBicategoryData.rightUnitor (ClassWords.mk (.of x) : ModelWords I)).hom c
      exact isMatchedClass_braidingNat_of_iso
        (unitBraidingSplit (ClassWords.mk (.of x) : ModelWords I)).symm
        (Iso.refl (𝟙 c))
    | tensor q r ihq ihr =>
      exact hsplit unit
        (fun q r => ⟨⟨_, isMatched_braidingSplitForward_unit hR.congruence q.word r.word, rfl⟩⟩)
        ⟨q⟩ ⟨r⟩ c (ihq c) (ihr c)
  | of x =>
    obtain ⟨v⟩ := b
    induction v generalizing c with
    | unit =>
      have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (braidingUnitSplit (ClassWords.mk (.of x) : ModelWords I)).hom :=
        isMatchedClass_braidingUnitSplit_letter x
      have := hla (ClassWords.mk (.of x) : ModelWords I) c
      have := hra (ClassWords.mk (.of x) : ModelWords I) c
      have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
        (SymmetricMonoidalBicategoryData.rightUnitor (ClassWords.mk (.of x) : ModelWords I)).inv
        (SymmetricMonoidalBicategoryData.leftUnitor (ClassWords.mk (.of x) : ModelWords I)).inv c
      exact isMatchedClass_braidingNat_of_iso
        (braidingUnitSplit (ClassWords.mk (.of x) : ModelWords I)).symm
        (Iso.refl (𝟙 c))
    | of y =>
      refine isMatchedClass_braidingNat_of_letters _ (fun z => ?_) c
      have := h₃ z x y
      exact isMatchedClass_braidingNat_idRight _ _
    | tensor q r ihq ihr =>
      exact hsplit (ClassWords.mk (.of x) : ModelWords I)
        (fun q r => ⟨⟨_, isMatched_braidingSplitForward_letter hR.congruence x q.word r.word, rfl⟩⟩)
        ⟨q⟩ ⟨r⟩ c (ihq c) (ihr c)
  | tensor p q hp hq =>
    let p' : ModelWords I := ClassWords.mk p
    let q' : ModelWords I := ClassWords.mk q
    suffices (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (braiding (tensorObj p' q') b) (𝟙 c)).hom from this
    have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorSplit p' q' b).hom :=
      ⟨⟨_, isMatched_hexagonatorSplit hR.congruence p q b.word, rfl⟩⟩
    have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (braiding p' b) (𝟙 c)).hom := hp b c
    have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (braiding q' b) (𝟙 c)).hom := hq b c
    have := ha p' q' b c
    have := hai p' b q' c
    have := ha b p' q' c
    have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (𝟙 p') (braiding q' b) c
    have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (braiding p' b) (𝟙 q') c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P) (associator p' b q').inv
      (tensorHom (braiding p' b) (𝟙 q')) c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
      (tensorHom (𝟙 p') (braiding q' b))
      ((associator p' b q').inv ≫ tensorHom (braiding p' b) (𝟙 q')) c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P)
      (tensorHom (𝟙 p') (braiding q' b) ≫ (associator p' b q').inv ≫
        tensorHom (braiding p' b) (𝟙 q'))
      (associator b p' q').hom c
    have := isMatchedClass_braidingNat_comp_id (R := R) (P := P) (associator p' q' b).hom
      ((tensorHom (𝟙 p') (braiding q' b) ≫ (associator p' b q').inv ≫
        tensorHom (braiding p' b) (𝟙 q')) ≫
        (associator b p' q').hom) c
    exact isMatchedClass_braidingNat_of_iso (hexagonatorSplit p' q' b).symm (Iso.refl (𝟙 c))

/-- The square of the braiding at a sentence with an identity behind is matched. -/
theorem isMatchedClass_braidingNat_id_right
    (hgen : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (z : Q.Obj),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (Sentence.of h : (ClassWords.mk a : ModelWords I) ⟶ ⟨b⟩)
        (𝟙 (ClassWords.mk (.of z) : ModelWords I))).hom)
    (h₃ : ∀ x y z : Q.Obj, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 (ClassWords.mk (.of x) : ModelWords I))
        (braiding (ClassWords.mk (.of y) : ModelWords I)
          (ClassWords.mk (.of z) : ModelWords I))).hom) :
    ∀ {a b : Word Q.Obj} (f : Sentence Q.Hom a b) (c : ModelWords I),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (braidingNat (f : (ClassWords.mk a : ModelWords I) ⟶ ⟨b⟩) (𝟙 c)).hom
  | _, _, .of h, c => isMatchedClass_braidingNat_of_letters _ (hgen h) c
  | _, _, .id a, c => isMatchedClass_braidingNat_id ⟨a⟩ c
  | _, _, .idInv a, c => ⟨(isMatchedClass_braidingNat_id
      (R := LayerReading.ofGenerators gen genSquare) (P := P)
      (ClassWords.mk a : ModelWords I) c).exists_iso⟩
  | _, _, .assoc x y z, c => isMatchedClass_braidingNat_associator ⟨x⟩ ⟨y⟩ ⟨z⟩ c
  | _, _, .assocInv x y z, c => isMatchedClass_braidingNat_associatorInv ⟨x⟩ ⟨y⟩ ⟨z⟩ c
  | _, _, .leftUnitor x, c => isMatchedClass_braidingNat_leftUnitor_id
      isMatchedClass_braidingNat_leftUnitor_one ⟨x⟩ c
  | _, _, .leftUnitorInv x, c =>
    have := isMatchedClass_braidingNat_leftUnitor_id (R := LayerReading.ofGenerators gen genSquare)
      (P := P) isMatchedClass_braidingNat_leftUnitor_one (ClassWords.mk x : ModelWords I) c
    isMatchedClass_braidingNat_inverse (R := LayerReading.ofGenerators gen genSquare) (P := P)
      (WeakInverse.ofEquivalence
        (SymmetricMonoidalBicategoryData.leftUnitor (ClassWords.mk x : ModelWords I))) c
  | _, _, .rightUnitor x, c => isMatchedClass_braidingNat_rightUnitor
      isMatchedClass_braidingNat_leftUnitor_one ⟨x⟩ c
  | _, _, .rightUnitorInv x, c =>
    have := isMatchedClass_braidingNat_rightUnitor (R := LayerReading.ofGenerators gen genSquare)
      (P := P) isMatchedClass_braidingNat_leftUnitor_one (ClassWords.mk x : ModelWords I) c
    isMatchedClass_braidingNat_inverse (R := LayerReading.ofGenerators gen genSquare) (P := P)
      (WeakInverse.ofEquivalence
        (SymmetricMonoidalBicategoryData.rightUnitor (ClassWords.mk x : ModelWords I))) c
  | _, _, .braiding a b, c => isMatchedClass_braidingNat_braiding h₃ ⟨a⟩ ⟨b⟩ c
  | _, _, .braidingInv a b, c =>
      ⟨(isMatchedClass_braidingNat_braiding h₃ (ClassWords.mk b : ModelWords I) ⟨a⟩ c).exists_iso⟩
  | _, _, .comp f g, c =>
    have := isMatchedClass_braidingNat_id_right hgen h₃ f c
    have := isMatchedClass_braidingNat_id_right hgen h₃ g c
    isMatchedClass_braidingNat_comp_id _ _ c
  | _, _, .tensor f g, c =>
    have := isMatchedClass_braidingNat_id_right hgen h₃ f c
    have := isMatchedClass_braidingNat_id_right hgen h₃ g c
    isMatchedClass_braidingNat_tensor _ _ c

/-- The square of the braiding at two sentences is matched. -/
theorem isMatchedClass_braidingNat
    (hgen : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (z : Q.Obj),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (Sentence.of h : (ClassWords.mk a : ModelWords I) ⟶ ⟨b⟩)
        (𝟙 (ClassWords.mk (.of z) : ModelWords I))).hom)
    (h₃ : ∀ x y z : Q.Obj, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 (ClassWords.mk (.of x) : ModelWords I))
        (braiding (ClassWords.mk (.of y) : ModelWords I)
          (ClassWords.mk (.of z) : ModelWords I))).hom)
    {a a' b b' : ModelWords I} (f : a ⟶ a') (g : b ⟶ b') :
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (braidingNat f g).hom :=
  have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
    (braidingNat f (𝟙 b)).hom := isMatchedClass_braidingNat_id_right hgen h₃ f b
  have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
    (braidingNat g (𝟙 a')).hom := isMatchedClass_braidingNat_id_right hgen h₃ g a'
  have := isMatchedClass_braidingNat_idLeft (R := LayerReading.ofGenerators gen genSquare) (P := P)
    g a'
  isMatchedClass_braidingNat_split f g

end Canon.SymmetricMonoidalComputad.LayerReading
