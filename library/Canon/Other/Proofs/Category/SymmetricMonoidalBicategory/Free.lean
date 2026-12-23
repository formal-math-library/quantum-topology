import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free.Objects

/-!
# The symmetric monoidal bicategory of a presentation

For a presentation `P`, the objects are words, the 1-morphisms are sentences, and the 2-morphisms
are paragraphs up to the equations that hold in every model of `P`. These are the equations forced
by the symmetric monoidal bicategory axioms and the relations, so this is the free symmetric
monoidal bicategory on `P`.

The construction works for any family of models of `P`, in any universes: paragraphs up to
equality of their values in every member of the family form a symmetric monoidal bicategory. The
presented one is the case of the family of all models in the universe of the generators.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u i t v w

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {ι : Type i} {C : ι → Type t}
  [∀ k, Bicategory.{w, v} (C k)] [∀ k, SymmetricMonoidalBicategory (C k)]

/-- Two paragraphs are equivalent when they have the same value in every member of the family. -/
def paragraphSetoid (F : ∀ k, P.Model (C k)) {a b : Word P.Obj}
    (f g : Sentence P.Hom a b) : Setoid (P.toSymmetricMonoidalComputad.Paragraph f g) where
  r η θ := ∀ k, (F k).toInterpretation.eval₂ η = (F k).toInterpretation.eval₂ θ
  iseqv := ⟨fun _ _ ↦ rfl, fun h k ↦ (h k).symm, fun h h' k ↦ (h k).trans (h' k)⟩

/-- The objects of `F(P)`, carrying the bicategory of classes of paragraphs for a family of
models. -/
def ClassWords (_ : ∀ k, P.Model (C k)) : Type u := Free P

namespace ClassWords

variable {F : ∀ k, P.Model (C k)}

/-- The object of a word. -/
abbrev mk (a : Word P.Obj) : ClassWords F := (⟨a⟩ : Free P)

/-- The word of an object. -/
abbrev word (a : ClassWords F) : Word P.Obj := Free.word a

/-- The 1-morphisms are sentences. -/
instance categoryStruct : CategoryStruct (ClassWords F) where
  Hom a b := Sentence P.Hom a.word b.word
  id a := .id a.word
  comp f g := .comp f g

/-- A 2-morphism: a class of paragraphs. -/
abbrev Cell {a b : ClassWords F} (f g : a ⟶ b) : Type u := Quotient (paragraphSetoid F f g)

/-- The class of a paragraph. -/
abbrev cellMk {a b : ClassWords F} {f g : a ⟶ b}
    (η : P.toSymmetricMonoidalComputad.Paragraph f g) : Cell f g := Quotient.mk _ η

/-- Two classes are equal when their representatives agree in every member. -/
theorem cell_eq {a b : ClassWords F} {f g : a ⟶ b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}
    (h : ∀ k, (F k).toInterpretation.eval₂ η = (F k).toInterpretation.eval₂ θ) :
    cellMk η = cellMk θ :=
  Quotient.sound h

/-- Equivalent paragraphs have the same value in a member. -/
theorem eval_eq {a b : ClassWords F} {f g : a ⟶ b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g} (h : paragraphSetoid F f g η θ)
    (k : ι) :
    (F k).toInterpretation.eval₂ η = (F k).toInterpretation.eval₂ θ :=
  h k

/-- Sentences with classes of paragraphs form a category. -/
instance homCategory (a b : ClassWords F) : Category.{u} (a ⟶ b) where
  Hom := Cell
  id f := cellMk (.id f)
  comp := Quotient.map₂ Paragraph.comp (by
    intro η η' h θ θ' h' k; exact congrArg₂ (· ≫ ·) (eval_eq h k) (eval_eq h' k))
  id_comp := by rintro f g ⟨η⟩; refine cell_eq ?_; intro i₀; exact (Category.id_comp _)
  comp_id := by rintro f g ⟨η⟩; refine cell_eq ?_; intro i₀; exact (Category.comp_id _)
  assoc := by rintro f g h k ⟨η⟩ ⟨θ⟩ ⟨ζ⟩; refine cell_eq ?_; intro i₀; exact (Category.assoc _ _ _)

/-- The class of a coherence cell, as an isomorphism. -/
def cohIso {a b : ClassWords F} {f g : a ⟶ b} (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    f ≅ g where
  hom := cellMk (.coh c)
  inv := cellMk (.cohInv c)
  hom_inv_id := by
    refine cell_eq ?_; intro i₀; exact Iso.hom_inv_id _
  inv_hom_id := by
    refine cell_eq ?_; intro i₀; exact Iso.inv_hom_id _

/-- Whiskering of a class on the left. -/
def whiskerLeftCell {a b c : ClassWords F} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h :=
  Quotient.lift
    (fun η : P.toSymmetricMonoidalComputad.Paragraph g h ↦
      cellMk (a := a) (b := c) (f := f ≫ g) (g := f ≫ h) (Paragraph.whiskerLeft f η))
    (fun η η' h ↦ cell_eq (by intro k; exact congrArg (_ ◁ ·) (eval_eq h k))) η

/-- Whiskering of a class on the right. -/
def whiskerRightCell {a b c : ClassWords F} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c) :
    f ≫ k ⟶ g ≫ k :=
  Quotient.lift
    (fun η : P.toSymmetricMonoidalComputad.Paragraph f g ↦
      cellMk (a := a) (b := c) (f := f ≫ k) (g := g ≫ k) (Paragraph.whiskerRight η k))
    (fun η η' h ↦ cell_eq (by intro k; exact congrArg (· ▷ _) (eval_eq h k))) η

/-- The tensor product of two sentences. -/
def tensorSentence {a a' b b' : ClassWords F} (f : a ⟶ a') (g : b ⟶ b') :
    ClassWords.mk (F := F) (.tensor a.word b.word) ⟶
      ClassWords.mk (F := F) (.tensor a'.word b'.word) :=
  Sentence.tensor (H := P.Hom) f g

open SymmetricMonoidalBicategoryData in
/-- The tensor product of two classes. -/
def tensorCell {a a' b b' : ClassWords F} {f g : a ⟶ a'} {f' g' : b ⟶ b'} (η : f ⟶ g)
    (θ : f' ⟶ g') :
    tensorSentence f f' ⟶ tensorSentence g g' :=
  Quotient.lift₂
    (fun (η : P.toSymmetricMonoidalComputad.Paragraph f g)
        (θ : P.toSymmetricMonoidalComputad.Paragraph f' g') ↦
      cellMk (f := tensorSentence f f') (g := tensorSentence g g') (Paragraph.tensor η θ))
    (fun η θ η' θ' h h' ↦ cell_eq (by
      intro k; exact congrArg₂ (fun x y ↦ tensorHom₂ x y) (eval_eq h k) (eval_eq h' k))) η θ

/-- Words, sentences and classes of paragraphs form a bicategory. -/
instance bicategory : Bicategory.{u, u} (ClassWords F) where
  whiskerLeft f _ _ η := whiskerLeftCell f η
  whiskerRight η k := whiskerRightCell η k
  associator f g h := Iso.symm
    (cohIso (Coherence.compAssoc (G := P.toSymmetricMonoidalComputad) f g h))
  leftUnitor f := cohIso (Coherence.idComp (G := P.toSymmetricMonoidalComputad) f)
  rightUnitor f := cohIso (Coherence.compId (G := P.toSymmetricMonoidalComputad) f)
  whiskerLeft_id f g := by
    refine cell_eq ?_; intro i₀; exact Bicategory.whiskerLeft_id _ _
  whiskerLeft_comp := by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩
    refine cell_eq ?_; intro i₀; exact (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft := by
    rintro a b f g ⟨η⟩; refine cell_eq ?_; intro i₀; exact (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft := by
    rintro a b c d f g h h' ⟨η⟩
    refine cell_eq ?_; intro i₀; exact (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight f g := by
    refine cell_eq ?_; intro i₀; exact Bicategory.id_whiskerRight _ _
  comp_whiskerRight := by
    rintro a b c f g h ⟨η⟩ ⟨θ⟩ i
    refine cell_eq ?_; intro i₀; exact (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id := by
    rintro a b f g ⟨η⟩; refine cell_eq ?_; intro i₀; exact (Bicategory.whiskerRight_id _)
  whiskerRight_comp := by
    rintro a b c d f f' ⟨η⟩ g h
    refine cell_eq ?_; intro i₀; exact (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc := by
    rintro a b c d f g g' ⟨η⟩ h; refine cell_eq ?_; intro i₀; exact (Bicategory.whisker_assoc _ _ _)
  whisker_exchange := by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩
    refine cell_eq ?_; intro i₀; exact (Bicategory.whisker_exchange _ _)
  pentagon f g h i := by
    refine cell_eq ?_; intro i₀; exact Bicategory.pentagon _ _ _ _
  triangle f g := by
    refine cell_eq ?_; intro i₀; exact Bicategory.triangle _ _

/-- The value of a pair of sentences, as a 1-morphism of pairs. -/
abbrev evalPair {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (I : P.Model M)
    {a b : ClassWords F × ClassWords F} (f : a ⟶ b) :
    (I.evalObj a.1.word, I.evalObj a.2.word) ⟶ (I.evalObj b.1.word, I.evalObj b.2.word) :=
  (I.evalHom f.1, I.evalHom f.2)

open SymmetricMonoidalBicategoryData in
/-- The tensor product of the bicategory of classes. -/
def tensorPseudofunctor : Pseudofunctor (ClassWords F × ClassWords F) (ClassWords F) where
  obj a := mk (.tensor a.1.word a.2.word)
  map f := tensorSentence f.1 f.2
  map₂ η := tensorCell η.1 η.2
  map₂_id _ := by
    refine cell_eq ?_; intro i₀; exact tensor.map₂_id _
  map₂_comp := by
    rintro a b f g h ⟨⟨η⟩, ⟨η'⟩⟩ ⟨⟨θ⟩, ⟨θ'⟩⟩
    refine cell_eq ?_; intro i₀; let I := F i₀
    exact tensor.map₂_comp
      (f := evalPair I f) (g := evalPair I g) (h := evalPair I h)
      (I.toInterpretation.eval₂ η, I.toInterpretation.eval₂ η')
      (I.toInterpretation.eval₂ θ, I.toInterpretation.eval₂ θ')
  mapId a := Iso.symm
    (cohIso (Coherence.tensorId (G := P.toSymmetricMonoidalComputad) a.1.word a.2.word))
  mapComp f g := Iso.symm
    (cohIso (Coherence.tensorComp (G := P.toSymmetricMonoidalComputad) f.1 f.2 g.1 g.2))
  map₂_whisker_left := by
    rintro a b c f g h ⟨⟨η⟩, ⟨η'⟩⟩
    refine cell_eq ?_; intro i₀; let I := F i₀
    exact tensor.map₂_whisker_left (evalPair I f) (g := evalPair I g) (h := evalPair I h)
      (I.toInterpretation.eval₂ η, I.toInterpretation.eval₂ η')
  map₂_whisker_right := by
    rintro a b c f g ⟨⟨η⟩, ⟨η'⟩⟩ h
    refine cell_eq ?_; intro i₀; let I := F i₀
    exact tensor.map₂_whisker_right (f := evalPair I f) (g := evalPair I g)
      (I.toInterpretation.eval₂ η, I.toInterpretation.eval₂ η') (evalPair I h)
  map₂_associator f g h := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    exact tensor.map₂_associator (evalPair I f) (evalPair I g) (evalPair I h)
  map₂_left_unitor f := by
    refine cell_eq ?_; intro i₀; let I := F i₀; exact tensor.map₂_left_unitor (evalPair I f)
  map₂_right_unitor f := by
    refine cell_eq ?_; intro i₀; let I := F i₀; exact tensor.map₂_right_unitor (evalPair I f)

/-- The data of a symmetric monoidal bicategory on classes of paragraphs: juxtaposition of words
and the formal coherence cells. -/
@[reducible]
instance data : SymmetricMonoidalBicategoryData (ClassWords F) where
  unit := mk .unit
  tensor := tensorPseudofunctor
  associator a b c :=
    { hom := Sentence.assoc a.word b.word c.word
      inv := Sentence.assocInv a.word b.word c.word
      unit := cohIso (Coherence.assocUnit (G := P.toSymmetricMonoidalComputad) _ _ _)
      counit := cohIso (Coherence.assocCounit (G := P.toSymmetricMonoidalComputad) _ _ _)
      left_triangle := by
        refine Iso.ext (cell_eq ?_); intro i₀
        exact (SymmetricMonoidalBicategoryData.associator _ _ _).left_triangle_hom }
  associatorNat f g h := Iso.symm
    (cohIso (Coherence.assocNat (G := P.toSymmetricMonoidalComputad) f g h))
  leftUnitor a :=
    { hom := Sentence.leftUnitor a.word
      inv := Sentence.leftUnitorInv a.word
      unit := cohIso (Coherence.leftUnitorUnit (G := P.toSymmetricMonoidalComputad) _)
      counit := cohIso (Coherence.leftUnitorCounit (G := P.toSymmetricMonoidalComputad) _)
      left_triangle := by
        refine Iso.ext (cell_eq ?_); intro i₀
        exact (SymmetricMonoidalBicategoryData.leftUnitor _).left_triangle_hom }
  leftUnitorNat f := Iso.symm
    (cohIso (Coherence.leftUnitorNat (G := P.toSymmetricMonoidalComputad) f))
  rightUnitor a :=
    { hom := Sentence.rightUnitor a.word
      inv := Sentence.rightUnitorInv a.word
      unit := cohIso (Coherence.rightUnitorUnit (G := P.toSymmetricMonoidalComputad) _)
      counit := cohIso (Coherence.rightUnitorCounit (G := P.toSymmetricMonoidalComputad) _)
      left_triangle := by
        refine Iso.ext (cell_eq ?_); intro i₀
        exact (SymmetricMonoidalBicategoryData.rightUnitor _).left_triangle_hom }
  rightUnitorNat f := Iso.symm
    (cohIso (Coherence.rightUnitorNat (G := P.toSymmetricMonoidalComputad) f))
  braiding a b := Sentence.braiding a.word b.word
  braidingNat f g := Iso.symm
    (cohIso (Coherence.braidingNat (G := P.toSymmetricMonoidalComputad) f g))
  pentagonator a b c d := cohIso
    (Coherence.pentagonator (G := P.toSymmetricMonoidalComputad) a.word b.word c.word d.word)
  middleUnit a b := cohIso (Coherence.middleUnit (G := P.toSymmetricMonoidalComputad) a.word b.word)
  leftUnit a b := cohIso (Coherence.leftUnit (G := P.toSymmetricMonoidalComputad) a.word b.word)
  rightUnit a b := cohIso (Coherence.rightUnit (G := P.toSymmetricMonoidalComputad) a.word b.word)
  hexagonatorForward a b c := cohIso
    (Coherence.hexagonatorForward (G := P.toSymmetricMonoidalComputad) a.word b.word c.word)
  hexagonatorReverse a b c := cohIso
    (Coherence.hexagonatorReverse (G := P.toSymmetricMonoidalComputad) a.word b.word c.word)
  syllepsis a b := cohIso (Coherence.syllepsis (G := P.toSymmetricMonoidalComputad) a.word b.word)

set_option maxHeartbeats 2000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM1. -/
theorem classSM1 (a b c d e : ClassWords F) : SM1 a b c d e := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm1
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word) ((F i₀).evalObj d.word) ((F i₀).evalObj e.word)

set_option maxHeartbeats 1000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM2i. -/
theorem classSM2i (a c d : ClassWords F) : SM2i a c d := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm2i
    ((F i₀).evalObj a.word) ((F i₀).evalObj c.word) ((F i₀).evalObj d.word)

set_option maxHeartbeats 1000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM2ii. -/
theorem classSM2ii (a b d : ClassWords F) : SM2ii a b d := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm2ii
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj d.word)

set_option maxHeartbeats 3000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM3i. -/
theorem classSM3i (a b c d : ClassWords F) : SM3i a b c d := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm3i
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word) ((F i₀).evalObj d.word)

set_option maxHeartbeats 4000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM3ii. -/
theorem classSM3ii (a b c d : ClassWords F) : SM3ii a b c d := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm3ii
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word) ((F i₀).evalObj d.word)

set_option maxHeartbeats 10000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM4. -/
theorem classSM4 (a b c d : ClassWords F) : SM4 a b c d := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm4
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word) ((F i₀).evalObj d.word)

set_option maxHeartbeats 1000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM5. -/
theorem classSM5 (a b c : ClassWords F) : SM5 a b c := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm5
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word)

set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM7. -/
theorem classSM7 (a b : ClassWords F) : SM7 a b := by
  refine cell_eq (fun i₀ ↦ ?_)
  apply SymmetricMonoidalBicategory.sm7
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word)

set_option maxHeartbeats 1000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM6i. -/
theorem classSM6i (a b c : ClassWords F) : SM6i a b c := by
  refine Iso.ext (cell_eq (fun i₀ ↦ ?_))
  apply congrArg Iso.hom (SymmetricMonoidalBicategory.sm6i
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word))

set_option maxHeartbeats 1000000 in
-- Unfolding the value of a long pasting needs more than the default.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The bicategory of classes satisfies the equation SM6ii. -/
theorem classSM6ii (a b c : ClassWords F) : SM6ii a b c := by
  refine Iso.ext (cell_eq (fun i₀ ↦ ?_))
  apply congrArg Iso.hom (SymmetricMonoidalBicategory.sm6ii
    ((F i₀).evalObj a.word) ((F i₀).evalObj b.word) ((F i₀).evalObj c.word))

set_option maxHeartbeats 2000000 in
-- Each field unfolds the value of a pasting.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The associator, unitors and braiding of the bicategory of classes are transformations. -/
theorem isTransformation : IsTransformation (ClassWords F) where
  associatorNat_natural := by
    rintro a a' b b' c c' f f₁ g g₁ h h₁ ⟨η⟩ ⟨θ⟩ ⟨ζ⟩; refine cell_eq ?_; intro i₀
    have hF := SymmetricMonoidalBicategory.isTransformation (B := C i₀)
    apply hF.associatorNat_natural _ _ _
  associatorNat_id a b c := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).associatorNat_id _ _ _)
  associatorNat_comp f f' g g' h h' := by
    refine Iso.ext (cell_eq ?_); intro i₀
    have hF := SymmetricMonoidalBicategory.isTransformation (B := C i₀)
    apply congrArg Iso.hom
      (hF.associatorNat_comp _ _ _ _ _ _)
  leftUnitorNat_natural := by
    rintro a a' f f₁ ⟨η⟩; refine cell_eq ?_; intro i₀
    apply (SymmetricMonoidalBicategory.isTransformation (B := C i₀)).leftUnitorNat_natural _
  leftUnitorNat_id a := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).leftUnitorNat_id _)
  leftUnitorNat_comp f f' := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).leftUnitorNat_comp _ _)
  rightUnitorNat_natural := by
    rintro a a' f f₁ ⟨η⟩; refine cell_eq ?_; intro i₀
    have hF := SymmetricMonoidalBicategory.isTransformation (B := C i₀)
    apply hF.rightUnitorNat_natural _
  rightUnitorNat_id a := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).rightUnitorNat_id _)
  rightUnitorNat_comp f f' := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).rightUnitorNat_comp _ _)
  braidingNat_natural := by
    rintro a a' b b' f f₁ g g₁ ⟨η⟩ ⟨θ⟩; refine cell_eq ?_; intro i₀
    apply (SymmetricMonoidalBicategory.isTransformation (B := C i₀)).braidingNat_natural _ _
  braidingNat_id a b := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).braidingNat_id _ _)
  braidingNat_comp f f' g g' := by
    refine Iso.ext (cell_eq ?_); intro i₀
    apply congrArg Iso.hom
      ((SymmetricMonoidalBicategory.isTransformation (B := C i₀)).braidingNat_comp _ _ _ _)

set_option maxHeartbeats 2000000 in
-- Each field unfolds the value of a pasting.
set_option backward.isDefEq.lazyWhnfCore false in
set_option smartUnfolding false in
open SymmetricMonoidalBicategoryData in
/-- The coherence families of the bicategory of classes are modifications. -/
theorem isModification : IsModification (ClassWords F) where
  pentagonator_natural f g h k := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    apply (SymmetricMonoidalBicategory.isModification (B := C i₀)).pentagonator_natural
      (I.evalHom f) (I.evalHom g) (I.evalHom h) (I.evalHom k)
  middleUnit_natural f g := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    apply (SymmetricMonoidalBicategory.isModification (B := C i₀)).middleUnit_natural
      (I.evalHom f) (I.evalHom g)
  leftUnit_natural f g := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    apply (SymmetricMonoidalBicategory.isModification (B := C i₀)).leftUnit_natural
      (I.evalHom f) (I.evalHom g)
  rightUnit_natural f g := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    apply (SymmetricMonoidalBicategory.isModification (B := C i₀)).rightUnit_natural
      (I.evalHom f) (I.evalHom g)
  hexagonatorForward_natural f g h := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    have hF := SymmetricMonoidalBicategory.isModification (B := C i₀)
    apply hF.hexagonatorForward_natural
      (I.evalHom f) (I.evalHom g) (I.evalHom h)
  hexagonatorReverse_natural f g h := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    have hF := SymmetricMonoidalBicategory.isModification (B := C i₀)
    apply hF.hexagonatorReverse_natural
      (I.evalHom f) (I.evalHom g) (I.evalHom h)
  syllepsis_natural f g := by
    refine cell_eq ?_; intro i₀; let I := F i₀
    apply (SymmetricMonoidalBicategory.isModification (B := C i₀)).syllepsis_natural
      (I.evalHom f) (I.evalHom g)

/-- Classes of paragraphs form a symmetric monoidal bicategory. -/
instance symmetricMonoidalBicategory : SymmetricMonoidalBicategory (ClassWords F) where
  isTransformation := isTransformation
  isModification := isModification
  sm1 := classSM1
  sm2i := classSM2i
  sm2ii := classSM2ii
  sm3i := classSM3i
  sm3ii := classSM3ii
  sm4 := classSM4
  sm5 := classSM5
  sm6i := classSM6i
  sm6ii := classSM6ii
  sm7 := classSM7

end ClassWords

variable (P)

/-- A model of `P` in a symmetric monoidal bicategory in the universe of the generators, together
with that bicategory. -/
def SmallModel : Type (u + 1) :=
  Σ' (M : Type u) (_ : Bicategory.{u, u} M) (_ : SymmetricMonoidalBicategory M), P.Model M

variable {P}

/-- The underlying type of a small model. -/
def SmallModel.Carrier (k : P.SmallModel) : Type u := k.1

/-- A small model lies in a bicategory. -/
instance SmallModel.bicategory (k : P.SmallModel) : Bicategory.{u, u} k.Carrier := k.2.1

/-- A small model lies in a symmetric monoidal bicategory. -/
instance SmallModel.symmetricMonoidal (k : P.SmallModel) :
    SymmetricMonoidalBicategory k.Carrier :=
  k.2.2.1

/-- The model itself. -/
def SmallModel.model (k : P.SmallModel) : P.Model k.Carrier := k.2.2.2

namespace Free

/-- The bicategory presented by `P`: words, sentences and classes of paragraphs.


-/
instance bicategory : Bicategory.{u, u} (Free P) :=
  ClassWords.bicategory (F := SmallModel.model (P := P))

/-- The data of the symmetric monoidal bicategory presented by `P`: juxtaposition of words and
the formal coherence cells.

-/
@[reducible]
instance data : SymmetricMonoidalBicategoryData (Free P) :=
  ClassWords.data (F := SmallModel.model (P := P))

/-- The presentation `P` presents a symmetric monoidal bicategory: its free model.

-/
instance symmetricMonoidalBicategory : SymmetricMonoidalBicategory (Free P) :=
  ClassWords.symmetricMonoidalBicategory (F := SmallModel.model (P := P))

/-- The class of a paragraph. -/
abbrev cellMk {a b : Free P} {f g : a ⟶ b}
    (η : P.toSymmetricMonoidalComputad.Paragraph f g) : f ⟶ g :=
  ClassWords.cellMk (F := SmallModel.model (P := P)) η

/-- The class of a coherence cell, as an isomorphism. -/
abbrev cohIso {a b : Free P} {f g : a ⟶ b} (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    f ≅ g :=
  ClassWords.cohIso (F := SmallModel.model (P := P)) c

/-- Two classes are equal when their representatives agree in every model. -/
theorem cell_eq {a b : Free P} {f g : a ⟶ b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}
    (h : ∀ (M : Type u) [Bicategory.{u, u} M] [SymmetricMonoidalBicategory M] (I : P.Model M),
      I.toInterpretation.eval₂ η = I.toInterpretation.eval₂ θ) : cellMk η = cellMk θ :=
  ClassWords.cell_eq (F := SmallModel.model (P := P)) fun k ↦ h k.Carrier k.model

/-- The 1-morphism of a generator. -/
def ofHom {a b : Word P.Obj} (f : P.Hom a b) : Free.mk (P := P) a ⟶ Free.mk (P := P) b :=
  Sentence.of f

/-- The 2-morphism of a generator. -/
def ofHom₂ {a b : Free P} {f g : a ⟶ b} (η : P.Hom₂ f g) : f ⟶ g :=
  cellMk (Paragraph.of η)

/-- The generating relations hold between classes. -/
theorem cellMk_eq_of_rel {a b : Free P} {f g : a ⟶ b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g} (h : P.Rel η θ) : cellMk η = cellMk θ :=
  cell_eq fun _ _ _ I ↦ I.rel h

end Free

end SymmetricMonoidalPresentation

end Canon
