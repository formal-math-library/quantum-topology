import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SwapSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureMatched

/-!
# Braidings of words slide

The braiding of two words is read along the hexagonators and the comparisons with the unit, so
each of these cells matches the identity of paths and braidings of words slide when exchanges of
letters do.

## Main results

* `SymmetricMonoidalComputad.LayerReading.slides_braiding`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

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
  (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)

include h

/-- A cell along which the square of a sentence is carried to that of another is matched. -/
theorem isMatched_of_square_eq {R : LayerReading obj hom G layerHom} {x y : Word O}
    {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    (e : ∀ l, R.layers f l = R.layers g l)
    (he : ∀ l, R.square f l = BicatSquare.changeSides (tensorIso η (Iso.refl _)).symm
      (eqToIso (congrArg (Layers.eval obj layerHom) (e l)).symm) (R.square g l)) :
    R.IsMatched P η :=
  IsMatched.of_eqToHom h e fun l => by
    have k := (BicatSquare.isNatural_changeSides (R.square g l)
      (tensorIso η (Iso.refl _)).symm
      (eqToIso (congrArg (Layers.eval obj layerHom) (e l)).symm)).inv_cells
    rw [← he l] at k
    exact k

/-- The braiding with a product in the second place matches its splitting, for a letter or the
unit in front. -/
theorem isMatched_braidingSplitForward_letter (a : O) (b c : Word O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .braiding (.of a) (.tensor b c))
      (g := .comp (.comp (.assocInv (.of a) b c)
          (.comp (.tensor (.braiding (.of a) b) (.id c)) (.assoc b (.of a) c)))
        (.comp (.tensor (.id b) (.braiding (.of a) c)) (.assocInv b c (.of a))))
      (braidingSplitForward (obj a) (b.eval obj) (c.eval obj)) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by simp only [square]; rfl

/-- The same with the unit in front. -/
theorem isMatched_braidingSplitForward_unit (b c : Word O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .braiding .unit (.tensor b c))
      (g := .comp (.comp (.assocInv .unit b c)
          (.comp (.tensor (.braiding .unit b) (.id c)) (.assoc b .unit c)))
        (.comp (.tensor (.id b) (.braiding .unit c)) (.assocInv b c .unit)))
      (braidingSplitForward unit (b.eval obj) (c.eval obj)) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by simp only [square]; rfl

/-- The braiding with a product in the first place matches its splitting. -/
theorem isMatched_hexagonatorSplit (p q b : Word O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .braiding (.tensor p q) b)
      (g := .comp (.assoc p q b)
        (.comp (.comp (.tensor (.id p) (.braiding q b))
          (.comp (.assocInv p b q) (.tensor (.braiding p b) (.id q)))) (.assoc b p q)))
      (hexagonatorSplit (p.eval obj) (q.eval obj) (b.eval obj)) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by
    simp only [square, braidReading, PathReading.splitReverse, PathReading.ofIso, PathReading.comp,
      PathReading.tensor, PathReading.id, PathReading.assoc, PathReading.assocInv]
    rfl

/-- The braiding of the unit with itself matches the inverse unitors. -/
theorem isMatched_braidingUnitSplit_unit :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P (f := .braiding .unit .unit)
      (g := .comp (.rightUnitorInv .unit) (.leftUnitorInv .unit))
      (braidingUnitSplit unit) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by simp only [square]; rfl

/-- The braiding of a letter with the unit matches the inverse unitors. -/
theorem isMatched_braidingUnitSplit_letter (a : O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .braiding (.of a) .unit)
      (g := .comp (.rightUnitorInv (.of a)) (.leftUnitorInv (.of a)))
      (braidingUnitSplit (obj a)) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by simp only [square]; rfl

/-- The braiding of the unit with a letter matches the unitors. -/
theorem isMatched_unitBraidingSplit (x : O) :
    (LayerReading.ofGenerators (obj := obj) gen genSquare).IsMatched P
      (f := .braiding .unit (.of x))
      (g := .comp (.leftUnitor (.of x)) (.rightUnitor (.of x)))
      (unitBraidingSplit (obj x)) :=
  isMatched_of_square_eq h (fun _ => rfl) fun l => by simp only [square]; rfl

/-- Braidings of words slide in a congruence containing the slide moves. -/
theorem slides_braiding
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer G L L'),
      P ((Move.slide x y f).eval obj layerHom)) :
    ∀ a b : Word O, (LayerReading.ofGenerators (obj := obj) gen genSquare).Slides P (.braiding a b)
  | .unit, .unit => Slides.of_isMatched h ((isMatched_braidingUnitSplit_unit h).symm h)
      (Slides.comp h (slides_rightUnitorInv h _) (slides_leftUnitorInv h _))
  | .unit, .of x => Slides.of_isMatched h ((isMatched_unitBraidingSplit h x).symm h)
      (Slides.comp h (slides_leftUnitor h _) (slides_rightUnitor h _))
  | .unit, .tensor b c => Slides.of_isMatched h ((isMatched_braidingSplitForward_unit h b c).symm h)
      (Slides.comp h (Slides.comp h (slides_assocInv h _ _ _)
          (Slides.comp h (Slides.tensor h (slides_braiding hslide .unit b) (slides_id h c))
            (slides_assoc h _ _ _)))
        (Slides.comp h (Slides.tensor h (slides_id h b) (slides_braiding hslide .unit c))
          (slides_assocInv h _ _ _)))
  | .of a, .unit => Slides.of_isMatched h ((isMatched_braidingUnitSplit_letter h a).symm h)
      (Slides.comp h (slides_rightUnitorInv h _) (slides_leftUnitorInv h _))
  | .of a, .of x => fun q => PathReading.mem_exchange_swap h a x (hslide a x) q
  | .of a, .tensor b c =>
      Slides.of_isMatched h ((isMatched_braidingSplitForward_letter h a b c).symm h)
      (Slides.comp h (Slides.comp h (slides_assocInv h _ _ _)
          (Slides.comp h (Slides.tensor h (slides_braiding hslide (.of a) b) (slides_id h c))
            (slides_assoc h _ _ _)))
        (Slides.comp h (Slides.tensor h (slides_id h b) (slides_braiding hslide (.of a) c))
          (slides_assocInv h _ _ _)))
  | .tensor p q, b => Slides.of_isMatched h ((isMatched_hexagonatorSplit h p q b).symm h)
      (Slides.comp h (slides_assoc h _ _ _)
        (Slides.comp h
          (Slides.comp h (Slides.tensor h (slides_id h p) (slides_braiding hslide q b))
            (Slides.comp h (slides_assocInv h _ _ _)
              (Slides.tensor h (slides_braiding hslide p b) (slides_id h q))))
          (slides_assoc h _ _ _)))

end Canon.SymmetricMonoidalComputad.LayerReading
