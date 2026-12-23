import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Naturality
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.BraidSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Paragraphs

/-!
# The cells of the braidings are matched

For a reading given on generators, the braidings slide when exchanges of letters do, and all
their cells are matched once the syllepsis is and the squares of the braiding are at a braiding
of two letters and at each generator, with a letter as the other factor. So every paragraph has
a matched value when the generating 2-morphisms have.

## Main results

* `isSlidingReading_ofGenerators`, `matchesBraidings_ofGenerators`.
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

/-- Every sentence slides when the exchanges of letters and the generators do. -/
theorem isSlidingReading_ofGenerators (h : IsLayerCongruence (obj := I.obj) (hom := layerHom) P)
    (hslide : ∀ (x y : Q.Obj) {L L' : List Q.Obj} (f : Layer G L L'),
      P ((Move.slide x y f).eval I.obj layerHom))
    (hH : ∀ {a b : Word Q.Obj} (f : Q.Hom a b),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).Slides P (.of f)) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P :=
  ⟨h, slides_sentence h hH (slides_braiding h hslide)⟩

variable [hR : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P]

omit hR in
/-- The value of a matched class is matched. -/
theorem IsMatchedClass.isMatched {R : LayerReading I.obj I.hom G layerHom} {a b : ModelWords I}
    {f g : a ⟶ b} {η : f ⟶ g} (hη : R.IsMatchedClass P η) {θ : I.evalHom f ≅ I.evalHom g}
    (e : θ.hom = ModelWords.value η) : R.IsMatched P (f := f) (g := g) θ := by
  obtain ⟨i, hi, ei⟩ := hη.exists_iso
  rwa [show θ = i from Iso.ext (e.trans ei.symm)]

variable [hσ : ∀ a b : ModelWords I,
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P (syllepsis a b).hom]

include hR hσ

/-- The cells of the braidings of words are matched. -/
theorem matchesBraidings_ofGenerators
    (hgen : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (z : Q.Obj),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (braidingNat (Sentence.of h : (ClassWords.mk a : ModelWords I) ⟶ ClassWords.mk b)
          (𝟙 (ClassWords.mk (.of z) : ModelWords I))).hom)
    (h₃ : ∀ x y z : Q.Obj, (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 (ClassWords.mk (.of x) : ModelWords I))
        (braiding (ClassWords.mk (.of y) : ModelWords I)
          (ClassWords.mk (.of z) : ModelWords I))).hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).MatchesBraidings P where
  braidingNat {a a' b b'} f g :=
    (isMatchedClass_braidingNat (gen := gen) (genSquare := genSquare) (P := P) hgen h₃
      (f : (ClassWords.mk a : ModelWords I) ⟶ ClassWords.mk a')
      (g : (ClassWords.mk b : ModelWords I) ⟶ ClassWords.mk b')).isMatched rfl
  hexagonatorForward a b c :=
    (isMatchedClass_hexagonatorForward (gen := gen) (genSquare := genSquare) (P := P)
      (ClassWords.mk a : ModelWords I) (ClassWords.mk b) (ClassWords.mk c)).isMatched rfl
  hexagonatorReverse a b c :=
    (isMatchedClass_hexagonatorReverse (gen := gen) (genSquare := genSquare) (P := P)
      (ClassWords.mk a : ModelWords I) (ClassWords.mk b) (ClassWords.mk c)).isMatched rfl
  syllepsis a b :=
    (hσ (ClassWords.mk a : ModelWords I) (ClassWords.mk b)).isMatched rfl

end Canon.SymmetricMonoidalComputad.LayerReading
