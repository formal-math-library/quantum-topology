/-
The values of sentences at an object, transported to a model in linear categories.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.PointCorrection
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SentenceTransport
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# Transported values at an object

A comparison of a homomorphism `Z` on a model with a model in linear categories identifies, at
every object `g` of the category that `Z` gives to a word, the value at `g` of the image of a
sentence with the value of the sentence at the transported `g`.  Paragraphs and composition of
sentences are kept.

## Main definitions

* `ShortProofs.TuraevViroExtended.SentenceTransport.functorAt`, `pointIso`: the equivalence as a
  linear functor and the identification.

## Main results

* `SentenceTransport.map_pointCell`: paragraphs act as in the model.
* `SentenceTransport.pointIso_comp`: the identification at a composite of sentences.
-/

universe w₁ v₁ u₁ w v u u'

open CategoryTheory Bicategory BordismPresentation CategoryTheory.FinSemisimpleLinCat

noncomputable section

namespace ShortProofs.TuraevViroExtended.SentenceTransport

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : SymmetricMonoidalPresentation.{u'}}
  {φ₀ : P.Model B} {φ : P.Model V.toSymMonBicat} (T : SentenceTransport Z φ₀ φ)
  {a b d : FreeMonoidalCategory P.gen₀}

/-- The category of a word in the model. -/
abbrev modelWord (φ : P.Model V.toSymMonBicat) (a : FreeMonoidalCategory P.gen₀) :
    FinSemisimpleLinCat.{w, v, u} k :=
  φ.word a

/-- The value of a sentence in the model, as a linear functor. -/
abbrev modelSentence (φ : P.Model V.toSymMonBicat) (f : BinarySentence P.gen₁ a b) :
    modelWord φ a ⟶ modelWord φ b :=
  φ.sentence f

/-- The equivalence at a word, as a linear functor. -/
abbrev functorAt (a : FreeMonoidalCategory P.gen₀) :
    V.imageObj Z (φ₀.word a) ⟶ modelWord φ a :=
  T.app a

/-- The component of the value of a paragraph in the model. -/
abbrev modelCell {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) (x : modelWord φ a) :
    (modelSentence φ f).functor.obj x ⟶ (modelSentence φ g).functor.obj x :=
  let t : modelSentence φ f ⟶ modelSentence φ g := φ.paragraph p
  NatTrans.app t x

variable (g : V.imageObj Z (φ₀.word a))

/-- The value at `g` of the image of a sentence is that of the sentence at the transported `g`. -/
def pointIso (f : BinarySentence P.gen₁ a b) :
    (T.functorAt b).functor.obj (pointObject Z g (φ₀.sentence f)) ≅
      (modelSentence φ f).functor.obj ((T.functorAt a).functor.obj g) :=
  appIso (C := V.imageObj Z (φ₀.word a)) (D := modelWord φ b) (T.nat f) g

/-- Paragraphs act as in the model. -/
theorem map_pointCell {f f' : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f f') :
    (T.functorAt b).functor.map (pointCell Z g (φ₀.paragraph p)) ≫ (T.pointIso g f').hom =
      (T.pointIso g f).hom ≫ modelCell p ((T.functorAt a).functor.obj g) :=
  congrArg (fun t : imageMap Z (φ₀.sentence f) ≫ T.functorAt b ⟶
    T.functorAt a ≫ modelSentence φ f' => NatTrans.app t g) (T.nat_paragraph p)

/-- The identification at a composite of sentences. -/
theorem pointIso_comp (f : BinarySentence P.gen₁ a b) (h : BinarySentence P.gen₁ b d) :
    (T.pointIso g (h.comp f)).hom =
      (T.functorAt d).functor.map (pointComp Z g (φ₀.sentence f) (φ₀.sentence h)).hom ≫
        (T.pointIso (pointObject Z g (φ₀.sentence f)) h).hom ≫
          (modelSentence φ h).functor.map (T.pointIso g f).hom := by
  refine (congrArg (fun t : imageMap Z (φ₀.sentence (h.comp f)) ≫ T.functorAt d ⟶
    T.functorAt a ≫ modelSentence φ (h.comp f) => NatTrans.app t g) (T.nat_comp f h)).trans ?_
  change (T.functorAt d).functor.map (pointComp Z g (φ₀.sentence f) (φ₀.sentence h)).hom ≫ 𝟙 _ ≫
    (T.pointIso (pointObject Z g (φ₀.sentence f)) h).hom ≫ 𝟙 _ ≫
      (modelSentence φ h).functor.map (T.pointIso g f).hom ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

end ShortProofs.TuraevViroExtended.SentenceTransport
