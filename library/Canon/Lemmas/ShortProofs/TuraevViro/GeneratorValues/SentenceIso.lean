/-
The values of paragraphs are natural in the values of the generating 1-morphisms.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.IdInverse

/-!
# Changing the values of the generating 1-morphisms

Let `m` and `m'` be two values of the generating 1-morphisms of a symmetric monoidal computad in
a symmetric monoidal bicategory, and let `c` compare them generator by generator by invertible
2-cells.  The comparison extends along composition and tensor product to all sentences, and this
extension commutes with the values of all paragraphs as soon as it commutes with the values of
the generating 2-morphisms.

## Main definitions

* `ShortProofs.TuraevViroExtended.sentenceIso`: the extension to sentences.

## Main results

* `ShortProofs.TuraevViroExtended.evalSymbol₂_comp_sentenceIso`: it commutes with the values of
  the structure symbols.
* `ShortProofs.TuraevViroExtended.evalParagraph_comp_sentenceIso`: it commutes with the values of
  paragraphs.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m m' : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  (c : ∀ {a b : FreeMonoidalCategory G₀} (x : G₁ a b), m x ≅ m' x)

/-- The invertible 2-cell between two values of a sentence which a comparison of the values of
the generators gives: the comparison at a generator, the identity at a structure symbol, and
composition and tensor product otherwise. -/
def sentenceIso : {a b : FreeMonoidalCategory G₀} → (f : BinarySentence G₁ a b) →
    (N.evalSentence o m f ≅ N.evalSentence o m' f)
  | _, _, .word (.gen x) => c x
  | _, _, .word (.sym _) => Iso.refl _
  | _, _, .word (.symInv _) => Iso.refl _
  | _, _, .comp f g => whiskerRightIso (sentenceIso g) _ ≪≫ whiskerLeftIso _ (sentenceIso f)
  | _, _, .tensor f g => N.monoidal.tensorHomIso (sentenceIso f) (sentenceIso g)

/-- The comparison of sentences commutes with the values of the structure symbols. -/
theorem evalSymbol₂_comp_sentenceIso {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    (N.evalSymbol₂ o m x).hom ≫ (sentenceIso c g).hom =
      (sentenceIso c f).hom ≫ (N.evalSymbol₂ o m' x).hom := by
  cases x with
  | id f => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | assocComp f f' f'' => exact associator_inv_square _ _ _
  | rightUnitComp f => exact leftUnitor_square _
  | leftUnitComp f => exact rightUnitor_square _
  | unit x => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | counit x => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | tensorator f g f' g' => exact tensorator_naturality N.monoidal.tensor _ _ _ _
  | tensorUnit a a' => exact square_of_eq_id _ rfl (tensorMap₂_eq_id _ rfl rfl)
  | assocNat f g h =>
    exact natSquare_inv _ _ _ _ (N.monoidal.associator.hom.naturality_naturality
      (show ((N.evalSentence o m f ×ₘ N.evalSentence o m g) ×ₘ N.evalSentence o m h) ⟶
          ((N.evalSentence o m' f ×ₘ N.evalSentence o m' g) ×ₘ N.evalSentence o m' h) from
        ((sentenceIso c f).hom ×ₘ (sentenceIso c g).hom) ×ₘ (sentenceIso c h).hom))
  | leftUnitNat f =>
    exact natSquare_inv _ _ _ _
      (N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (sentenceIso c f).hom)
  | rightUnitNat f =>
    exact natSquare_inv _ _ _ _
      (N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality (sentenceIso c f).hom)
  | braidNat f g =>
    exact natSquare_inv _ _ _ _ (N.symmetric.braiding.hom.naturality_naturality
      (show (N.evalSentence o m f ×ₘ N.evalSentence o m g) ⟶
          (N.evalSentence o m' f ×ₘ N.evalSentence o m' g) from
        (sentenceIso c f).hom ×ₘ (sentenceIso c g).hom))
  | pentagonator a b c d =>
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
      (whisker_eq_id rfl rfl)
  | middleUnitor a b =>
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl))) rfl
  | leftUnitor₂ a b =>
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | rightUnitor₂ a b =>
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | hexR a b c =>
    exact square_of_eq_id _ (whisker_eq_id rfl (whisker_eq_id rfl rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
  | hexS a b c =>
    exact square_of_eq_id _ (whisker_eq_id rfl (whisker_eq_id rfl rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
  | syllepsis a b => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  {t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m' f ⟶ N.evalSentence o m' g)}
  (h : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    t e ≫ (sentenceIso c g).hom = (sentenceIso c f).hom ≫ t' e)

include h

set_option linter.unusedSectionVars false in
mutual

/-- A comparison of the values of the generating 1-morphisms which commutes with the values of
the generating 2-morphisms commutes with the values of all paragraphs. -/
theorem evalParagraph_comp_sentenceIso : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    N.evalParagraph o m t p ≫ (sentenceIso c g).hom =
      (sentenceIso c f).hom ≫ N.evalParagraph o m' t' p
  | _, _, _, _, .single x => evalAtom_comp_sentenceIso x
  | _, _, _, _, .cons x p => by
    simp only [SymMonBicat.evalParagraphOf, Category.assoc, evalAtom_comp_sentenceIso x]
    rw [← Category.assoc, evalParagraph_comp_sentenceIso p, Category.assoc]

/-- The same for a paragraph that is not a concatenation. -/
theorem evalAtom_comp_sentenceIso : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t x ≫ (sentenceIso c g).hom =
      (sentenceIso c f).hom ≫ N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m' t' x
  | _, _, _, _, .word (.gen e) => h e
  | _, _, _, _, .word (.sym x) => evalSymbol₂_comp_sentenceIso c x
  | _, _, _, _, .word (.symInv x) => by
    simp only [SymMonBicat.evalAtomOf]
    rw [Iso.inv_comp_eq, ← Category.assoc, evalSymbol₂_comp_sentenceIso]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (N.evalSymbol₂ o m' x).hom_inv_id).trans (Category.comp_id _))).symm
  | _, _, _, _, .hcomp p p' =>
    hcomp_square (evalParagraph_comp_sentenceIso p) (evalParagraph_comp_sentenceIso p')
  | _, _, _, _, .tensor p p' =>
    tensorMap₂_square N.monoidal.tensor (evalParagraph_comp_sentenceIso p)
      (evalParagraph_comp_sentenceIso p')

end

end ShortProofs.TuraevViroExtended
