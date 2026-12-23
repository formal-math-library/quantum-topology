import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.BraidSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MatchedClasses

/-!
# The hexagonators of the defining splittings

The squares of braidings of composite words are carried from those of composites of smaller
braidings along the hexagonators. Cancelling the structure cells from those splittings, the
hexagonator `S` is matched at all words, and `R` when the first word is a letter or the unit.

## Main results

* `isMatchedClass_hexagonatorReverse`.
* `isMatchedClass_hexagonatorForward_of_split`, `isMatchedClass_hexagonatorForward_unit`.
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

include hR

/-- The hexagonator `S` is matched. -/
instance isMatchedClass_hexagonatorReverse (a b c : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorReverse a b c).hom := by
  have h₀ : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorSplit a b c).hom :=
    ⟨⟨_, isMatched_hexagonatorSplit hR.congruence a.word b.word c.word, rfl⟩⟩
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom] at h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associator a b c) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  exact IsMatchedClass.of_whiskerRight (hasMatchedInverse_associator c a b) h₀

/-- The hexagonator `R` is matched when the splitting of the braiding with the product is. -/
theorem isMatchedClass_hexagonatorForward_of_split (a b c : ModelWords I)
    (h₀ : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingSplitForward a b c).hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward a b c).hom := by
  simp only [braidingSplitForward, hexagonExchange, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight] at h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_left (by infer_instance) h₀
  replace h₀ := IsMatchedClass.of_comp_right (by infer_instance) h₀
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a b c)
    (IsMatchedClass.of_whiskerRight (hasMatchedInverse_associatorInv b c a) h₀)

/-- The hexagonator `R` is matched when the first word is a letter. -/
theorem isMatchedClass_hexagonatorForward_letter (x : Q.Obj) (b c : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward (ClassWords.mk (.of x) : ModelWords I) b c).hom :=
  isMatchedClass_hexagonatorForward_of_split _ b c
    ⟨⟨_, isMatched_braidingSplitForward_letter hR.congruence x b.word c.word, rfl⟩⟩

/-- The hexagonator `R` is matched when the first word is the unit. -/
theorem isMatchedClass_hexagonatorForward_unit (b c : ModelWords I) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward (unit : ModelWords I) b c).hom :=
  isMatchedClass_hexagonatorForward_of_split _ b c
    ⟨⟨_, isMatched_braidingSplitForward_unit hR.congruence b.word c.word, rfl⟩⟩

end Canon.SymmetricMonoidalComputad.LayerReading
