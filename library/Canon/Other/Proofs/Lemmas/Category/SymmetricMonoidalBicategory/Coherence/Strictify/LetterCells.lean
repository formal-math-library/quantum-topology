import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.BraidMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.MatchesBraidings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Syllepsis
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.ExchangeCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MatchedClasses
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Paragraphs

/-!
# Structural 2-cells between words of letters are unique

The presentation with given letters as objects and nothing else has a model for every assignment
of objects to the letters. Its paragraphs are read as cells of paths of exchanges, which come from
moves of words, so two parallel classes of them are equal.
An equation between structural 2-cells at objects of a symmetric monoidal bicategory is the value
of one between such classes.

## Main definitions

* `SymmetricMonoidalComputad.letters`, `letterModel`, `LetterWords`.

## Main results

* `LetterWords.hom₂_eq`: parallel 2-cells of `LetterWords` are equal.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation

universe w v u t

/-- The presentation with the letters as objects and no further generators. -/
@[reducible]
def letters (O : Type t) : SymmetricMonoidalPresentation.{t} where
  Obj := O
  Hom _ _ := PEmpty.{t + 1}
  Hom₂ _ _ := PEmpty.{t + 1}
  Rel _ _ := False

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {O : Type t}
  (obj : O → M)

/-- The model of the letters at given objects. -/
@[reducible]
def letterModel : (letters O).Model M where
  obj := obj
  hom h := nomatch h
  hom₂ h := nomatch h
  rel h := h.elim

/-- Words of letters with classes of structural 2-cells at given objects. -/
abbrev LetterWords : Type t := ModelWords (letterModel obj)

/-- The reading of sentences of letters by paths of exchanges. -/
abbrev letterReading :
    LayerReading obj (letterModel obj).hom (NoGenerators.{t, t} O) (fun h => nomatch h) :=
  LayerReading.ofGenerators (fun h => nomatch h) (fun h => nomatch h)

/-- The reading of letters is a sliding reading in the cells of moves. -/
theorem isSlidingReading_letterReading : LayerReading.IsSlidingReading (I := letterModel obj)
    (letterReading obj) (fun m => IsExchangeCell m) :=
  LayerReading.isSlidingReading_ofGenerators (isLayerCongruence_isExchangeCell obj _)
    (fun x y _ _ f => isExchangeCell_move (.slide x y f)) fun h => nomatch h

/-- The cells of braidings of letters are matched in the cells of moves. -/
theorem matchesBraidings_letterReading :
    (letterReading obj).MatchesBraidings (fun m => IsExchangeCell m) :=
  LayerReading.matchesBraidings_ofGenerators (I := letterModel obj)
    (hR := isSlidingReading_letterReading obj)
    (hσ := LayerReading.isMatchedClass_syllepsis (hR := isSlidingReading_letterReading obj)
      fun x y l => isExchangeCell_move (.involution x y l))
    (fun h => nomatch h) fun x y z =>
      ⟨⟨_, LayerReading.isMatched_braidingNat_braiding_letters
        (isLayerCongruence_isExchangeCell obj _)
        (fun x y z l => isExchangeCell_move (.braid x y z l)) x y z, rfl⟩⟩

variable {obj}

/-- Parallel 2-cells between words of letters are equal. -/
theorem LetterWords.hom₂_eq {x y : LetterWords obj} {f g : x ⟶ y}
    (η θ : f ⟶ g) : η = θ := by
  induction η using Quotient.inductionOn with
  | h p =>
  induction θ using Quotient.inductionOn with
  | h q =>
  refine ClassWords.cell_eq fun _ => ?_
  have hp := fun π => LayerReading.exists_isMatched_eval₂ (I := (letterModel obj).toInterpretation)
    (isLayerCongruence_isExchangeCell obj _)
    (fun f => (isSlidingReading_letterReading obj).slides f)
    (matchesBraidings_letterReading obj)
    (fun h => nomatch h) (f := f) (g := g) π
  obtain ⟨i, hi, mi⟩ := hp p
  obtain ⟨j, hj, mj⟩ := hp q
  obtain ⟨m, hm, hmm⟩ := mi []
  obtain ⟨n, hn, hnn⟩ := mj []
  rw [← hi, ← hj]
  exact LayerReading.Matches.cell_eq hmm (hm.eq hn ▸ hnn)

end Canon.SymmetricMonoidalComputad
