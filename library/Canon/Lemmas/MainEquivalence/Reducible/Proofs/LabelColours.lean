import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelFactors
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels

/-!
# The colours of words of labels

A monoidal functor from the opposite of the labels to sheaves on `B`, such as the sheaves of the
dual representations, takes a word with `n` moving labels to a product of values at `n + 1` points.
Maps of words `a ⟶ b` give maps from the values of `b` to those of `a`, over a surjection from the
labels of `b` to those of `a`.  At the points of the spread prestack of `B` these values are the
colour of the word.

## Main definitions

* `MainEquivalence.LabelWord.Hom.labels`: the labels of a map of words.
* `MainEquivalence.LabelWord.valuesAt`: the values of a word, with the maps
  `MainEquivalence.LabelWord.Hom.mapValues` and `MainEquivalence.LabelWord.Hom.pullValues`.
* `MainEquivalence.LabelWord.colour`: the colour of a word, with the maps
  `MainEquivalence.LabelWord.Hom.colourMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.MainEquivalence

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- The labels of a word.  The labels of a module go to the label `0`. -/
abbrev labelSet (a : LabelWord x 𝒱) (s : ℕ) : NewLabels.{u + 1} s :=
  ⟨a.length, fun _ => 0⟩

/-- **The labels of a map of words.** -/
def Hom.labels (s : ℕ) {a b : LabelWord x 𝒱} (i : a.Hom b) : b.labelSet s ⟶ a.labelSet s :=
  ⟨i.labelMap, i.surjective_labelMap, fun _ => rfl⟩

variable {Y Y' B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B)

/-- **The values of a word**: the product of the values of its labels at given points. -/
abbrev valuesAt (a : LabelWord x 𝒱) (v : Fin (a.length + 1) → (Y ⟶ B)) : sheafColours Y :=
  productOfValues (v 0) (fun j => v j.succ) (V.obj (op a.labels.1)) fun j =>
    V.obj (op (a.labels.2 j))

/-- **The colour of a word.** -/
abbrev colour (a : LabelWord x 𝒱) : sheafColours (spreadPrestack X B (Labels.{u} a.length)) :=
  a.valuesAt V fun j => entryValue X B ⟨j⟩

variable (B) in
/-- The map of the spread prestacks along the labels of a map of words. -/
abbrev Hom.spread {a b : LabelWord x 𝒱} (i : a.Hom b) :
    spreadPrestack X B (Labels.{u} a.length) ⟶ spreadPrestack X B (Labels.{u} b.length) :=
  spreadDiagonal X B fun j => ⟨i.labelMap j.down⟩

theorem Hom.spread_entryValue {a b : LabelWord x 𝒱} (i : a.Hom b) (j : Fin (b.length + 1)) :
    i.spread B ≫ entryValue X B (⟨j⟩ : Labels.{u} b.length) =
      entryValue X B (⟨i.labelMap j⟩ : Labels.{u} a.length) :=
  spreadDiagonal_entryValue X B _ _

variable {V} [V.Monoidal]

/-- **Maps of words give maps of their values.** -/
def Hom.mapValues {a b : LabelWord x 𝒱} (i : a.Hom b) (v : Fin (a.length + 1) → (Y ⟶ B)) :
    b.valuesAt V (fun j => v (i.labelMap j)) ⟶ a.valuesAt V v :=
  i.mapFactors fun j => V ⋙ colourPullback (v j)

/-- Maps of words give maps of their values over a map of prestacks. -/
def Hom.pullValues {g : Y ⟶ Y'} {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (b.length + 1) → (Y' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v (i.labelMap j)) :
    (colourPullback g).obj (b.valuesAt V v') ⟶ a.valuesAt V v :=
  inv (pullProduct (h 0) (fun j => h j.succ) _ _) ≫ i.mapValues v

/-- **Maps of words give maps of their colours.** -/
def Hom.colourMap {a b : LabelWord x 𝒱} (i : a.Hom b) :
    (colourPullback (i.spread B)).obj (b.colour V) ⟶ a.colour V :=
  i.pullValues i.spread_entryValue

end MainEquivalence.LabelWord

end
