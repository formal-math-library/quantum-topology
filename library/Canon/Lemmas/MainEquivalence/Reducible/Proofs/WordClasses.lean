import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ColourPowers

/-!
# Classes of the colours of words

The colour of a word of labels is a tensor product of sheaves.  So its class is a product.

## Main definitions and results

* `SatakeTheory.MainEquivalence.wordLabel`: the labels of a word.
* `SatakeTheory.MainEquivalence.toSkeleton_wordColour`: the class of the colour of a word.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor _root_.MainEquivalence Opposite DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {x : Prestack.point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱]

/-- The labels of a word. -/
def wordLabel (a : LabelWord x 𝒱) (j : Labels.{u} a.length) : 𝒱 :=
  Fin.cons (α := fun _ => 𝒱) a.labels.1 a.labels.2 j.down

/-- **The class of the colour of a word** is the product of those of its labels. -/
theorem toSkeleton_wordColour (V : 𝒱ᵒᵖ ⥤ sheafColours BG) (a : LabelWord x 𝒱) :
    toSkeleton (a.colour V) = ∏ j : Labels.{u} a.length,
      pullbackClass (entryValue X BG j) (toSkeleton (V.obj (op (wordLabel a j)))) := by
  refine (Skeleton.toSkeleton_tensorObj _ _).trans (Eq.trans ?_ (Equiv.prod_comp Equiv.ulift.symm
    fun j : Labels.{u} a.length =>
      pullbackClass (entryValue X BG j) (toSkeleton (V.obj (op (wordLabel a j))))))
  rw [toSkeleton_tensorTuple, Fin.prod_univ_succ]
  have h₀ := Tori.toSkeleton_colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} a.length))
    (V.obj (op a.labels.1))
  have h₁ (j : Fin a.length) := Tori.toSkeleton_colourPullback
    (entryValue X BG (⟨j.succ⟩ : Labels.{u} a.length)) (V.obj (op (a.labels.2 j)))
  exact congrArg₂ (· * ·) h₀ (Finset.prod_congr rfl fun j _ => h₁ j)

end SatakeTheory.MainEquivalence

end
