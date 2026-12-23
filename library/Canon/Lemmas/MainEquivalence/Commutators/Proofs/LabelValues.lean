import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SpreadProducts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries

/-!
# Sheaves of representations for one label

A point of the spread prestack for one label is a point of the curve with a point of a prestack `W`.
So a functor from representations to sheaves on `W` gives sheaves there.

## Main definitions

* `SatakeTheory.MainEquivalence.labelValues`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  {A : Type*} [Category* A]

/-- The sheaves of representations for one label. -/
abbrev labelValues (V : A ⥤ sheafColours W) :
    A ⥤ sheafColours (spreadPrestack X W (Labels.{u} 0)) :=
  V ⋙ colourPullback (entryValue X W ⟨0⟩)

end SatakeTheory.MainEquivalence
