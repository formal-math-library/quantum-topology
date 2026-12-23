import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourSums
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Sums of maps of sheaves

Maps in the monoidal homotopy category of quasi-coherent sheaves on a prestack can be added, and
tensor products and pullbacks are additive.

## Main definitions and results

* `SatakeTheory.additiveColours`: the sums, with `SatakeTheory.monoidalPreadditive_colours` and
  `SatakeTheory.additive_colourPullback`.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open LanglandsSpectral (sheafColours toSheafColours colourPullback)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- Maps of sheaves can be added. -/
@[reducible] def additiveColours : Preadditive (sheafColours Y) :=
  have := quasicategory_dgAlgebra k
  Hecke.preadditiveSheafColours (isCoCartesianFamily_moduleFamilyProj k) Y

attribute [local instance] additiveColours

/-- Tensor products of sheaves are additive. -/
theorem monoidalPreadditive_colours : MonoidalPreadditive (sheafColours Y) :=
  have := quasicategory_dgAlgebra k
  Hecke.monoidalPreadditive_sheafColours (isCoCartesianFamily_moduleFamilyProj k) Y

variable {Y}

/-- Pullback of sheaves is additive. -/
theorem additive_colourPullback {X : Prestack k} (f : X ⟶ Y) : (colourPullback f).Additive :=
  have := quasicategory_dgAlgebra k
  Hecke.additive_pullbackColours (isCoCartesianFamily_moduleFamilyProj k) f

end SatakeTheory

end
