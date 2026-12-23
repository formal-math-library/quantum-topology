import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnCycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.GeometricSeen
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.WindowValue

/-!
# Window neighbours have one normalised value at the winding cycles

The winding colour is kept outside discs and by changes of drawing and depends outside a disc on
the picture there only. So between its colour cycles fine window neighbours with generators over
their Morse windows have one normalised value.

## Main results

* `Canon.LinkHomology.normalised_eq_windingCycle`.
-/

noncomputable section

namespace Canon.LinkHomology

open CategoryTheory LinkCobordism

/-- **Fine window neighbours have one normalised value at the winding cycles**, where fine
surfaces have generators over Morse windows. -/
theorem normalised_eq_windingCycle
    (hgen : ∀ ⦃X Y : DrawnDiagram⦄ (W : LinkCobordism X.link Y.link), W.IsFine →
      W.HasMorseGenerators)
    ⦃X Y : DrawnDiagram⦄ (W W' : LinkCobordism X.link Y.link) (hW : W.IsFine) (hW' : W'.IsFine)
    (h : WindowStep W W') (n n' : (normalisedTheory windingCycle).obj X ⟶
      (normalisedTheory windingCycle).obj Y)
    (hn : (normalisedTheory windingCycle).HasValue W 0 X 1 Y n)
    (hn' : (normalisedTheory windingCycle).HasValue W' 0 X 1 Y n') : n = n' :=
  h.normalised_eq hW hW' isKeptOutside_windingColour isKeptByRedrawing_windingColour
    isSeenOutside_windingColour (hgen W' hW') hn hn'

end Canon.LinkHomology

end
