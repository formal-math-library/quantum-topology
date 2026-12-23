/-
The value of the braiding of the circle as a half twist into the pants with exchanged legs.
-/
import Canon.Lemmas.BordismPresentation.Model.Balance
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The braiding as a half twist

When the data of the circle have cells of the circle on a standard model of the surface of the
multiplication, the value of the generator `β` is in this model a half twist into the same surface
with exchanged legs, followed by the expansion of the exchange.

## Main results

* `ShortProofs.TuraevViroExtended.exists_halfTwist_beta`.
-/

open CategoryTheory Bicategory BordismB BordismPresentation BordismPresentation.Model
open TwoBordism (Class)
open Oriented Oriented.CobBicat

namespace ShortProofs.TuraevViroExtended

/-- For cells of the circle on a standard model of the pair of pants the value of `β` is a half
twist in the model into the pair of pants with exchanged legs followed by the expansion of the
exchange. -/
theorem exists_halfTwist_beta {I : BuildInput} {ι : BordismB.carrier I.mul → ℂ}
    {κ : BordismB.carrier I.unit → ℂ} (hs : IsStandardPants I.mul ι)
    (hcells : (BordismBicat.monoidalCells 1).IsCircleCells I.mul ι κ I.assoc.hom I.leftUnit.hom
      I.rightUnit.hom I.braid.hom I.twist.hom) :
    ∃ (h : ℂ → ℂ) (T : CollarDiffeo I.mul (BordismB.readIn I.mul legSwap)),
      IsPlanarHalfTwist (-1) h ∧ (∀ x, ι (T.toDiffeomorph x) = h (ι x)) ∧
        dataHom₂ I.data RibbonGen₂.beta =
          Class.ofDiffeo (T.trans (absorbDiffeo legSwap I.mul).symm) := by
  obtain ⟨-, -, σ, δ, -, -, -, -, -, hβ, -⟩ := hcells
  obtain ⟨h, hh, T, hT, hβT⟩ := exists_eq_halfTwist_of_isCircleBraiding hs hβ
  exact ⟨h, T, hh, hT, hβT⟩

end ShortProofs.TuraevViroExtended
