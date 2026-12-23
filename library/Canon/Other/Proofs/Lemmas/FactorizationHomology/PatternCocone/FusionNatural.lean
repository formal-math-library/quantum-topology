import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.CrossingValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Fuse
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.TurnValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightValue

/-!
# Fusion of the values of a gluing pattern is natural

The values of a gluing pattern at configurations are natural under fusion of a short pair: along
the generating motions of standard families, crossings and turns of a framing lift to upright
pairs with the values of the merged motions.

## Main results

* `Canon.GluingPattern.isFusionNatural`
-/

open CategoryTheory MonoidalCategory Topology Filter

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}

/-- The values of a gluing pattern with exchanging, multiplicative jumps are natural under
fusion. -/
theorem isFusionNatural (hJ : P.JumpsExchange J)
    (hmul : ∀ p, ListedMove.IsMultiplicativeJump (J p)) : P.IsFusionNatural hJ :=
  fun _ _ _ p => isFuseNatural_of_special
    (fun _ _ _ _ q hp hl g hg h h' => patternValue_uprightPath hJ q hp hl g hg h h')
    (fun ν => exists_framingTurn_value hJ ν)
    (fun p ν hw => exists_crossing_value hJ hmul p ν hw) p

end Canon.GluingPattern

end
