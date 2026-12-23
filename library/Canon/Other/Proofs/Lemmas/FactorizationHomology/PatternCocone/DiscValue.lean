import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow

/-!
# Values of families of discs on the surface of a gluing pattern

The value of a family of discs is that of its shadow.

## Main definitions

* `Canon.GluingPattern.patternDiscValue`: the values of families of discs.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} (P : GluingPattern n) {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- The value of a family of discs: that of its shadow. -/
def patternDiscValue : DiscValue A (actionMonad a A).Algebra P.orientation :=
  fun r => FundamentalGroupoid.map (P.shadow r) ⋙ patternValue J hJ r

end Canon.GluingPattern

end
