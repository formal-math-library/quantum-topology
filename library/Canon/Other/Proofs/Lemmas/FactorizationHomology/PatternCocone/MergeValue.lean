import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightPair
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue

/-!
# The value at an upright pair

The value of the family with the upright pair is the value of the family with the product of the
first two labels at the first point.

## Main definitions

* `Canon.GluingPattern.mergeValue`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- The value at an upright pair is the value at the family for the merged labels. -/
def mergeValue (c : P.PointFamily (r + 1)) {ε : ℝ} (h : P.IsUprightLength c ε) :
    (patternValue J hJ (r + 2)).obj ⟨P.upright c ε h⟩ ≅
      DiscTuple.merge A r ⋙ (patternValue J hJ (r + 1)).obj ⟨c⟩ :=
  ListedMove.blockValueIso a (DiscTuple.mergeBlockIso A) (P.keyList_upright c h)

end Canon.GluingPattern

end
