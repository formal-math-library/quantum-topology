import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Canon.StatementNotions.WebsterWilliamson.Restriction

/-!
# The inclusion of an open substack

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart.inclusion U`: the inclusion of an open substack, as a
  map of quotient stacks.
-/

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The inclusion of an open substack. -/
def OpenPart.inclusion (U : OpenPart S) : Map (Weil.openSubstack U) S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The inclusion of an open substack is smooth. -/
theorem OpenPart.isSmooth_inclusion {k : Type} [Field k] {S : QuotientStack k} (U : OpenPart S) :
    U.inclusion.IsSmooth :=
  Weil.isSmooth_val

end WebsterWilliamson.QuotientStack
