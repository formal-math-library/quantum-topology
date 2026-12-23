/-
The restriction of a weight to the centre of `SL(n)` in the proofs is the official central
character.
-/
import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL
import Canon.Published3.RootSystem.SlCentralCharacter

/-!
# The central character of a weight

The proofs write the group `ℤ/n` multiplicatively, the official central character has values in the
additive group.  The classes are the same.
-/

namespace Published3.Links.CentralWeight

/-- The central weight of the proofs is the official central character. -/
theorem centralWeight_eq (n : ℕ) (l : Fin (n - 1) → ℤ) :
    Canon.centralWeight n l = Multiplicative.ofAdd (slCentralCharacter n l) :=
  rfl

end Published3.Links.CentralWeight
