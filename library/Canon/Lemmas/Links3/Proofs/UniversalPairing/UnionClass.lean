import Canon.Lemmas.FieldTheoryResults.UniversalPairing.DiagonalDominance
import Canon.Published3.Bordism.UnionClass

/-!
# The union of two manifolds along their boundary: two versions that agree

The class of the closed manifold glued from two manifolds with the same boundary is, in the proofs
on universal pairings, that of the official definition.
-/

open BordismB

namespace Published3.Links.UnionClass

/-- **Union classes agree.** -/
theorem unionClass_eq {m : ℕ} {S : ClosedOrientedManifold m} (P Q : SigmaManifold.Class S) :
    FieldTheoryResults.UniversalPairing.unionClass P Q = Bordism.unionClass P Q :=
  Quotient.inductionOn₂ P Q fun A B =>
    FieldTheoryResults.UniversalPairing.unionClass_mk (A.exists_isUnion B).choose_spec

end Published3.Links.UnionClass
