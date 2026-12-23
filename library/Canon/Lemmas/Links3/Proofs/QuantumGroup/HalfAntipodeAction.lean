import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepDual
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.LeadingCoefficient
import Canon.Published3.QuantumGroup.HalfAntipodeAction

/-!
# The positive half acting through the antipode

In the proofs the elements of the positive half of a quantum group act on a weight representation
from the right, the generators acting by the operators `-K i⁻¹ E i`. This is the official action
through the antipode.

## Main results

* `Published3.Links.WeightRep.antipodeAction_ofCanon`
-/

namespace Published3.Links.WeightRep

open Canon.RootDatum.TriangularModel Published3.QuantumGroup

variable {I : Type} {D : Canon.CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  (V : Canon.WeightRepresentation D.weightLattice q)

/-- **The action through the antipode.** An element of the positive half of the proofs acts on a
weight representation as the corresponding element of the official positive half. -/
theorem antipodeAction_ofCanon (x : Pos D q) :
    (ofCanon V).antipodeAction (positiveHalfEquiv D q x) = V.descend x := by
  refine AlgHom.congr_fun (φ₁ := (ofCanon V).antipodeAction.comp (positiveHalfEquiv D q).toAlgHom)
    (Pos.hom_ext fun i => ((congrArg _ (positiveHalfEquiv_theta D q i)).trans
      (PositiveHalf.lift_theta k q _ _ _ i)).trans ?_) x
  refine MulOpposite.unop_injective (Eq.trans ?_ (V.unop_descend_theta i).symm)
  exact congrArg (fun K => -(K * V.E i)) (K_neg_ofCanon V i)

end Published3.Links.WeightRep
