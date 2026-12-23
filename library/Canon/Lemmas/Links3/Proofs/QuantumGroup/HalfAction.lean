import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.HighestWeight
import Canon.Published3.QuantumGroup.HalfAction

/-!
# The actions of the halves of a quantum group on a weight representation

The algebra presented by the quantum Serre relations acts in two ways on a weight representation:
its generators act by the operators `E i`, or by the operators `F i`. In the proofs these actions
are `Canon.WeightRepresentation.raise` and `Canon.WeightRepresentation.lower`. They are the official
actions of the positive and of the negative half.

## Main results

* `Published3.Links.WeightRep.positiveAction_ofCanon`: the action of the positive half.
* `Published3.Links.WeightRep.negativeAction_ofCanon`: the action of the negative half.
-/

namespace Published3.Links.WeightRep

open Canon.RootDatum.TriangularModel Published3.QuantumGroup

variable {I : Type} {D : Canon.CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  (V : Canon.WeightRepresentation D.weightLattice q)

/-- **The action of the positive half.** An element acts on a weight representation of the proofs as
the corresponding element of the official positive half. -/
theorem positiveAction_ofCanon (x : Pos D q) :
    (ofCanon V).positiveAction (positiveHalfEquiv D q x) = V.raise x :=
  AlgHom.congr_fun (φ₁ := (ofCanon V).positiveAction.comp (positiveHalfEquiv D q).toAlgHom)
    (Pos.hom_ext fun i => ((congrArg _ (positiveHalfEquiv_theta D q i)).trans
      (PositiveHalf.lift_theta k q _ _ _ i)).trans (V.raise_theta i).symm) x

/-- **The action of the negative half.** An element acts on a weight representation of the proofs as
the corresponding element of the official negative half. -/
theorem negativeAction_ofCanon (x : Pos D q) :
    (ofCanon V).negativeAction (positiveHalfEquiv D q x) = V.lower x :=
  AlgHom.congr_fun (φ₁ := (ofCanon V).negativeAction.comp (positiveHalfEquiv D q).toAlgHom)
    (Pos.hom_ext fun i => ((congrArg _ (positiveHalfEquiv_theta D q i)).trans
      (PositiveHalf.lift_theta k q _ _ _ i)).trans (V.lower_theta i).symm) x

end Published3.Links.WeightRep
