/-
The pivot of a weight module and the scalar of the twist of a typical module, in two versions.
-/
import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CutClosureTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledPlainInvariance
import Canon.Published3.QuantumGroup.UnrolledPivotalEndomorphism
import Canon.Published3.QuantumGroup.UnrolledTwistScalar

/-!
# The pivot and the twist scalar of the unrolled quantum group

The proofs about cut closures of braids take modules over the quotient of the unrolled quantum group
of `sl(2)` by `E ^ r` and `F ^ r`.  The functor `CGP.Bridge.toOtherModule` from the official weight
modules to these keeps the spaces, and along it the action of the pivotal element `K ^ (1 - r)` is
the official one.  The scalar of the twist of a typical module is the same number.

## Main results

* `Published3.Links.UnrolledPivot.pivotMap_eq`: the action of the pivotal element.
* `Published3.Links.UnrolledPivot.twistScalar_eq`: the scalar of the twist.
-/

open CGP.Bridge
open QuantumGroup.UnrolledSl2 (WeightModuleB)

namespace Published3.Links.UnrolledPivot

variable {r : ℕ} [r.AtLeastTwo]

/-- **The action of the pivotal element.** On every official weight module, taken as a module over
the quotient algebra, the pivot of the proofs is the official pivotal endomorphism. -/
theorem pivotMap_eq (X : WeightModuleB r) :
    Canon.UnrolledWeightModule.pivotMap (toOtherObj X) = UnrolledSl2.pivotalEndomorphism X := by
  have h := restrictedAction_restrictedMap X (UnrolledSl2.pivotalElement r)
  rw [UnrolledSl2.pivotalElement, map_pow, restrictedMap_Kinv] at h
  exact h

omit [r.AtLeastTwo] in
/-- **The scalar of the twist** of a typical module is the same number. -/
theorem twistScalar_eq (α : ℂ) :
    Canon.UnrolledWeightModule.twistScalar r α = UnrolledSl2.twistScalar r α :=
  rfl

end Published3.Links.UnrolledPivot
