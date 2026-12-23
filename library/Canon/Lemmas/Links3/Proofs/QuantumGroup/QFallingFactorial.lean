import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Published3.QuantumGroup.QFallingFactorial

/-!
# Products of consecutive quantum integers

The product `[x] [x - 1] ⋯ [x - j + 1]` of the proofs is the official quantum falling factorial.
-/

namespace Published3.Links

/-- The products of `j` consecutive quantum integers agree. -/
theorem qFalling_eq_qFallingFactorial {k : Type*} [CommRing k] (q : kˣ) (x : ℤ) (j : ℕ) :
    Canon.RootDatum.qFalling q x j = QuantumGroup.qFallingFactorial q x j :=
  Finset.prod_congr rfl fun _ _ => _root_.QuantumGroup.otherQInt_eq q _

end Published3.Links
