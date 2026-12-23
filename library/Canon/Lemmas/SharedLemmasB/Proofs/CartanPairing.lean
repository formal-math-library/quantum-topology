import Canon.Bridge.Proofs.QuantumGroup.Datum

/-!
# The pairing of a Cartan datum: the two definitions agree

`QuantumGroup.CartanDatum.pairing` and `Canon.CartanDatum.dot` are the symmetric pairing `i · j`
of a Cartan datum. The bijection `QuantumGroup.CartanDatum.toOther` of the two structures of
Cartan data respects it: `SharedLemmasB.dot_toOther`.
-/

namespace SharedLemmasB

open QuantumGroup

/-- **The pairing of a Cartan datum.** The two pairings take the same values. -/
theorem dot_toOther {I : Type*} (C : CartanDatum I) (i j : I) :
    C.toOther.dot i j = C.pairing i j :=
  rfl

end SharedLemmasB
