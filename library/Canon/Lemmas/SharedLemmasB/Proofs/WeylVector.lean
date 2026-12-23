import Canon.Bridge.Proofs.QuantumLie.Datum

/-!
# The Weyl vector in the two parts of the library

The two structures of Cartan data have the same Weyl vector. For a datum of finite type it is half
the sum of the positive roots of either part of the library.

## Main results

* `SharedLemmasB.weylVector_toOther`: the Weyl vectors agree.
* `SharedLemmasB.toWeight_twoRho_toOther`: twice the Weyl vector is the sum of the positive roots.
-/

open QuantumGroup

namespace SharedLemmasB

variable {I : Type*} (C : CartanDatum I)

/-- The Weyl vectors of the two structures of Cartan data agree. -/
theorem weylVector_toOther : C.toOther.weylVector = C.rho :=
  rfl

/-- For a Cartan datum of finite type the sum of the positive roots of the other part of the library is twice
the Weyl vector of this one. -/
theorem toWeight_twoRho_toOther [Fintype I] (hC : C.IsFiniteType) (i : I) :
    C.toWeight C.toOther.twoRho i = 2 * C.rho i := by
  classical
  rw [C.twoRho_toOther hC, hC.toWeight_twoRho_apply]
  rfl

end SharedLemmasB
