import Canon.Bridge.Proofs.QuantumLie.Datum

/-!
# The two notions of a Cartan datum of finite type agree

A Cartan datum of this library is of finite type when its invariant form is positive definite on
the functions `I → ℤ`; in the other part of the library the index set is asked to be finite and the form to be
positive definite on the finitely supported functions.  `QuantumGroup.CartanDatum.toOther` carries
the one notion to the other.

* `FurtherNotions.isFiniteType_toOther_iff`: the two notions agree on a finite index set.
-/

namespace FurtherNotions

open QuantumGroup

/-- **The two notions of finite type agree.** A Cartan datum on a finite index set is of finite
type exactly when the Cartan datum that it gives in the other part of the library is. -/
theorem isFiniteType_toOther_iff {I : Type*} [Fintype I] (C : CartanDatum I) :
    C.toOther.IsFiniteType ↔ C.IsFiniteType := by
  refine ⟨fun h β hβ => ?_, C.isFiniteType_toOther⟩
  have h0 : Finsupp.equivFunOnFinite.symm β ≠ 0 := fun h0 =>
    hβ (by simpa using congrArg DFunLike.coe h0)
  simpa [CartanDatum.form_toOther_self] using h.2 _ h0

end FurtherNotions
