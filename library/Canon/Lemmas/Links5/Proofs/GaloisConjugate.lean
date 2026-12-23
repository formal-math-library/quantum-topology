import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ScalarChange
import Canon.Published5.GaloisConjugate

/-!
# The change of scalars of the Kazhdan–Wenzl proofs is the Galois conjugate

The proofs of the classification of braided categorifications change the scalars of a
categorification by an automorphism `σ` of the field, so that `a` acts as `σ a` did. This is the
Galois conjugate by `σ⁻¹`, and the Galois conjugate by `σ` is the change of scalars by `σ⁻¹`.

* `Links5.scalarTwist_eq_galoisConjugate`, `Links5.galoisConjugate_eq_scalarTwist`: the equalities.
-/

open TubaWenzl

namespace Links5

universe w' w v u

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (σ : k ≃+* k) (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The Galois conjugate by `σ` is the change of scalars by the inverse of `σ`. -/
theorem galoisConjugate_eq_scalarTwist :
    Published5.galoisConjugate σ 𝒞 = 𝒞.scalarTwist σ.symm :=
  rfl

/-- The change of scalars by `σ` is the Galois conjugate by the inverse of `σ`. -/
theorem scalarTwist_eq_galoisConjugate :
    𝒞.scalarTwist σ = Published5.galoisConjugate σ.symm 𝒞 :=
  rfl

end Links5
