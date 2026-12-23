import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.ColoredJones.RossoJones

/-!
# The twist of a Weyl module

The twist of the quantum group acts on the Weyl module of highest weight `n` by a power of a root
`s` of the parameter. The official scalar `QuantumGroup.CartanDatum.twistScalar` is this power of
`s`.

## Main results

* `Published3.Links.WeylTwist.twistScalar_eq`: the official scalar has the exponent of the proofs.
-/

open QuantumGroup

namespace Published3.Links.WeylTwist

/-- **The exponent of the twist** is the official one. Let `C` be a Cartan datum of finite type with
a symmetrizer `1`, as all simple data are, let `D` be the determinant of the Cartan matrix and `L`
the denominator of the invariant form on weights. The official scalar is written with a root `σ` of
order `D` of the parameter, the scalar of the proofs with the root `s = σ ^ (D / L)` of order
`L`. -/
theorem twistScalar_eq {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) {K : Type*} [CommRing K] (σ : Kˣ) (n : I → ℕ) :
    C.twistScalar σ (fun i => (n i : ℤ)) = (σ ^ (C.index / (C.toOther.weightDenominator : ℤ))) ^
      Canon.LusztigSpecialisation.weylTwistExponent C.toOther n := by
  rw [← zpow_mul, RestrictedUq.index_div_mul_weylTwistExponent hC hd, CartanDatum.twistScalar,
    C.scaledWeightForm_add_right, ← C.scaledWeightForm_smul_right]
  rfl

end Published3.Links.WeylTwist
