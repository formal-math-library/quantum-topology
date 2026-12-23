import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The sum of the positive roots is twice the Weyl vector

## Main result

* `QuantumGroup.CartanDatum.IsFiniteType.eq_twoRho_iff`: the sum of the positive roots is the only
  element `2ρ` of the root lattice, where `ρ` is the sum of the fundamental weights.
-/

namespace QuantumGroup.CartanDatum

/-- **The sum of the positive roots** of a datum of finite type is the only element of the root
lattice that is twice the sum `ρ` of the fundamental weights. -/
theorem IsFiniteType.eq_twoRho_iff {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {x : I →₀ ℤ} : x = C.twoRho ↔ C.toWeight x = 2 • C.rho := by
  rw [← hC.toWeight_twoRho, hC.toWeight_injective.eq_iff, DFunLike.coe_fn_eq]

end QuantumGroup.CartanDatum
