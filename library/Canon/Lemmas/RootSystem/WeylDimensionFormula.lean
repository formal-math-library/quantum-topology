/-
Weyl's formula for the quantum dimension, in the group ring of the weight lattice.
-/
import Canon.Lemmas.RootSystem.EvalWeight
import Canon.Lemmas.RootSystem.WeylDenominatorEval

/-!
# Weyl's formula for the quantum dimension

Let `C` be a Cartan datum of finite type and `ζ` a unit of a field.  The value of the Weyl
character `χ_x` at the character `e^μ ↦ ζ ^ (μ | 2ρ)` of the weight lattice is the quantum
dimension of the highest weight `x`.  Weyl's formula `A_ρ * χ_x = A_(x + ρ)` and the
denominator identity, evaluated at this character, express it through Weyl's products.

* `CartanDatum.finsum_coeff_weylCharacter_mul_qWeylProduct`: the value of `χ_x`, times Weyl's
  product at `ρ`, is Weyl's product at `x + ρ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- **Weyl's formula for the quantum dimension.**  The value of the Weyl character of `x` at
`e^μ ↦ ζ ^ (μ | 2ρ)`, times Weyl's product at `ρ`, is Weyl's product at `x + ρ`. -/
theorem finsum_coeff_weylCharacter_mul_qWeylProduct (hC : C.IsFiniteType) (x : I → ℤ) :
    (∑ᶠ μ : I → ℤ, ((C.weylCharacter x).coeff μ : k) *
        ((ζ ^ C.weight μ C.twoRho : kˣ) : k)) * C.qWeylProduct ζ C.rho =
      C.qWeylProduct ζ (x + C.rho) := by
  have := hC.finite_weylGroup
  have h := congrArg (C.evalWeight ζ C.twoRho) (hC.weylAlternant_rho_mul_weylCharacter x)
  rw [map_mul, evalWeight_weylAlternant, evalWeight_weylAlternant,
    finsum_weylGroup_zpow_weight_twoRho C ζ hC, finsum_weylGroup_zpow_weight_twoRho C ζ hC,
    evalWeight_apply] at h
  rw [mul_comm]
  exact h

end CartanDatum

end QuantumGroup
