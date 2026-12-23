/-
The quantum dimension of a Weyl module of the restricted quantum group.
-/
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Canon.Lemmas.Tilting.Character.WeylModuleTrace

/-!
# The quantum dimension of a Weyl module

Let `C` be a Cartan datum of finite type, `ζ` a unit of a field and `x` a dominant weight.  The
quantum dimension of the Weyl module of highest weight `x` is the trace of `K_{2ρ}` on it.  When
the formal character of the module is the Weyl character of `x`, Weyl's formula gives it as a
quotient of Weyl's products.

* `Tilting.trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq`: the trace of `K_{2ρ}`,
  times Weyl's product at `ρ`, is Weyl's product at `x + ρ`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)

/-- **The quantum dimension of a Weyl module**, when the formal character of the module is the
Weyl character: the trace of `K_{2ρ}` on the Weyl module of a dominant highest weight `x`,
times Weyl's product at `ρ`, is Weyl's product at `x + ρ`. -/
theorem trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x)
    (hchar : RestrictedUq.character (WeylModule.action C k ζ x) = C.weylCharacter x) :
    LinearMap.trace k (WeylModule C k ζ x)
        (WeylModule.action C k ζ x (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) *
      C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) := by
  rw [trace_K_weylModule_of_character_eq C ζ hC hx hchar]
  exact C.finsum_coeff_weylCharacter_mul_qWeylProduct ζ hC x

end Tilting
