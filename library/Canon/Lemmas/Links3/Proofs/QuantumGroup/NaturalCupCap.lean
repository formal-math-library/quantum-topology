import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Kauffman
import Canon.Published3.RestrictedSl2.CupCap

/-!
# The cup and the cap of the natural module of quantum `sl₂`

The proofs and the official version have the natural module of quantum `sl₂` at `ζ` on the same
column vectors, see `Published3.Links.NaturalModule.naturalModule_agreement`.  Their cups differ by
the factor `ζ` and their caps by the factor `ζ⁻¹`.  So a loop has the same value, and the composite
`V ⊗ V ⟶ V ⊗ V` of the cap and the cup is the same map.

## Main results

* `Published3.Links.NaturalCupCap.naturalCapMap_eq`,
  `Published3.Links.NaturalCupCap.naturalCapHom_eq` and
  `Published3.Links.NaturalCupCap.naturalCap_eq`
* `Published3.Links.NaturalCupCap.naturalCupHom_eq` and
  `Published3.Links.NaturalCupCap.naturalCup_eq`
-/

noncomputable section

open TensorProduct Canon.LusztigSpecialisation

namespace Published3.Links.NaturalCupCap

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

omit [CharZero k] in
/-- **The cap** of the proofs is `ζ⁻¹` times the official one, as a form on column vectors. -/
theorem naturalCapMap_eq :
    Canon.NaturalModule.naturalCapMap ζ = ((ζ⁻¹ : kˣ) : k) • (RestrictedSl2.cap ζ).1 := by
  refine TensorProduct.ext' fun v w => (Canon.NaturalModule.naturalCapMap_tmul ζ v w).trans ?_
  change _ = ((ζ⁻¹ : kˣ) : k) * RestrictedSl2.capForm k ζ (v ⊗ₜ w)
  rw [RestrictedSl2.capForm_tmul, mul_sub, Units.inv_mul_cancel_left]

/-- The cap of the proofs, as a homomorphism of modules, acts as `ζ⁻¹` times the official one. -/
theorem naturalCapHom_eq : (Canon.NaturalModule.naturalCapHom ζ).hom.hom.hom =
    ((ζ⁻¹ : kˣ) : k) • (RestrictedSl2.cap ζ).1 :=
  naturalCapMap_eq ζ

/-- The cap of the proofs, as a homomorphism of tilting modules, acts as `ζ⁻¹` times the official
one. -/
theorem naturalCap_eq [(tiltingModules (Canon.CartanDatum.typeA 1) ζ).IsMonoidal] :
    (Canon.NaturalModule.naturalCap ζ).hom.hom.hom.hom =
      ((ζ⁻¹ : kˣ) : k) • (RestrictedSl2.cap ζ).1 :=
  naturalCapMap_eq ζ

/-- **The cup** of the proofs, as a homomorphism of modules, acts as `ζ` times the official one. -/
theorem naturalCupHom_eq : (Canon.NaturalModule.naturalCupHom ζ).hom.hom.hom =
    (ζ : k) • (RestrictedSl2.cup ζ).1 := by
  refine LinearMap.ext_ring ?_
  change (1 : k) • Canon.NaturalModule.naturalCupVector ζ =
    (ζ : k) • ((1 : k) • RestrictedSl2.cupVector k ζ)
  have h₀ : Canon.NaturalModule.vPos = (Pi.single 0 1 : Fin 2 → k) := by
    ext i; fin_cases i <;> rfl
  have h₁ : Canon.NaturalModule.vNeg = (Pi.single 1 1 : Fin 2 → k) := by
    ext i; fin_cases i <;> rfl
  rw [one_smul, one_smul, Canon.NaturalModule.naturalCupVector, h₀, h₁, smul_sub, smul_smul,
    Units.mul_inv, one_smul]
  exact (congrArg₂ (· + ·) (neg_smul (ζ : k) ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k]
    (Pi.single 1 1 : Fin 2 → k))) rfl).trans (neg_add_eq_sub _ _)

/-- The cup of the proofs, as a homomorphism of tilting modules, acts as `ζ` times the official
one. -/
theorem naturalCup_eq [(tiltingModules (Canon.CartanDatum.typeA 1) ζ).IsMonoidal] :
    (Canon.NaturalModule.naturalCup ζ).hom.hom.hom.hom = (ζ : k) • (RestrictedSl2.cup ζ).1 :=
  naturalCupHom_eq ζ

end Published3.Links.NaturalCupCap

end
