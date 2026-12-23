import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Published3.QuantumGroup.SmallQuotient
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The projection onto the small quantum group

The proofs take the homomorphism `QuantumGroup.SmallSlTwo.ofUqHom` from the presentation
`UqSl2.U ζ` of the quantum group of `sl₂`, in which the commutator relation has no denominator, to
the small quantum group at a root of unity `ζ` of odd order.  It is the official projection.

## Main definitions

* `Published3.Links.SmallQuotient.equivModel`: the isomorphism of the two presentations.

## Main results

* `Published3.Links.SmallQuotient.ofUqHom_equivModel`: the projections agree.
-/

open QuantumGroup SmallSlTwo

namespace Published3.Links.SmallQuotient

variable {k : Type*} [Field k] {ζ : kˣ}

/-- The two presentations of the quantum group of `sl₂` are isomorphic for a parameter `ζ` other
than `1` and `-1`: the commutator relations differ by the factor `ζ - ζ⁻¹`. -/
noncomputable def equivModel (h₁ : ζ ≠ 1) (h₂ : ζ ≠ -1) : QuantumSlTwo ζ ≃ₐ[k] UqSl2.U ζ :=
  have hc : UqSl2.gen .E * UqSl2.gen .F - UqSl2.gen .F * UqSl2.gen .E =
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (UqSl2.gen .K - UqSl2.gen .Kinv : UqSl2.U ζ) :=
    (eq_inv_smul_iff₀ (QuantumSlTwo.sub_inv_ne_zero h₁ h₂)).2 <| by
      rw [← Units.val_inv_eq_inv_val, UqSl2.E_F_comm]
  let f : QuantumSlTwo ζ →ₐ[k] UqSl2.U ζ :=
    QuantumSlTwo.lift ζ (UqSl2.gen .E) (UqSl2.gen .F) (UqSl2.gen .K) (UqSl2.gen .Kinv)
      UqSl2.K_mul_Kinv UqSl2.Kinv_mul_K
      (by simp [UqSl2.K_mul_E, mul_assoc, UqSl2.K_mul_Kinv])
      (by simp [UqSl2.K_mul_F, mul_assoc, UqSl2.K_mul_Kinv]) hc
  let g : UqSl2.U ζ →ₐ[k] QuantumSlTwo ζ :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
      | .E => QuantumSlTwo.E ζ
      | .F => QuantumSlTwo.F ζ
      | .K => QuantumSlTwo.K ζ
      | .Kinv => QuantumSlTwo.Kinv ζ, by
        rintro _ _ ⟨⟩
        · simp [QuantumSlTwo.K_mul_Kinv]
        · simp [QuantumSlTwo.Kinv_mul_K]
        · simp [QuantumSlTwo.K_mul_E]
        · simp [QuantumSlTwo.K_mul_F]
        · simpa using QuantumSlTwo.sub_inv_smul_commutator h₁ h₂⟩
  AlgEquiv.ofAlgHom f g (UqSl2.algHom_ext fun x => by cases x <;> simp [f, g])
    (QuantumSlTwo.algHom_ext (by simp [f, g]) (by simp [f, g]) (by simp [f, g]))

/-- The isomorphism keeps the generators. -/
theorem equivModel_generators (h₁ : ζ ≠ 1) (h₂ : ζ ≠ -1) :
    equivModel h₁ h₂ (QuantumSlTwo.E ζ) = UqSl2.gen .E ∧
      equivModel h₁ h₂ (QuantumSlTwo.F ζ) = UqSl2.gen .F ∧
      equivModel h₁ h₂ (QuantumSlTwo.K ζ) = UqSl2.gen .K :=
  ⟨QuantumSlTwo.lift_E .., QuantumSlTwo.lift_F .., QuantumSlTwo.lift_K ..⟩

/-- **The projections agree**: under the isomorphism of the two presentations of the quantum group,
which keeps the generators, the homomorphism of the proofs is the official projection.  As the order
`ℓ` of `ζ` is odd, the two hypotheses hold for `ℓ > 1`. -/
theorem ofUqHom_equivModel (ℓ : ℕ) [NeZero ℓ] [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]
    (h₁ : ζ ≠ 1) (h₂ : ζ ≠ -1) (x : QuantumSlTwo ζ) :
    ofUqHom ζ ℓ (equivModel h₁ h₂ x) = smallQuotient ζ ℓ x := by
  obtain ⟨hE, hF, hK⟩ := equivModel_generators h₁ h₂
  have h : (ofUqHom ζ ℓ).comp (equivModel h₁ h₂).toAlgHom = smallQuotient ζ ℓ :=
    QuantumSlTwo.algHom_ext (by simp [smallQuotient, quotientGen, hE])
      (by simp [smallQuotient, quotientGen, hF]) (by simp [smallQuotient, quotientGen, hK])
  exact DFunLike.congr_fun h x

end Published3.Links.SmallQuotient
