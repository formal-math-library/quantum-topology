import Canon.Lemmas.Links3.IntegrableModule.IntegralWeightSpace
import Canon.Lemmas.Links3.Proofs.QuantumGroup.HighestWeightProjection
import Canon.Lemmas.Links3.Proofs.QuantumGroup.IntegralPart
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.IntegralSl2
import Canon.Published3.IntegrableModule.IntegralWeightSpace

/-!
# The parts of the integral form of an integrable highest weight module

The proofs take the part in degree `ν` of the integral form of `V(λ)` as a span of products of
divided powers, applied to the highest weight vector.  The isomorphism of the two modules `V(λ)`
takes it onto the official weight space of the integral form.
-/

open QuantumGroup

namespace Published3.Links.IntegralDegreePart

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] {W : WeightLattice C P}
  {lam : P} {hlam : W.IsDominant lam}

/-- **The parts of the integral form.**  The isomorphism of the two modules `V(λ)` takes the part in
degree `ν` of the one integral form onto the weight space for `ν` of the other. -/
theorem apply_mem_integralWeightSpace_iff
    {e : Canon.QuantumGroup.HighestWeightModule C.toOther (fun i => (W.coroot i lam).toNat)
        ≃ₗ[RatFunc ℚ] QuantumGroup.IntegrableModule W lam hlam}
    (he : e (Canon.QuantumGroup.highestWeightVector C.toOther _) =
      IntegrableModule.vector W lam hlam)
    (hs : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) v,
      e (Uq.genericEquiv C u • v) = u • e v) (ν : I →₀ ℕ)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther fun i => (W.coroot i lam).toNat) :
    e v ∈ Published3.IntegrableModule.integralWeightSpace W lam hlam ν ↔
      v ∈ Canon.QuantumGroup.integralDegreePart C.toOther _ ν := by
  refine (IntegrableModule.mem_integralForm_and_mem_weightSpace_iff W lam hlam ν (e v)).trans ?_
  rw [Canon.QuantumGroup.mem_integralDegreePart]
  constructor
  · rintro ⟨Q, hQ, hQν, hv⟩
    obtain ⟨x, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective Q
    obtain ⟨hx, hxν⟩ := Canon.NegativeHalf.mem_integralPart.1
      ((IntegralPart.ofOther_mem_integralWeightSpace_iff C ν x).1 ⟨hQ, hQν⟩)
    exact ⟨x, hx, hxν, e.injective ((HighestWeightModule.apply_projHighestWeight he hs x).trans
      hv.symm)⟩
  · rintro ⟨x, hx, hxν, rfl⟩
    obtain ⟨hQ, hQν⟩ := (IntegralPart.ofOther_mem_integralWeightSpace_iff C ν x).2
      (Canon.NegativeHalf.mem_integralPart.2 ⟨hx, hxν⟩)
    exact ⟨_, hQ, hQν, HighestWeightModule.apply_projHighestWeight he hs x⟩

end Published3.Links.IntegralDegreePart
