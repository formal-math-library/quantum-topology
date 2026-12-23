import Canon.MainEquivalence.ParabolicComodules

/-!
# Bounds on weights

The weights of a representation under a one-parameter group of a torus are the values of the
one-parameter group at the weights under the torus.

## Main results

* `MainEquivalence.hasWeightsLE_comp_iff`: the statement.
-/

noncomputable section

universe u

open CategoryTheory FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k A X : Type u} [Field k] [CommRing A] [Bialgebra k A] [AddCommGroup X]
  {φ : A →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

/-- A weight vector of a torus is one of each of its one-parameter groups. -/
theorem mem_weightSpace_comp {V : FDComod k A} {χ : X} {v : V} (hv : v ∈ weightSpace φ V χ) :
    v ∈ weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) V (l χ) := by
  have h : ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ).toCoalgHom.toLinearMap =
      (AddMonoidAlgebra.mapDomainBialgHom k l).toCoalgHom.toLinearMap ∘ₗ
        φ.toCoalgHom.toLinearMap := rfl
  rw [mem_weightSpace, h, LinearMap.lTensor_comp_apply, mem_weightSpace.1 hv,
    LinearMap.lTensor_tmul]
  exact congrArg _ (AddMonoidAlgebra.mapDomain_single)

/-- The weights of a subrepresentation are weights of the representation. -/
theorem HasWeightsLE.of_injective {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℤ}
    {M N : Comod.{u, u, u} k A} (hN : HasWeightsLE ψ w N) {f : M ⟶ N}
    (hf : Function.Injective (Comod.Hom.toLinearMap f)) : HasWeightsLE ψ w M := fun n hn v => by
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := k) _ hf ?_
  rw [DerivedGeometry.ComoduleComplex.lTensor_rTensor, ← Comod.Hom.comm_apply, hN n hn, map_zero]

/-- The weights under a one-parameter group `l` of a torus are the values of `l` at the weights
under the torus. -/
theorem hasWeightsLE_comp_iff {V : FDComod k A} {w : ℤ} :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) w V.toComod ↔
      ∀ χ, w < l χ → weightSpace φ V χ = ⊥ := by
  classical
  have key : ∀ (n : ℤ) (v : V),
      (weightFunctional ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) n).lTensor V
        (V.coact v) = 0 ↔
      act (weightFunctional ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) n) V v = 0 :=
    fun n v => (TensorProduct.rid k V).map_eq_zero_iff.symm
  refine ⟨fun h χ hχ => (Submodule.eq_bot_iff _).2 fun v hv => ?_, fun h n hn v => ?_⟩
  · have h1 := (key _ v).1 (h (l χ) hχ v)
    rwa [act_weightFunctional_eq _ V (mem_weightSpace_comp hv), if_pos rfl] at h1
  · refine (key n v).2 ?_
    obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight φ V v
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [act_weightFunctional_eq _ V (mem_weightSpace_comp (hf χ))]
    split_ifs with hχ
    · exact (Submodule.eq_bot_iff _).1 (h χ (hχ ▸ hn)) _ (hf χ)
    · rfl

end MainEquivalence
