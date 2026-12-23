import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorTraces

/-!
# Covectors that kill the Lie algebra of an attractor

The covectors of a group that kill the Lie algebra of the attractor of a one-parameter group have
positive weights, also with coefficients in an algebra.

## Main results

* `MainEquivalence.mem_weightsGE_one`: for covectors.
* `MainEquivalence.mem_range_weightsGE_one`: with coefficients.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic SatakeTheory.MainEquivalence LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} [Algebra.FiniteType k H] [CharZero k]
  [Module.Free ℤ X]

/-- **Covectors that kill the Lie algebra of the attractor** have positive weights. -/
theorem mem_weightsGE_one {ν : Module.Dual k (PointDerivation k H)}
    (h : ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l), ν ξ = 0) :
    ν ∈ weightsGE (parabolicCocharacter φ l) ((coadjointComodule k H).restrict
      (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)).toCoalgHom) 1 := by
  let M := (coadjointComodule k H).restrict
    (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)).toCoalgHom
  have hν : (show M from ν) ∈ ⨆ n, FDComod.weightSpace (parabolicCocharacter φ l) M n :=
    (FDComod.iSup_weightSpace (parabolicCocharacter φ l) M) ▸ Submodule.mem_top
  obtain ⟨f, hf, hfν⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hν
  have hf' (n : ℤ) : f n ∈ FDComod.weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
      (adjointComodule k H).dual n := by
    rw [show (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ = (parabolicCocharacter φ l).comp
      (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)) from rfl]
    exact (mem_weightSpace_restrict _ _).1 (hf n)
  suffices h₀ : ∀ n ≤ 0, f n = 0 by
    refine hfν ▸ sum_mem fun n _ => ?_
    rcases le_or_gt 1 n with hn | hn
    · exact mem_weightsGE hn (hf n)
    · exact h₀ n (by omega) ▸ zero_mem _
  refine fun n hn => LinearMap.ext fun ξ => ?_
  change (show Module.Dual k (PointDerivation k H) from f n) ξ = 0
  obtain ⟨g, hg, rfl⟩ := exists_finsupp_torusWeight φ ξ
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun χ _ => ?_
  have hw (m : ℤ) (hm : m + l χ ≠ 0) :
      (show Module.Dual k (PointDerivation k H) from f m) (g χ) = 0 :=
    dual_apply_eq_zero_of_weight (hf' m)
      (mem_weightSpace_comp (mem_weightSpace_adjointComodule_iff.2 (hg χ))) hm
  by_cases hχ : n + l χ = 0
  · have h₁ := h (g χ) ((mem_idealLie_attractorIdeal _ l).2 fun x hx a ha =>
      toForm_eq_zero_of_weight (hg χ) (by rintro rfl; omega) ha)
    let e : M →ₗ[k] k := (LinearMap.applyₗ (g χ) : Module.Dual k (PointDerivation k H) →ₗ[k] k)
    have h₂ : e (f.sum fun _ x => x) = e (f n) := by
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_single n (fun m _ hm => hw m (by omega)) fun hn => ?_
      rw [Finsupp.notMem_support_iff.1 hn, map_zero]
    exact h₂.symm.trans ((congrArg e hfν).trans h₁)
  · exact hw n hχ

/-- **Covectors with coefficients** that kill the Lie algebra of the attractor. -/
theorem mem_range_weightsGE_one {B : Type u} [CommRing B] [Algebra k B]
    {z : B ⊗[k] coadjointComodule k H}
    (h : ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l), coadjointValue z ξ = 0) :
    z ∈ LinearMap.range ((weightsGE (parabolicCocharacter φ l) ((coadjointComodule k H).restrict
      (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)).toCoalgHom)
        1).subtype.lTensor B) := by
  classical
  let N := Module.Dual k (PointDerivation k H)
  let b := Module.Basis.ofVectorSpace k B
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := N) b
  have hb (c : B →ₗ[k] k) (y : B ⊗[k] N) (ξ : PointDerivation k H) :
      (TensorProduct.lid k N (c.rTensor N y)) ξ = c (coadjointValue y ξ) := by
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero c).symm
    | add y y' h h' =>
      have hy : coadjointValue (y + y') = coadjointValue y + coadjointValue y' := map_add _ y y'
      rw [map_add, map_add, hy, LinearMap.add_apply, h, h']
      exact (map_add c _ _).symm
    | tmul a ν => exact (mul_comm _ _).trans (map_smul c (ν ξ) a).symm
  have hz : ∑ i ∈ (e z).support, b i ⊗ₜ[k] e z i = z :=
    (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b (e z)).symm.trans (e.symm_apply_apply z)
  refine hz ▸ sum_mem fun i _ => ⟨b i ⊗ₜ ⟨e z i, mem_weightsGE_one fun ξ hξ => ?_⟩,
    LinearMap.lTensor_tmul ..⟩
  exact (congrArg (fun ν : N => ν ξ) (TensorProduct.equivFinsuppOfBasisLeft_apply b z i)).trans
    ((hb _ z ξ).trans ((congrArg _ (h ξ hξ)).trans (map_zero _)))

end MainEquivalence

end
