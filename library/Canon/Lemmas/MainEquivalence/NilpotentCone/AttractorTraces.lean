import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.MainEquivalence.Deformations.FiltrationTraces
import Canon.Lemmas.MainEquivalence.ParabolicComodules.WeightFiltration
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights

/-!
# Traces on representations of an attractor

Let `P` be the attractor of a one-parameter group `l` of a torus in an affine group `G`.  The
covectors of `G` that kill the Lie algebra of `P` form a representation `N` of `P` with positive
weights under `l`.  So sections of the objects associated to `N` raise the filtrations by weights,
and they have trace zero after natural maps with coefficients.

## Main results

* `MainEquivalence.weightsGE_one_eq_top`: the weights of the covectors.
* `MainEquivalence.coefficientTrace_eq_zero_of_weights`: the traces.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
  SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- Covectors vanish on vectors unless the weights are opposite. -/
theorem dual_apply_eq_zero_of_weight {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {M : FDComod k H}
    {m n : ℤ} {ν : Module.Dual k M} (hν : ν ∈ FDComod.weightSpace ψ M.dual n) {v : M}
    (hv : v ∈ FDComod.weightSpace ψ M m) (h : n + m ≠ 0) : ν v = 0 := by
  have h₁ (z : Module.Dual k M ⊗[k] H) : (ψ : H →ₐ[k] AddMonoidAlgebra k ℤ)
      (dualTensorHomEquiv k M H z v) =
        dualTensorHomEquiv k M _ (ψ.toCoalgHom.toLinearMap.lTensor _ z) v := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ν a => exact map_smul (ψ : H →ₐ[k] AddMonoidAlgebra k ℤ) (ν v) a
  have h₂ (z : M ⊗[k] H) : (ψ : H →ₐ[k] AddMonoidAlgebra k ℤ)
      (TensorProduct.lid k H (ν.rTensor H z)) =
        TensorProduct.lid k _ (ν.rTensor _ (ψ.toCoalgHom.toLinearMap.lTensor _ z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a => exact map_smul (ψ : H →ₐ[k] AddMonoidAlgebra k ℤ) (ν w) a
  have h₃ := congrArg (ψ : H →ₐ[k] AddMonoidAlgebra k ℤ)
    (LanglandsSpectral.dualTensorHomEquiv_dualCoact M ν v)
  have hν' := FDComod.mem_weightSpace.1 hν
  change ψ.toCoalgHom.toLinearMap.lTensor _ (M.dualCoact ν) = _ at hν'
  rw [h₁, ← LanglandsSpectral.antipode_bialgHom_apply, h₂, hν', FDComod.mem_weightSpace.1 hv,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, AddMonoidAlgebra.antipode_single,
    antipode_one] at h₃
  change ν v • AddMonoidAlgebra.single n (1 : k) = _ at h₃
  simpa [Finsupp.single_apply, show -m ≠ n by omega] using congrArg (AddMonoidAlgebra.coeff · n) h₃

/-- The weights of a restriction. -/
theorem mem_weightSpace_restrict {A B : Type u} [CommRing A] [Bialgebra k A] [CommRing B]
    [Bialgebra k B] (π : A →ₐc[k] B) (ψ : B →ₐc[k] AddMonoidAlgebra k ℤ) {M : FDComod k A} {n : ℤ}
    {v : M} : v ∈ FDComod.weightSpace ψ (M.restrict π.toCoalgHom) n ↔
      v ∈ FDComod.weightSpace (ψ.comp π) M n := by
  have h : (ψ.comp π).toCoalgHom.toLinearMap.lTensor M (M.coact v) =
      ψ.toCoalgHom.toLinearMap.lTensor M (π.toCoalgHom.toLinearMap.lTensor M (M.coact v)) :=
    LinearMap.lTensor_comp_apply ..
  exact (FDComod.mem_weightSpace (M := M.restrict π.toCoalgHom)).trans
    ((Eq.congr_left h).symm.trans FDComod.mem_weightSpace.symm)

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

/-- **The covectors that kill the Lie algebra of the attractor have positive weights.** -/
theorem weightsGE_one_eq_top [Algebra.FiniteType k H] [CharZero k] [Module.Free ℤ X]
    {N : FDComod k (ParabolicFunctions φ l)} {i : N ⟶ (coadjointComodule k H).restrict
      (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)).toCoalgHom}
    (hi : Function.Injective (FDComod.Hom.toLinearMap i))
    (h : ∀ y, ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
      (show Module.Dual k (PointDerivation k H) from FDComod.Hom.toLinearMap i y) ξ = 0) :
    weightsGE (parabolicCocharacter φ l) N 1 = ⊤ := by
  rw [← top_le_iff, ← FDComod.iSup_weightSpace (parabolicCocharacter φ l) N]
  refine iSup_le fun n y hy => ?_
  rcases le_or_gt 1 n with hn | hn
  · exact mem_weightsGE hn hy
  suffices h₀ : y = 0 from h₀ ▸ zero_mem _
  refine hi ?_
  rw [map_zero]
  let ν : Module.Dual k (PointDerivation k H) := FDComod.Hom.toLinearMap i y
  have hν : ν ∈ FDComod.weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)
      (adjointComodule k H).dual n := by
    rw [show (AddMonoidAlgebra.mapDomainBialgHom k l).comp φ = (parabolicCocharacter φ l).comp
      (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)) from rfl]
    exact (mem_weightSpace_restrict _ _).1 (FDComod.map_mem_weightSpace _ i hy)
  refine LinearMap.ext fun ξ => ?_
  change ν ξ = 0
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_torusWeight φ ξ
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun χ _ => ?_
  rcases le_or_gt 0 (l χ) with hχ | hχ
  · refine h y _ ((mem_idealLie_attractorIdeal _ l).2 fun x hx a ha =>
      toForm_eq_zero_of_weight (hf χ) ?_ ha)
    rintro rfl
    omega
  · exact dual_apply_eq_zero_of_weight hν
      (mem_weightSpace_comp (mem_weightSpace_adjointComodule_iff.2 (hf χ))) (by omega)

/-- **Sections of positive weight have trace zero** after natural maps with coefficients. -/
theorem coefficientTrace_eq_zero_of_weights {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]
    {W : FDComod.{u, u} k (ParabolicFunctions φ l) ⥤ C} [W.Monoidal] [W.PreservesZeroMorphisms]
    {L : C} (x : W ⟶ W ⋙ tensorRight L) {N V : FDComod k (ParabolicFunctions φ l)}
    (hN : weightsGE (parabolicCocharacter φ l) N 1 = ⊤) (s : 𝟙_ C ⟶ W.obj N) (t : N ⊗ V ⟶ V)
    (Y : C) [ExactPairing (W.obj V) Y] : coefficientTrace Y (sectionMap s t ≫ x.app V) = 0 := by
  obtain ⟨a, b, ha, hb⟩ := exists_weightsGE_eq (parabolicCocharacter φ l) V
  refine coefficientTrace_sectionMap_eq_zero x s t
    (F := fun i => weightsGE (parabolicCocharacter φ l) V (a + i)) (n := (b - a).toNat)
    (fun _ f _ hv => act_mem_weightsGE f hv)
    (fun i j h => weightsGE_antitone (by gcongr)) (by simpa using ha)
    (le_bot_iff.1 (hb ▸ weightsGE_antitone (by omega))) (fun i y v hv => ?_) Y
  have h := apply_tmul_mem_weightsGE t (p := 1) (hN ▸ Submodule.mem_top : y ∈ _) hv
  rwa [show 1 + (a + i) = a + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h

end MainEquivalence

end
