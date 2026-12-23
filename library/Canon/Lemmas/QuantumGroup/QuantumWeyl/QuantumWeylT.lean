/-
Lusztig's operator `T''_{i,-1}` as a braid element.
-/
import Canon.QuantumGroup.QuantumWeylGroup
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule

/-!
# The quantum Weyl group operators as braid elements

On a finite-dimensional module that is the sum of its weight spaces the operator
`Uq.quantumWeylT q R M i` is Lusztig's braid element at the parameter `q_i⁻¹`, with the same
`E_i`, `F_i` and weights (`Uq.quantumWeylT_eq_braidElt`); at a parameter transcendental over `ℚ`
it maps the weight `μ` to `s_i μ` (`Uq.quantumWeylT_mem_weightSpace`), is invertible and
satisfies the braid relations (`Uq.quantumWeylT_alternating`).
-/

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- `T''_{i,-1}` of a finite-dimensional weight module is the braid element at `q_i⁻¹`. -/
theorem quantumWeylT_eq_braidElt (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    {P : ℤ → Module.End k M} (hP : IsSl2WeightModule (q ^ C.d i)
      (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i 1)))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i (-1)))) P) :
    quantumWeylT q (RootDatum.rootLattice C) M i = braidElt (q ^ C.d i)⁻¹
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i)))
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))) P := by
  classical
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hu : ∀ n m, qBinomial (q ^ C.d i)⁻¹ n m = qBinomial (q ^ C.d i) n m :=
    fun n m => qBinomial_inv _ n m
  obtain ⟨B, hEB, hFB⟩ := hP.exists_dividedPower_eq_zero
  refine hP.ext_string fun N η hη hEη j hj => ?_
  have hPj : ∀ (j : ℕ) (m : ℤ), P m (dividedPowerB (q ^ C.d i)
      (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i)) j η) =
      if m = (N : ℤ) - 2 * j then dividedPowerB (q ^ C.d i)
        (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i)) j η else 0 := by
    intro j m
    rw [hP.proj_apply (apply_dividedPower_apply_of_mul_eq_smul_mul hP.K_mul_F hη j) m]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> omega
  have hη' : toEnd q (RootDatum.rootLattice C) M (K k q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := hη
  have hKj : K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
      dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i)) j η =
      (((q ^ C.d i) ^ ((N : ℤ) - 2 * j) : kˣ) : k) •
        dividedPowerB (q ^ C.d i)
          (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i)) j η := by
    rw [← map_dividedPower, Algebra.lsmul_coe]
    beta_reduce
    refine K_root_smul_dividedPower_F_smul i ?_ j
    rw [Units.val_zpow_eq_zpow_val]
    exact hη
  rw [braidElt_apply_dividedPower_apply_primitive hP.not_root hP.K_mul_K' hP.K'_mul_K hP.K_mul_E
    hP.K_mul_F hP.E_mul_F hu hEB hFB hη hEη hPj hj]
  rw [quantumWeylT, dif_pos ⟨hE, hF⟩, weightwise_apply_of_K_root_smul hq hsup i
    (fun n => (isLinearMap_braidSum (q ^ C.d i)⁻¹ (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) n).mk' _) hKj]
  exact braidSum_apply_dividedPower_apply_primitive hP.not_root
    (isQuantumSl2Triple q (RootDatum.rootLattice C) M i).K_mul_K'
    (isQuantumSl2Triple q (RootDatum.rootLattice C) M i).K'_mul_K
    (toEnd_K_root_mul_E q _ M i) (toEnd_K_root_mul_F q _ M i) (toEnd_E_mul_F_sub q _ M i)
    hu hη' hEη hj

variable [Fintype I] [DecidableEq I]

/-- `T''_{i,-1}` maps the vectors of weight `μ` to vectors of weight `s_i μ`. -/
theorem quantumWeylT_mem_weightSpace (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    {μ : (I →₀ ℤ) →+ ℤ} {v : M} (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M μ) :
    quantumWeylT q (RootDatum.rootLattice C) M i v ∈
      weightSpace q (RootDatum.rootLattice C) M (μ.comp (C.rootLatticeReflection i)) := by
  obtain ⟨P, hP⟩ := exists_isSl2WeightModule (C := C) (M := M) hq hsup i
  have hq' : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 := fun n hn h =>
    hq n hn (by rwa [inv_pow, inv_eq_one] at h)
  let ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M :=
    (Algebra.lsmul k k M).comp (ofRootLatticeInv q (RootDatum.rootLattice C))
  have hρK : ∀ ν, ρ (K k q⁻¹ (RootDatum.rootLattice C) ν) =
      Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (-ν)) := by
    intro ν
    rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply]
  have hρP : IsSl2WeightModule ((q⁻¹) ^ C.d i)
      (ρ (E k q⁻¹ (RootDatum.rootLattice C) i)) (ρ (F k q⁻¹ (RootDatum.rootLattice C) i))
      (ρ (K k q⁻¹ (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q⁻¹ (RootDatum.rootLattice C) (single i (-1)))) P := by
    rw [hρK, hρK, AlgHom.comp_apply, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F,
      inv_pow, ← single_neg, ← single_neg, neg_neg]
    exact hP.inv
  intro ν
  have h1 := LinearMap.congr_fun (braidElt_mul_map_eq_map_braid hC hq' i
    (P := fun _ => P) hρP (K k q⁻¹ (RootDatum.rootLattice C)
      (-C.rootLatticeReflection i ν))) v
  rw [braid_K, hρK, hρK, neg_neg, map_neg, neg_neg, Module.End.mul_apply, Module.End.mul_apply,
    AlgHom.comp_apply, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F] at h1
  have h2 : C.rootLatticeReflection i (C.rootLatticeReflection i ν) = ν :=
    DFunLike.congr_fun (C.rootLatticeReflection_comp_self i) ν
  rw [h2, inv_pow] at h1
  have hT : braidElt (q ^ C.d i)⁻¹
      (dividedPowerB (q ^ C.d i)⁻¹ (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i)))
      (dividedPowerB (q ^ C.d i)⁻¹ (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))) P =
      quantumWeylT q (RootDatum.rootLattice C) M i := by
    rw [quantumWeylT_eq_braidElt hq hsup i hP]
    congr 1 <;> exact funext fun n => dividedPower_inv _ _ n
  rw [hT] at h1
  change K k q (RootDatum.rootLattice C) ν • quantumWeylT q (RootDatum.rootLattice C) M i v = _
  refine h1.symm.trans ?_
  rw [Algebra.lsmul_coe]
  beta_reduce
  rw [hv _, map_smul]
  rfl

/-- At a parameter transcendental over `ℚ` the operators `T''_{i,-1}` of a finite-dimensional
weight module are invertible and satisfy the braid relations. -/
theorem quantumWeylT_alternating [Algebra ℚ k] (hC : C.IsFiniteType)
    (hq : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) :
    (∀ i, IsUnit (quantumWeylT q (RootDatum.rootLattice C) M i)) ∧ ∀ i j, i ≠ j →
      let T := quantumWeylT q (RootDatum.rootLattice C) M
      (C.cartan i j * C.cartan j i = 0 → T i * T j = T j * T i) ∧
        (C.cartan i j * C.cartan j i = 1 → T i * T j * T i = T j * T i * T j) ∧
        (C.cartan i j * C.cartan j i = 2 → T i * T j * T i * T j = T j * T i * T j * T i) ∧
        (C.cartan i j * C.cartan j i = 3 →
          T i * T j * T i * T j * T i * T j = T j * T i * T j * T i * T j * T i) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X hq
  have hq' := pow_ne_one_of_map_X hσ
  choose P hP using exists_isSl2WeightModule (C := C) (M := M) hq' hsup
  exact braidElt_inv_alternating hC hq hP fun i => quantumWeylT_eq_braidElt hq' hsup i (hP i)

end Uq

end QuantumGroup
