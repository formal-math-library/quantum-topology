/-
Braid relations of Lusztig's operators on finite-dimensional type 1 modules.
-/
import Canon.Lemmas.QuantumGroup.LusztigOperator
import Canon.Lemmas.QuantumGroup.QuantumWeyl.BraidRelation
import Canon.Lemmas.QuantumGroup.RepFd.Integrality
import Canon.Lemmas.QuantumGroup.Reducibility.RankOne
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Lusztig's operators on finite-dimensional weight modules

Let `M` be a finite-dimensional module over `U_q(𝔤)`, the sum of its weight spaces, at a
parameter `q` transcendental over `ℚ`.  The projections onto the weights of one index make `M`
a module over quantum `sl₂` with finitely many weights (`Uq.exists_isSl2WeightModule`).  Hence
both `T_i = T''_{i,1}` (`Uq.lusztigT`) and `T''_{i,-1}`, which is `T''_{i,1}` of `M` read at the
parameter `q⁻¹` with `K_μ` acting as `K_(-μ)`, are invertible and satisfy the braid relations
(`Uq.lusztigT_alternating`, `Uq.braidElt_inv_alternating`).
-/

namespace QuantumGroup

/-- A transcendental element of a field of characteristic zero is the value at `q` of a ring
homomorphism out of `ℚ(q)`. -/
theorem exists_ringHom_map_X {k : Type*} [Field k] [Algebra ℚ k] {x : k}
    (hx : Transcendental ℚ x) : ∃ σ : RatFunc ℚ →+* k, σ RatFunc.X = x := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℚ) x) :=
    transcendental_iff_injective.mp hx
  refine ⟨IsFractionRing.lift (A := Polynomial ℚ) (K := RatFunc ℚ)
    (g := (Polynomial.aeval (R := ℚ) x).toRingHom) hinj, ?_⟩
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X x

/-- The inverse of a transcendental element of a field is the value at `q` of a ring
homomorphism out of `ℚ(q)`. -/
theorem exists_ringHom_map_X_inv {k : Type*} [Field k] [Algebra ℚ k] {q : kˣ}
    (hq : Transcendental ℚ (q : k)) : ∃ σ : RatFunc ℚ →+* k, σ RatFunc.X = (q⁻¹ : kˣ) := by
  rw [Units.val_inv_eq_inv_val]
  exact exists_ringHom_map_X fun h => hq (IsAlgebraic.inv_iff.mp h)

namespace Uq

open Finsupp

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- On the root lattice datum the sum of simple roots is the identity. -/
theorem rootSum_rootLattice_apply (μ : I →₀ ℤ) : rootSum (RootDatum.rootLattice C) μ = μ := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb]
  | single i m =>
    rw [← smul_single_one i m, map_zsmul]
    exact congrArg (m • ·) (rootSum_root _ i)

section

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) [FiniteDimensional k M]

include hq

/-- On a finite-dimensional module every `E_i` is nilpotent. -/
theorem exists_E_pow_smul_eq_zero_of_finiteDimensional (i : I) (x : M) :
    ∃ N : ℕ, E k q (RootDatum.rootLattice C) i ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := (isQuantumSl2Triple q (RootDatum.rootLattice C) M i).isNilpotent_E
    (pow_ne_one_of_not_root (C := C) hq i)
  refine ⟨N, ?_⟩
  rw [← toEnd_apply, toEnd_pow, hN, LinearMap.zero_apply]

/-- On a finite-dimensional module every `F_i` is nilpotent. -/
theorem exists_F_pow_smul_eq_zero_of_finiteDimensional (i : I) (x : M) :
    ∃ N : ℕ, F k q (RootDatum.rootLattice C) i ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := (isQuantumSl2Triple q (RootDatum.rootLattice C) M i).isNilpotent_F
    (pow_ne_one_of_not_root (C := C) hq i)
  refine ⟨N, ?_⟩
  rw [← toEnd_apply, toEnd_pow, hN, LinearMap.zero_apply]

/-- A finite-dimensional module that is the sum of its weight spaces is, for each index `i`, a
module with finitely many weights over quantum `sl₂` at `q_i`, with weight projections `P n`
that fix the vectors on which `K_i` is `q_i ^ n`. -/
theorem exists_isSl2WeightModule
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) :
    ∃ P : ℤ → Module.End k M, IsSl2WeightModule (q ^ C.d i)
      (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i 1)))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i (-1)))) P := by
  classical
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  let ψ : ℤ → ℤ → M →ₗ[k] M := fun n m => if m = n then LinearMap.id else 0
  let P : ℤ → Module.End k M := fun n =>
    weightwise q (RootDatum.rootLattice C) M fun wt =>
      ψ n (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ))
  have hP : ∀ {n m : ℤ} {x : M}, K k q (RootDatum.rootLattice C) (single i 1) • x =
      (((q ^ C.d i) ^ m : kˣ) : k) • x → P n x = if m = n then x else 0 := by
    intro n m x hx
    change weightwise q _ M (fun wt => ψ n (wt _ / (C.d i : ℤ))) x = _
    rw [weightwise_apply_of_K_root_smul hq hsup i (ψ n) hx]
    change (if m = n then LinearMap.id else 0 : M →ₗ[k] M) x = _
    split_ifs <;> rfl
  have key : ∀ {A B : Module.End k M}, (∀ (m : ℤ) (x : M),
      K k q (RootDatum.rootLattice C) (single i 1) • x = (((q ^ C.d i) ^ m : kˣ) : k) • x →
      A x = B x) → A = B := by
    intro A B h
    refine LinearMap.ext fun x => ?_
    refine Submodule.iSup_induction _ (motive := fun x => A x = B x)
      (hsup ▸ Submodule.mem_top : x ∈ _) (fun wt y hy => ?_) (by simp)
      (fun y z hy hz => by rw [map_add, map_add, hy, hz])
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero, map_zero]
    obtain ⟨m, hm⟩ := dvd_weight_root (zpow_ne_one_of_pow_ne_one hq) i hE hF hy hy0
    refine h m y ?_
    change K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • y = _
    rw [hy _, hm, zpow_mul, zpow_natCast]
  have hfin : {wt : (I →₀ ℤ) →+ ℤ | weightSpace q (RootDatum.rootLattice C) M wt ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  have hPfin : {n | P n ≠ 0}.Finite := by
    refine (hfin.image fun wt => wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)).subset
      fun n hn => ?_
    by_contra hcon
    refine hn (LinearMap.ext fun x => ?_)
    refine Submodule.iSup_induction _ (motive := fun x => P n x = (0 : Module.End k M) x)
      (hsup ▸ Submodule.mem_top : x ∈ _) (fun wt y hy => ?_) (by simp)
      (fun y z hy hz => by rw [map_add, map_add, hy, hz])
    change weightwise q _ M _ y = _
    rw [weightwise_apply_of_mem (iSupIndep_weightSpace hq) hsup _ hy, LinearMap.zero_apply]
    change (if _ = n then LinearMap.id else 0 : M →ₗ[k] M) y = 0
    split_ifs with h1
    · by_contra hy0
      exact hcon ⟨wt, fun h2 => hy0 (by rw [h2, Submodule.mem_bot] at hy; exact hy), h1⟩
    · rfl
  refine ⟨P, ?_⟩
  have hv : (((q ^ C.d i : kˣ)) : k) ≠ 0 := (q ^ C.d i).ne_zero
  have ht := isQuantumSl2Triple q (RootDatum.rootLattice C) M i
  refine ⟨pow_ne_one_of_not_root (C := C) hq i, ?_, ?_, ?_, ?_, ?_, fun m n => key fun a x hx => ?_,
    hPfin, ?_, fun n => key fun a x hx => ?_⟩
  · rw [← map_mul, K_mul_K, ← single_add, add_neg_cancel, single_zero, K_zero, map_one]
  · rw [← map_mul, K_mul_K, ← single_add, neg_add_cancel, single_zero, K_zero, map_one]
  · rw [← map_mul, K_single_mul_E i i 1, one_mul, C.cartan_diag, map_smul, map_mul,
      Units.val_zpow_eq_zpow_val]
  · rw [← map_mul, K_single_mul_F i i 1, one_mul, C.cartan_diag, map_smul, map_mul,
      Units.val_zpow_eq_zpow_val]
  · rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, map_sub,
      Units.val_inv_eq_inv_val, single_neg]
    rfl
  · rw [Module.End.mul_apply, hP hx]
    by_cases h1 : a = n
    · rw [if_pos h1, hP hx]
      by_cases h2 : m = n
      · rw [if_pos h2, if_pos (h1.trans h2.symm), hP hx, if_pos h1]
      · rw [if_neg h2, if_neg fun h3 => h2 (h3.symm.trans h1), LinearMap.zero_apply]
    · rw [if_neg h1, map_zero]
      by_cases h2 : m = n
      · rw [if_pos h2, hP hx, if_neg h1]
      · rw [if_neg h2, LinearMap.zero_apply]
  · refine key fun a x hx => ?_
    rw [finsum_eq_sum _ hPfin, LinearMap.sum_apply, Module.End.one_apply]
    simp only [hP hx]
    rw [Finset.sum_ite_eq]
    split_ifs with h1
    · rfl
    · have h3 : P a = 0 := by
        by_contra h4
        exact h1 (hPfin.mem_toFinset.mpr h4)
      have h2 := hP (n := a) hx
      rw [h3, if_pos rfl, LinearMap.zero_apply] at h2
      exact h2
  · rw [Module.End.mul_apply, LinearMap.smul_apply, hP hx]
    split_ifs with h1
    · change K k q (RootDatum.rootLattice C) (single i 1) • x = _
      rw [hx, h1, Units.val_zpow_eq_zpow_val]
    · rw [map_zero, smul_zero]

/-- `T_i` of a finite-dimensional weight module is the braid element of the quantum `sl₂` of
`i`. -/
theorem lusztigT_eq_braidElt
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    {P : ℤ → Module.End k M} (hP : IsSl2WeightModule (q ^ C.d i)
      (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i 1)))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i (-1)))) P) :
    lusztigT q (RootDatum.rootLattice C) M i = braidElt (q ^ C.d i)
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i)))
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))) P := by
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  refine hP.ext_string fun N η hη hEη j hj => ?_
  have hη' : K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • η =
      (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η := by
    rw [Units.val_zpow_eq_zpow_val]
    exact hη
  rw [hP.braidElt_apply_string hη hEη hj, ← map_dividedPower, ← map_dividedPower,
    Algebra.lsmul_coe, Algebra.lsmul_coe]
  beta_reduce
  rw [lusztigT_dividedPower_smul hq hsup i hE hF hj hEη hη', Units.val_zpow_eq_zpow_val]

end

variable [Fintype I] [DecidableEq I] [Algebra ℚ k]

/-- On a finite-dimensional weight module at a transcendental parameter every `T_i` is
invertible and the `T_i` satisfy the braid relations. -/
theorem lusztigT_alternating [FiniteDimensional k M] (hC : C.IsFiniteType)
    (hq : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) :
    (∀ i, IsUnit (lusztigT q (RootDatum.rootLattice C) M i)) ∧ ∀ i j, i ≠ j →
      let T := lusztigT q (RootDatum.rootLattice C) M
      (C.cartan i j * C.cartan j i = 0 → T i * T j = T j * T i) ∧
        (C.cartan i j * C.cartan j i = 1 → T i * T j * T i = T j * T i * T j) ∧
        (C.cartan i j * C.cartan j i = 2 → T i * T j * T i * T j = T j * T i * T j * T i) ∧
        (C.cartan i j * C.cartan j i = 3 →
          T i * T j * T i * T j * T i * T j = T j * T i * T j * T i * T j * T i) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X hq
  have hq' := pow_ne_one_of_map_X hσ
  choose P hP using exists_isSl2WeightModule (C := C) (M := M) hq' hsup
  have hT := fun i => lusztigT_eq_braidElt hq' hsup i (hP i)
  exact ⟨fun i => isUnit_braidElt hP hT i,
    fun i j hij => prod_map_braidElt_alternating hP hT hC hσ hij⟩

/-- On a finite-dimensional weight module at a transcendental parameter the operators
`T''_{i,-1}`, the braid elements at `q_i⁻¹` with the same `E_i`, `F_i` and weights, are
invertible and satisfy the braid relations. -/
theorem braidElt_inv_alternating (hC : C.IsFiniteType) (hq : Transcendental ℚ (q : k))
    {P : I → ℤ → Module.End k M} (hP : ∀ i, IsSl2WeightModule (q ^ C.d i)
      (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i 1)))
      (Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (single i (-1)))) (P i))
    {T : I → Module.End k M} (hT : ∀ i, T i = braidElt (q ^ C.d i)⁻¹
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i)))
      (dividedPowerB (q ^ C.d i) (Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i)))
      (P i)) :
    (∀ i, IsUnit (T i)) ∧ ∀ i j, i ≠ j →
      (C.cartan i j * C.cartan j i = 0 → T i * T j = T j * T i) ∧
        (C.cartan i j * C.cartan j i = 1 → T i * T j * T i = T j * T i * T j) ∧
        (C.cartan i j * C.cartan j i = 2 → T i * T j * T i * T j = T j * T i * T j * T i) ∧
        (C.cartan i j * C.cartan j i = 3 →
          T i * T j * T i * T j * T i * T j = T j * T i * T j * T i * T j * T i) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X_inv hq
  let ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M :=
    (Algebra.lsmul k k M).comp (ofRootLatticeInv q (RootDatum.rootLattice C))
  have hρK : ∀ μ, ρ (K k q⁻¹ (RootDatum.rootLattice C) μ) =
      Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (-μ)) := by
    intro μ
    rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply]
  have hρP : ∀ i, IsSl2WeightModule ((q⁻¹) ^ C.d i)
      (ρ (E k q⁻¹ (RootDatum.rootLattice C) i)) (ρ (F k q⁻¹ (RootDatum.rootLattice C) i))
      (ρ (K k q⁻¹ (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q⁻¹ (RootDatum.rootLattice C) (single i (-1)))) (P i) := by
    intro i
    rw [hρK, hρK, AlgHom.comp_apply, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F,
      inv_pow, ← single_neg, ← single_neg, neg_neg]
    exact (hP i).inv
  have hρT : ∀ i, T i = braidElt ((q⁻¹) ^ C.d i)
      (dividedPowerB ((q⁻¹) ^ C.d i) (ρ (E k q⁻¹ (RootDatum.rootLattice C) i)))
      (dividedPowerB ((q⁻¹) ^ C.d i) (ρ (F k q⁻¹ (RootDatum.rootLattice C) i))) (P i) := by
    intro i
    rw [hT, AlgHom.comp_apply, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F, inv_pow]
    congr 1 <;> exact funext fun n => (dividedPower_inv _ _ n).symm
  exact ⟨fun i => isUnit_braidElt hρP hρT i,
    fun i j hij => prod_map_braidElt_alternating hρP hρT hC hσ hij⟩

end Uq

end QuantumGroup
