/-
Diagonalisable modules over the quantum group of `sl(2)` with `E ^ r = F ^ r = 0`, away from
the integral degrees.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple

/-!
# Operators satisfying the relations of `U_q sl(2)` at `q = exp (π i / r)`, in generic degree

Let `E`, `F`, `K`, `K'` be operators on a finite-dimensional complex space `V` that satisfy the
relations of `U_q sl(2)` at `q = exp (π i / r)`, with `E ^ r = F ^ r = 0`, such that `K` is
diagonalisable and none of its eigenvalues is a `2r`-th root of unity.  Then the space has a basis
`F ^ j b_i`, with `b_i` eigenvectors of `K` killed by `E` and `j < r`, on which the four operators
act by the matrices of the modules `V_γ`, `γ` not an integer.  In contrast to the unrolled
algebra no operator `H` is given: the logarithms `γ` are chosen on the vectors killed by `E`.

## Main results

* `QuantumGroup.SemiRestricted.exists_qPow_eq`: every non-zero number is a power of `q`.
* `QuantumGroup.SemiRestricted.E_apply_F_pow`: the action of `E` on `F ^ j v` for `E v = 0`.
* `QuantumGroup.SemiRestricted.exists_typical_decomposition`: the decomposition.
-/

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2

variable {r : ℕ}

/-- Every non-zero complex number is `q ^ x` for some complex exponent `x`. -/
theorem exists_qPow_eq (hr : r ≠ 0) {c : ℂ} (hc : c ≠ 0) : ∃ x : ℂ, CGP.qPow r x = c := by
  refine ⟨(r : ℂ) * Complex.log c / (Real.pi * Complex.I), ?_⟩
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [CGP.qPow_eq_exp]
  conv_rhs => rw [← Complex.exp_log hc]
  congr 1
  field_simp

/-- An integral power of `q` is a `2r`-th root of unity. -/
theorem qPow_intCast_pow_two_mul (hr : r ≠ 0) (a : ℤ) : CGP.qPow r a ^ (2 * r) = 1 := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [CGP.qPow_eq_exp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨a, ?_⟩
  push_cast
  field_simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {E F K K' : Module.End ℂ V}

/-- If `K T K⁻¹ = c T`, then `T` multiplies the eigenvalues of `K` by `c`. -/
theorem K_apply_of_conj {T : Module.End ℂ V} {c : ℂ} (hK' : K' * K = 1)
    (hT : K * T * K' = c • T) {a : ℂ} {v : V} (hv : K v = a • v) :
    K (T v) = (c * a) • T v := by
  have h1 : K * T = c • (T * K) := by
    have h := congrArg (· * K) hT
    simpa only [mul_assoc, hK', mul_one, smul_mul_assoc] using h
  have h2 := congrArg (fun f : Module.End ℂ V => f v) h1
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hv, map_smul, smul_smul] at h2
  exact h2

/-- `F ^ j` lowers a `K`-eigenvalue `q ^ lam` to `q ^ (lam - 2 j)`. -/
theorem K_apply_F_pow (hK' : K' * K = 1) (hF : K * F * K' = ((rootQ r : ℂ)⁻¹ ^ 2) • F)
    {lam : ℂ} {v : V} (hv : K v = CGP.qPow r lam • v) (j : ℕ) :
    K ((F ^ j) v) = CGP.qPow r (lam - 2 * j) • (F ^ j) v := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, K_apply_of_conj hK' hF ih]
    congr 1
    change (CGP.qPow r 1)⁻¹ ^ 2 * _ = _
    rw [← CGP.qPow_neg_eq_inv, ← CGP.QPow.natCast_mul, ← CGP.QPow.add]
    refine CGP.QPow.congr r ?_
    push_cast
    ring

/-- On a `K`-eigenvector of eigenvalue `q ^ x` the inverse of `K` acts as `q ^ (-x)`. -/
theorem K'_apply_of_eigen (hK' : K' * K = 1) {x : ℂ} {v : V} (hv : K v = CGP.qPow r x • v) :
    K' v = CGP.qPow r (-x) • v := by
  have h1 : K' (K v) = v := by rw [← Module.End.mul_apply, hK', Module.End.one_apply]
  rw [hv, map_smul] at h1
  calc K' v = CGP.qPow r (-x) • (CGP.qPow r x • K' v) := by
        rw [smul_smul, CGP.qPow_neg_mul_qPow, one_smul]
    _ = CGP.qPow r (-x) • v := by rw [h1]

/-- `E F ^ (j+1) v = c_(j+1) F ^ j v` for a vector `v` killed by `E` of `K`-eigenvalue
`q ^ lam`. -/
theorem E_apply_F_pow (hK' : K' * K = 1) (hF : K * F * K' = ((rootQ r : ℂ)⁻¹ ^ 2) • F)
    (hEF : E * F - F * E = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (K - K'))
    {lam : ℂ} {v : V} (hv : K v = CGP.qPow r lam • v) (hE : E v = 0) (j : ℕ) :
    E ((F ^ (j + 1)) v) = hwCoeff r lam (j + 1) • (F ^ j) v := by
  induction j with
  | zero =>
    have h := congrArg (fun f : Module.End ℂ V => f v) hEF
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hE, map_zero,
      sub_zero, hv, K'_apply_of_eigen hK' hv, ← sub_smul, smul_smul] at h
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply]
    rw [h]
    congr 1
    have h2 := hwCoeff_succ_sub r lam 0
    simpa [hwCoeff_zero] using h2.symm
  | succ j ih =>
    have hKj := K_apply_F_pow hK' hF hv (j + 1)
    have h := congrArg (fun f : Module.End ℂ V => f ((F ^ (j + 1)) v)) hEF
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ih, map_smul,
      hKj, K'_apply_of_eigen hK' hKj, ← sub_smul, smul_smul] at h
    rw [← Module.End.mul_apply F (F ^ j), ← pow_succ', sub_eq_iff_eq_add, ← add_smul] at h
    rw [pow_succ' F (j + 1), Module.End.mul_apply, h]
    congr 1
    rw [← hwCoeff_succ_sub r lam (j + 1)]
    ring

/-- A diagonalisable `K` restricts to a diagonalisable operator on the vectors killed by `E`. -/
theorem exists_basis_ker [FiniteDimensional ℂ V] (hK' : K' * K = 1)
    {c : ℂ} (hE : K * E * K' = c • E) (hdiag : ⨆ μ : ℂ, Module.End.eigenspace K μ = ⊤) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (LinearMap.ker E)) (a : Fin n → ℂ),
      ∀ i, K (b i : V) = a i • (b i : V) ∧ a i ≠ 0 := by
  have hc : ∀ x ∈ LinearMap.ker E, K x ∈ LinearMap.ker E := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h1 : c • E (K x) = 0 := by
      have h := congrArg (fun f : Module.End ℂ V => f (K x)) hE
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
      rw [← Module.End.mul_apply K' K, hK', Module.End.one_apply, hx, map_zero] at h
      exact h.symm
    rcases eq_or_ne c 0 with rfl | hc0
    · have h : E = 0 := by
        have h' := congrArg (fun f => K' * f * K) hE
        simpa only [mul_assoc, hK', mul_one, zero_smul, mul_zero, zero_mul, ← mul_assoc K' K,
          one_mul] using h'
      rw [h, LinearMap.zero_apply]
    · exact (smul_eq_zero.mp h1).resolve_left hc0
  have hT := Module.End.genEigenspace_restrict_eq_top hc (k := 1) hdiag
  obtain ⟨ι, _, B, wt, hB⟩ := Module.End.exists_basis_of_iSup_eigenspace _ hT
  refine ⟨Fintype.card ι, B.reindex (Fintype.equivFin ι),
    fun i => wt ((Fintype.equivFin ι).symm i), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  have h1 : K (B ((Fintype.equivFin ι).symm i) : V) =
      wt ((Fintype.equivFin ι).symm i) • (B ((Fintype.equivFin ι).symm i) : V) :=
    congrArg Subtype.val (hB ((Fintype.equivFin ι).symm i))
  refine ⟨h1, fun (h0 : wt ((Fintype.equivFin ι).symm i) = 0) => ?_⟩
  have h2 : K (B ((Fintype.equivFin ι).symm i) : V) = 0 := by
    have h3 := h1
    rw [h0, zero_smul] at h3
    exact h3
  have h3 := congrArg K' h2
  rw [← Module.End.mul_apply, hK', Module.End.one_apply, map_zero] at h3
  exact B.ne_zero _ (Subtype.ext h3)

/-- **Decomposition in generic degree.**  Operators `E`, `F`, `K`, `K'` on a finite-dimensional
space that satisfy the relations of `U_q sl(2)` at `q = exp (π i / r)` and `E ^ r = F ^ r = 0`,
with `K` diagonalisable and no eigenvalue of `K` a `2r`-th root of unity, are carried by a linear
isomorphism to the operators of a direct sum of modules `V_γ` with `γ` not an integer. -/
theorem exists_typical_decomposition [FiniteDimensional ℂ V] (hr : 0 < r)
    (hK' : K' * K = 1)
    (hKE : K * E * K' = ((rootQ r : ℂ) ^ 2) • E)
    (hKF : K * F * K' = ((rootQ r : ℂ)⁻¹ ^ 2) • F)
    (hEF : E * F - F * E = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (K - K'))
    (hEr : E ^ r = 0) (hFr : F ^ r = 0) (hdiag : ⨆ μ : ℂ, Module.End.eigenspace K μ = ⊤)
    (hgen : ∀ (a : ℂ) (v : V), v ≠ 0 → K v = a • v → a ^ (2 * r) ≠ 1) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (Φ : (Fin n → Fin r → ℂ) ≃ₗ[ℂ] V),
      (∀ i, ∀ a : ℤ, γ i ≠ a) ∧
      ∀ x : Fin n → Fin r → ℂ,
        E (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.E (x i)) ∧
        F (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.F (x i)) ∧
        K (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.K (x i)) ∧
        K' (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.Kinv (x i)) := by
  classical
  obtain ⟨n, b, a, hb⟩ := exists_basis_ker hK' hKE hdiag
  choose lam hlam using fun i => exists_qPow_eq (r := r) hr.ne' (hb i).2
  have hγ : ∀ i, ∀ z : ℤ, lam i - r + 1 ≠ z := by
    intro i z hz
    refine hgen (a i) _ (fun h0 => b.ne_zero i (Subtype.ext h0)) (hb i).1 ?_
    rw [← hlam i, show lam i = ((z + r - 1 : ℤ) : ℂ) by push_cast; linear_combination hz]
    exact qPow_intCast_pow_two_mul hr.ne' _
  set γ : Fin n → ℂ := fun i => lam i - r + 1 with hγdef
  have hb' : ∀ i, K (b i : V) = CGP.qPow r (γ i + r - 1) • (b i : V) := fun i => by
    rw [(hb i).1, ← hlam i]
    congr 2
    simp only [hγdef]
    ring
  have hbE : ∀ i, E (b i : V) = 0 := fun i => LinearMap.mem_ker.mp (b i).2
  -- the map
  let Φ : (Fin n → Fin r → ℂ) →ₗ[ℂ] V :=
    ∑ i, ∑ j, ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) j).comp
      (LinearMap.proj i)).smulRight ((F ^ (j : ℕ)) (b i : V))
  have hΦ : ∀ x, Φ x = ∑ i, ∑ j : Fin r, x i j • (F ^ (j : ℕ)) (b i : V) := fun x => by
    simp [Φ]
  have hsingle : ∀ (i : Fin n) (j : Fin r),
      Φ (Pi.single i (Pi.single j 1)) = (F ^ (j : ℕ)) (b i : V) := fun i j => by
    rw [hΦ, Finset.sum_eq_single i (fun i' _ hne => by simp [hne]) (by simp),
      Finset.sum_eq_single j (fun j' _ hne => by simp [hne]) (by simp)]
    simp
  -- an intertwining relation is checked on the basis
  have hint : ∀ (T : Module.End ℂ V) (g : UnrolledSl2 ℂ (rootQ r)),
      (∀ (i : Fin n) (j : Fin r), T ((F ^ (j : ℕ)) (b i : V)) =
        Φ (Pi.single i ((typicalModule r (γ i)).obj.ρ g (Pi.single j 1)))) →
      ∀ x, T (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ g (x i)) := by
    intro T g hT x
    have hrhs : (fun i => (typicalModule r (γ i)).obj.ρ g (x i)) =
        ∑ i, ∑ j, x i j • (Pi.single i ((typicalModule r (γ i)).obj.ρ g (Pi.single j 1)) :
          Fin n → Fin r → ℂ) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun i' _ hne => by simp [hne.symm]) (by simp)]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      conv_lhs => rw [pi_eq_sum_univ' (x i)]
      simp only [map_sum, map_smul]
    rw [hrhs, hΦ]
    simp only [map_sum, map_smul, hT]
  have hFint : ∀ x, F (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.F (x i)) := by
    refine hint F _ fun i j => ?_
    rw [← Module.End.mul_apply, ← pow_succ']
    by_cases hj : (j : ℕ) + 1 < r
    · rw [highestWeightRep_F_single _ hj, hsingle]
    · have hj' : (j : ℕ) + 1 = r := by omega
      rw [highestWeightRep_F_single_last _ hj', hj', hFr]
      simp
  have hKint : ∀ x, K (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.K (x i)) := by
    refine hint K _ fun i j => ?_
    rw [highestWeightRep_K_single, Pi.single_smul', map_smul, hsingle,
      K_apply_F_pow hK' hKF (hb' i)]
  have hK'int : ∀ x,
      K' (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.Kinv (x i)) := by
    intro x
    have h := hKint (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.Kinv (x i))
    simp only [← Module.End.mul_apply, ← map_mul, UnrolledSl2.K_mul_Kinv, map_one,
      Module.End.one_apply] at h
    rw [← h, ← Module.End.mul_apply, hK', Module.End.one_apply]
  have hEint : ∀ x, E (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ UnrolledSl2.E (x i)) := by
    refine hint E _ fun i j => ?_
    obtain ⟨_ | m, hm⟩ := j
    · rw [highestWeightRep_E_single_zero _ hr]
      simp [hbE i]
    · rw [highestWeightRep_E_single_succ _ hm, Pi.single_smul', map_smul, hsingle,
        E_apply_F_pow hK' hKF hEF (hb' i) (hbE i)]
  have hΦpowE : ∀ (m : ℕ) (x : Fin n → Fin r → ℂ),
      (E ^ m) (Φ x) = Φ (fun i => ((typicalModule r (γ i)).obj.ρ UnrolledSl2.E ^ m) (x i)) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hEint]
      simp only [← Module.End.mul_apply, ← pow_succ']
  have hc : ∀ i, ∀ j, 0 < j → j < r → hwCoeff r (γ i + r - 1) j ≠ 0 := fun i j hj hjr =>
    hwCoeff_typical_ne_zero (Or.inl (hγ i)) hj hjr
  -- on vectors killed by `E` the map is the basis of the kernel
  have hker : ∀ c : Fin n → ℂ, Φ (fun i => c i • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) =
      ((∑ i, c i • b i : LinearMap.ker E) : V) := by
    intro c
    rw [hΦ, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single ⟨0, hr⟩ (fun j _ hne => by simp [hne]) (by simp)]
    simp
  -- injectivity
  have hinj : ∀ (m : ℕ) (x : Fin n → Fin r → ℂ), Φ x = 0 →
      (∀ i, ((typicalModule r (γ i)).obj.ρ UnrolledSl2.E ^ m) (x i) = 0) → x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x _ hx
      funext i
      simpa using hx i
    | succ m ih =>
      intro x hx0 hx
      have hy : ∀ i, ((typicalModule r (γ i)).obj.ρ UnrolledSl2.E ^ m) (x i) =
          (((typicalModule r (γ i)).obj.ρ UnrolledSl2.E ^ m) (x i)) ⟨0, hr⟩ •
            (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := fun i =>
        highestWeightRep_eq_smul_single_of_E_apply _ (hc i) hr (by
          rw [← Module.End.mul_apply, ← pow_succ']
          exact hx i)
      have h0 := hΦpowE m x
      rw [hx0, map_zero, funext hy, hker] at h0
      have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent _ (Subtype.ext h0.symm)
      refine ih x hx0 fun i => ?_
      rw [hy i, h2 i, zero_smul]
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hinj r x hx fun i => by rw [(typicalModule r (γ i)).E_pow]; rfl
  -- surjectivity
  have hpow : ∀ (i : Fin n) (m : ℕ) (hm : m < r), ∃ c : ℂ, c ≠ 0 ∧
      ((typicalModule r (γ i)).obj.ρ UnrolledSl2.E ^ m) (Pi.single ⟨m, hm⟩ 1) =
        c • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
    intro i m
    induction m with
    | zero => exact fun hm => ⟨1, one_ne_zero, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc0, hcm⟩ := ih (Nat.lt_of_succ_lt hm)
      refine ⟨hwCoeff r (γ i + r - 1) (m + 1) * c, mul_ne_zero (hc i _ m.succ_pos hm) hc0, ?_⟩
      rw [pow_succ, Module.End.mul_apply, highestWeightRep_E_single_succ _ hm, map_smul, hcm,
        smul_smul]
  have hsurj : ∀ (m : ℕ), m ≤ r → ∀ v : V, (E ^ m) v = 0 → v ∈ LinearMap.range Φ := by
    intro m
    induction m with
    | zero =>
      intro _ v hv
      simp only [pow_zero, Module.End.one_apply] at hv
      rw [hv]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro hm v hv
      have hmem : (E ^ m) v ∈ LinearMap.ker E := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ']
        exact hv
      choose c hc0 hcm using fun i => hpow i m hm
      let d : Fin n → ℂ := fun i => b.repr ⟨_, hmem⟩ i / c i
      let u : Fin n → Fin r → ℂ := fun i => d i • (Pi.single ⟨m, hm⟩ 1 : Fin r → ℂ)
      have hu : (E ^ m) (Φ u) = (E ^ m) v := by
        rw [hΦpowE]
        simp only [u, map_smul, hcm, smul_smul]
        rw [hker]
        simp only [d, div_mul_cancel₀ _ (hc0 _), b.sum_repr]
      have h2 := ih (Nat.le_of_succ_le hm) (v - Φ u) (by rw [map_sub, hu, sub_self])
      simpa using Submodule.add_mem _ h2 (LinearMap.mem_range_self Φ u)
  have hΦsurj : Function.Surjective Φ := fun v => hsurj r le_rfl v (by rw [hEr]; rfl)
  exact ⟨n, γ, LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩, hγ,
    fun x => ⟨hEint x, hFint x, hKint x, hK'int x⟩⟩

end SemiRestricted

end QuantumGroup
