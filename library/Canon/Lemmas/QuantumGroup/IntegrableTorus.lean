/-
`V(λ)` over the quantum group of any lattice datum: the torus.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.Loop.Simple

/-!
# `V(λ)` over the quantum group of a lattice datum: strings, torus, uniqueness

The space `QuantumGroup.IntegrableModule.Carrier C n` of the integrable module `V(λ)` is a module
over the quantum group `QuantumGroup.Uq` of every lattice datum `R` with a weight
`wt : μ ↦ (μ | λ)` such that `wt (α_i) = d_i n_i` (`QuantumGroup.IntegrableModule.uqModule`).
This file collects what the torus `K_μ`, `μ` in the lattice of `R`, does on it, in the language
of the module structure: the string through the highest weight vector, the eigenvalues of the
`K_μ`, the vectors killed by every `E_i`, and two forms of uniqueness, for every `R`: the weight
`wt` is determined by the module, and in finite type the module is the simple quotient of the
Verma module of `wt`, and every simple module with a highest weight vector of weight `wt` is
isomorphic to it.

## Main results

* `QuantumGroup.LatticeDatum.separates_of_isFiniteType`: in finite type every lattice datum
  separates the positive combinations of the simple roots from `0`.
* `QuantumGroup.IntegrableModule.uqModule_F_pow_smul_vector_ne_zero_iff`,
  `uqModule_E_smul_F_pow_succ_smul_vector`: the string through `v_λ`.
* `QuantumGroup.IntegrableModule.uqModule_K_smul_of_mem_weightSpace`,
  `eq_zero_of_uqModule_K_smul_eq`: the eigenvalues of `K_μ`.
* `QuantumGroup.IntegrableModule.eq_smul_vector_of_uqModule_E_smul_eq_zero`: the vectors killed
  by every `E_i`.
* `QuantumGroup.IntegrableModule.wt_eq_of_intertwines`: a map between two of the modules that
  commutes with the `E_i` and the `K_μ` and does not kill `v_λ` forces the two weights to agree.
* `QuantumGroup.IntegrableModule.exists_eq_of_uqModule_weightSpace_ne_bot`,
  `uqModule_weightSpace_eq_of_isFiniteType`: the weights of `V(λ)` are the `λ - ν`, and in finite
  type the weight space of `λ - ν` is the degree part.
* `QuantumGroup.IntegrableModule.uqModule_nonempty_linearEquiv_of_eq`: equal numbers `n i` and
  equal weights give isomorphic modules.
* `QuantumGroup.IntegrableModule.uqModule_nonempty_equiv_simpleModule`,
  `uqModule_nonempty_equiv_of_isHighestWeightVector` and their forms `_of_separates`: for a
  lattice datum that separates, as every lattice datum does in finite type, `V(λ)` is the
  simple module of highest weight `wt`.
* `QuantumGroup.IntegrableModule.finrank_carrier_typeA_one`: the dimension in rank one.
-/

noncomputable section

namespace QuantumGroup

namespace LatticeDatum

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

/-- For a Cartan datum of finite type every lattice datum separates the weights of the nonempty
words: some root `R.root i` pairs to a nonzero number with the sum of the letters. -/
theorem separates_of_isFiniteType [Fintype I] (hC : C.IsFiniteType) (R : LatticeDatum C Λ) :
    R.Separates := by
  intro w hw
  have hν : (w : Multiset I) ≠ 0 := fun h => hw ((Multiset.coe_eq_zero w).mp h)
  obtain ⟨i, -, hi⟩ := Words.exists_pairM_pos hC hν
  refine ⟨R.root i, ?_⟩
  rw [Words.sum_pairing_root, Words.pair_eq_pairM]
  exact hi.ne'

end LatticeDatum

namespace IntegrableModule

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) {wt : Λ →+ ℤ}

/-! ### The string through the highest weight vector -/

/-- For every lattice datum the generator `F_i` of the quantum group acts on `V(λ)` as `θ_i`. -/
theorem uqModule_F_smul (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • x =
      LusztigAlgebraB.theta C i • x := by
  let _ := uqModule C n R hwt
  rw [uqModule_smul, rep_F, opF_apply]

/-- For every lattice datum the powers of the generator `F_i` act on `V(λ)` as the powers of
`θ_i`. -/
theorem uqModule_F_pow_smul (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) (k : ℕ)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k • x =
      LusztigAlgebraB.theta C i ^ k • x := by
  let _ := uqModule C n R hwt
  rw [uqModule_smul, map_pow, rep_F, opF_pow_apply]

/-- For every lattice datum the generator `E_i` of the quantum group acts on `V(λ)` by the
operator `E_i` of the space. -/
theorem uqModule_E_smul (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • x =
      opE C n i x := by
  let _ := uqModule C n R hwt
  rw [uqModule_smul, rep_E]

/-- For every lattice datum the generator `K_μ` of the quantum group acts on `V(λ)` by the
operator that multiplies the vectors of weight `λ - ν` by `q ^ ((μ | λ) - (μ | ν))`. -/
theorem uqModule_K_smul (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (μ : Λ)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ • x =
      opTorus C n R wt μ x := by
  let _ := uqModule C n R hwt
  rw [uqModule_smul, rep_K]

/-- The `i`-string through the highest weight vector has `n i + 1` members, for every lattice
datum: `F_i ^ k v_λ ≠ 0` exactly when `k ≤ n i`. -/
theorem uqModule_F_pow_smul_vector_ne_zero_iff (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (i : I) (k : ℕ) :
    letI := uqModule C n R hwt
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k •
      Carrier.vector C n ≠ 0 ↔ k ≤ n i := by
  let _ := uqModule C n R hwt
  rw [uqModule_F_pow_smul]
  refine ⟨fun h => ?_, fun h => theta_pow_smul_vector_ne_zero C n i h⟩
  by_contra hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_ge hk)
  refine h ?_
  have h2 : k = j + (n i + 1) := by omega
  rw [h2, pow_add, mul_smul, theta_pow_smul_vector, smul_zero]

/-- The string through the highest weight vector, for every lattice datum:
`E_i F_i ^ (k + 1) v_λ = [k + 1]_i [n i - k]_i F_i ^ k v_λ`, with the quantum integers at
`q_i = q ^ d_i`. -/
theorem uqModule_E_smul_F_pow_succ_smul_vector (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (i : I) (k : ℕ) :
    letI := uqModule C n R hwt
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ (k + 1) •
          Carrier.vector C n =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((k : ℤ) + 1) *
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n i : ℤ) - k)) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k •
          Carrier.vector C n := by
  let _ := uqModule C n R hwt
  have hF : ∀ m : ℕ, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
      i ^ m • Carrier.vector C n = (opF C n i ^ m) (Carrier.vector C n) := fun m => by
    rw [uqModule_smul, map_pow, rep_F]
  rw [uqModule_E_smul, hF, hF]
  exact RootForm.opE_opF_pow_succ_vector C n i k

/-! ### The eigenvalues of the torus -/

/-- For every lattice datum, `K_μ` multiplies the vectors `P • v_λ` with `P` of degree `ν` by
`q ^ ((μ | λ) - (μ | ν))`. -/
theorem uqModule_K_smul_of_mem_weightSpace (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (μ : Λ) {ν : I →₀ ℕ} {x : Carrier C n} (hx : x ∈ Carrier.weightSpace C n ν) :
    letI := uqModule C n R hwt
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ • x =
      (RatFunc.X : RatFunc ℚ) ^ (wt μ - ν.sum fun j k => (k : ℤ) * R.pairing j μ) • x := by
  let _ := uqModule C n R hwt
  rw [uqModule_K_smul, opTorus_of_mem C n R wt μ hx]
  rfl

/-- The members of the string through the highest weight vector are weight vectors of the whole
torus, for every lattice datum: `K_μ F_i ^ k v_λ = q ^ ((μ | λ) - k (μ | α_i)) F_i ^ k v_λ`. -/
theorem uqModule_K_smul_F_pow_smul_vector (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (μ : Λ) (i : I) (k : ℕ) :
    letI := uqModule C n R hwt
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k •
          Carrier.vector C n =
      (RatFunc.X : RatFunc ℚ) ^ (wt μ - (k : ℤ) * R.pairing i μ) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k •
          Carrier.vector C n := by
  let _ := uqModule C n R hwt
  have hmem : Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ k •
      Carrier.vector C n ∈ Carrier.weightSpace C n (Finsupp.single i k) := by
    rw [uqModule_F_pow_smul, weightSpace_single]
    exact Submodule.subset_span rfl
  rw [uqModule_K_smul_of_mem_weightSpace C n R hwt μ hmem,
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul])]

/-- The eigenvalues of the operator of `K_μ` on `V(λ)` are among the powers
`q ^ ((μ | λ) - (μ | ν))`: an eigenvector for another power of `q` is zero. -/
theorem eq_zero_of_opTorus_eq (wt : Λ →+ ℤ) (μ : Λ) (c : ℤ)
    (hc : ∀ ν, torusExp C R wt μ ν ≠ c) (x : Carrier C n)
    (hx : opTorus C n R wt μ x = (RatFunc.X : RatFunc ℚ) ^ c • x) : x = 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) •
      (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm x) =
      ((RatFunc.X : RatFunc ℚ) ^ c) • e.symm x := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply]
    exact hx
  have hd : ∀ ν, (e.symm x) ν = 0 := by
    intro ν
    have h3 := DFunLike.congr_fun h2 ν
    rw [DirectSum.lmap_apply] at h3
    have h4 : ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν -
        (RatFunc.X : RatFunc ℚ) ^ c) • (e.symm x) ν = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h3
    exact (smul_eq_zero.mp h4).resolve_left
      (sub_ne_zero.mpr fun h => hc ν (ratFunc_X_zpow_injective h))
  have h5 : e.symm x = 0 := DFinsupp.ext hd
  have h6 := congrArg e h5
  rwa [e.apply_symm_apply, map_zero] at h6

/-- For every lattice datum, a vector of `V(λ)` that `K_μ` multiplies by `q ^ c` is zero unless
`c = (μ | λ) - (μ | ν)` for some `ν`. -/
theorem eq_zero_of_uqModule_K_smul_eq (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (μ : Λ)
    (c : ℤ) (hc : ∀ ν : I →₀ ℕ, (wt μ - ν.sum fun j k => (k : ℤ) * R.pairing j μ) ≠ c)
    (x : Carrier C n)
    (hx : letI := uqModule C n R hwt
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ • x =
        (RatFunc.X : RatFunc ℚ) ^ c • x) : x = 0 := by
  let _ := uqModule C n R hwt
  rw [uqModule_K_smul] at hx
  exact eq_zero_of_opTorus_eq C n R wt μ c hc x hx

/-- Every weight of `V(λ)`, for every lattice datum, is `λ - ν` for a `ν` whose degree part is
not zero: if the weight space of an additive map `wt'` on the lattice is not zero, then
`wt' = μ ↦ (μ | λ) - (μ | ν)` for such a `ν`. -/
theorem exists_eq_of_uqModule_weightSpace_ne_bot (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (wt' : Λ →+ ℤ)
    (h : letI := uqModule C n R hwt
      haveI := uqModule_isScalarTower C n R hwt
      QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
        (Carrier C n) wt' ≠ ⊥) :
    ∃ ν : I →₀ ℕ, Carrier.weightSpace C n ν ≠ ⊥ ∧
      wt' = wt - ν.sum fun j k => (k : ℤ) • R.pairing j := by
  classical
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have hex : ∃ ν, (e.symm x) ν ≠ 0 := by
    by_contra hall
    have h5 : e.symm x = 0 := DFinsupp.ext fun ν => not_not.mp fun hν => hall ⟨ν, hν⟩
    have h6 := congrArg e h5
    rw [e.apply_symm_apply, map_zero] at h6
    exact hx0 h6
  obtain ⟨ν, hν⟩ := hex
  refine ⟨ν, fun hbot => hν ?_, AddMonoidHom.ext fun μ => ?_⟩
  · have h1 : ((e.symm x) ν : Carrier C n) ∈ (⊥ : Submodule (RatFunc ℚ) (Carrier C n)) :=
      hbot ▸ ((e.symm x) ν).2
    exact Subtype.ext ((Submodule.mem_bot _).mp h1)
  · have h1 := hx μ
    rw [uqModule_smul, rep_K, val_mk0_X_zpow] at h1
    have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) •
        (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm x) =
        ((RatFunc.X : RatFunc ℚ) ^ wt' μ) • e.symm x := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact h1
    have h3 := DFunLike.congr_fun h2 ν
    rw [DirectSum.lmap_apply] at h3
    have h4 : ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν -
        (RatFunc.X : RatFunc ℚ) ^ wt' μ) • (e.symm x) ν = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h3
    rw [sub_sum_pairing_apply]
    exact (ratFunc_X_zpow_injective
      (sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hν))).symm

/-- For a Cartan datum of finite type every lattice datum separates the weights `λ - ν` of
`V(λ)`: two different `ν` are told apart by some `K_μ`. -/
theorem exists_torusExp_ne_of_isFiniteType [Fintype I] (hC : C.IsFiniteType) (wt : Λ →+ ℤ)
    {ν ν' : I →₀ ℕ} (h : ν' ≠ ν) :
    ∃ μ, torusExp C R wt μ ν' ≠ torusExp C R wt μ ν := by
  classical
  let β : I → ℤ := fun i => (ν' i : ℤ) - ν i
  have hβ : β ≠ 0 := by
    intro h0
    refine h (Finsupp.ext fun i => ?_)
    have h1 := congrFun h0 i
    simp only [β, Pi.zero_apply, sub_eq_zero] at h1
    exact_mod_cast h1
  have hpos := hC β hβ
  refine ⟨∑ i, β i • R.root i, fun heq => hpos.ne' ?_⟩
  have hp : ∀ j, R.pairing j (∑ i, β i • R.root i) =
      ∑ i, β i * ((C.d i : ℤ) * C.cartan i j) := by
    intro j
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, R.pairing_root, smul_eq_mul]
  have hs : ∀ ν'' : I →₀ ℕ, (ν''.sum fun j k => (k : ℤ) *
      R.pairing j (∑ i, β i • R.root i)) =
      ∑ j, (ν'' j : ℤ) * ∑ i, β i * ((C.d i : ℤ) * C.cartan i j) := by
    intro ν''
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [hp]
  have h2 : ∑ j, β j * ∑ i, β i * ((C.d i : ℤ) * C.cartan i j) = 0 := by
    simp only [torusExp, hs] at heq
    have h3 : ∀ S : I → ℤ, ∑ j, β j * S j = ∑ j, (ν' j : ℤ) * S j - ∑ j, (ν j : ℤ) * S j := by
      intro S
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
    rw [h3]
    linarith
  rw [CartanDatum.rootNorm, CartanDatum.form, ← h2]
  simp only [CartanDatum.toWeight, Finset.sum_apply, Pi.smul_apply, CartanDatum.simpleRoot,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For a Cartan datum of finite type and every lattice datum, the weight space of the quantum
group on `V(λ)` for the weight `λ - ν` is the space of the vectors `P • v_λ` with `P` of degree
`ν`. -/
theorem uqModule_weightSpace_eq_of_isFiniteType [Fintype I] (hC : C.IsFiniteType)
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (ν : I →₀ ℕ) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
        (Carrier C n) (wt - ν.sum fun j k => (k : ℤ) • R.pairing j) =
      Carrier.weightSpace C n ν :=
  uq_weightSpace_eq C n R hwt ν fun _ hν' => exists_torusExp_ne_of_isFiniteType C R hC _ hν'

/-! ### Vectors killed by the `E_i`, and the weight of the module -/

/-- For every lattice datum, the vectors of `V(λ)` killed by every generator `E_i` of the quantum
group are the multiples of the highest weight vector. -/
theorem eq_smul_vector_of_uqModule_E_smul_eq_zero
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (x : Carrier C n)
    (h : letI := uqModule C n R hwt
      ∀ i, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • x = 0) :
    x = counit C n x • Carrier.vector C n := by
  let _ := uqModule C n R hwt
  refine RootForm.eq_counit_smul_vector_of_opE_eq_zero C n fun i => ?_
  have h1 := h i
  rwa [uqModule_E_smul] at h1

variable {n}

/-- The module `V(λ)` determines its weight: if a linear map from the space of `V(λ)`, with
weight `wt`, to the space of `V(λ')`, with weight `wt'`, commutes with the operators of the
`E_i` and of the `K_μ` and does not kill the highest weight vector, then `wt = wt'`. -/
theorem wt_eq_of_intertwines {n' : I → ℕ} {wt' : Λ →+ ℤ}
    (φ : Carrier C n →ₗ[RatFunc ℚ] Carrier C n')
    (hE : ∀ i x, φ (opE C n i x) = opE C n' i (φ x))
    (hK : ∀ μ x, φ (opTorus C n R wt μ x) = opTorus C n' R wt' μ (φ x))
    (hφ : φ (Carrier.vector C n) ≠ 0) : wt = wt' := by
  have h1 : φ (Carrier.vector C n) =
      counit C n' (φ (Carrier.vector C n)) • Carrier.vector C n' :=
    RootForm.eq_counit_smul_vector_of_opE_eq_zero C n' fun i => by
      rw [← hE, opE_vector, map_zero]
  refine AddMonoidHom.ext fun μ => ?_
  have h2 := hK μ (Carrier.vector C n)
  rw [opTorus_vector, map_smul] at h2
  have h3 : opTorus C n' R wt' μ (φ (Carrier.vector C n)) =
      (RatFunc.X : RatFunc ℚ) ^ wt' μ • φ (Carrier.vector C n) := by
    conv_lhs => rw [h1]
    rw [map_smul, opTorus_vector, smul_comm, ← h1]
  rw [h3] at h2
  have h4 : ((RatFunc.X : RatFunc ℚ) ^ wt μ - (RatFunc.X : RatFunc ℚ) ^ wt' μ) •
      φ (Carrier.vector C n) = 0 := by
    rw [sub_smul, h2, sub_self]
  exact ratFunc_X_zpow_injective
    (sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hφ))

/-- The module `V(λ)` depends only on the numbers `n i` and on the weight `wt`: for equal numbers
and equal weights the two module structures over the quantum group are isomorphic. -/
theorem uqModule_nonempty_linearEquiv_of_eq {n' : I → ℕ} {wt' : Λ →+ ℤ}
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (hwt' : ∀ i, wt' (R.root i) = (C.d i : ℤ) * n' i) (hn : n = n') (hw : wt = wt') :
    letI := uqModule C n R hwt
    letI := uqModule C n' R hwt'
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R] Carrier C n') := by
  subst hn hw
  let _ := uqModule C n R hwt
  exact ⟨LinearEquiv.refl _ _⟩

variable (n)

/-! ### Uniqueness of the simple module of highest weight `λ` -/

/-- For a lattice datum that separates the positive combinations of the simple roots from `0`,
`V(λ)` is isomorphic, as a module over the quantum group, to the simple quotient of the Verma
module of highest weight `wt`. -/
theorem uqModule_nonempty_equiv_simpleModule_of_separates (hR : R.Separates)
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R]
      SimpleModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R wt) := by
  classical
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  have _ := RootForm.isSimpleModule_uqModule C n R hwt
  exact QuantumGroup.nonempty_equiv_simpleModule
    (Uq.serreDatum_wt_ne_one mk0_X_pow_ne_one hR) (isHighestWeightVector_vector C n R hwt)

/-- For a lattice datum that separates the positive combinations of the simple roots from `0`,
`V(λ)` is the simple module of highest weight `wt` of the quantum group: every simple module
with a highest weight vector of weight `wt` is isomorphic to it. -/
theorem uqModule_nonempty_equiv_of_isHighestWeightVector_of_separates (hR : R.Separates)
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    [IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    {v : V}
    (hv : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V wt v) :
    letI := uqModule C n R hwt
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R] V) := by
  classical
  let _ := uqModule C n R hwt
  obtain ⟨e⟩ := uqModule_nonempty_equiv_simpleModule_of_separates C n R hR hwt
  obtain ⟨e'⟩ := QuantumGroup.nonempty_equiv_simpleModule
    (Uq.serreDatum_wt_ne_one mk0_X_pow_ne_one hR) hv
  exact ⟨e.trans e'.symm⟩

/-- For a Cartan datum of finite type and every lattice datum, `V(λ)` is isomorphic, as a module
over the quantum group, to the simple quotient of the Verma module of highest weight `wt`. -/
theorem uqModule_nonempty_equiv_simpleModule [Fintype I] (hC : C.IsFiniteType)
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R]
      SimpleModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R wt) :=
  uqModule_nonempty_equiv_simpleModule_of_separates C n R
    (LatticeDatum.separates_of_isFiniteType hC R) hwt

/-- For a Cartan datum of finite type and every lattice datum, `V(λ)` is the simple module of
highest weight `wt` of the quantum group: every simple module with a highest weight vector of
weight `wt` is isomorphic to it. -/
theorem uqModule_nonempty_equiv_of_isHighestWeightVector [Fintype I] (hC : C.IsFiniteType)
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    [IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) V]
    {v : V}
    (hv : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V wt v) :
    letI := uqModule C n R hwt
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R] V) :=
  uqModule_nonempty_equiv_of_isHighestWeightVector_of_separates C n R
    (LatticeDatum.separates_of_isFiniteType hC R) hwt hv

/-! ### Rank one, and a sum over a positive combination of roots -/

/-- In rank one, for quantum `sl₂`, the space of `V(λ)` with `⟨h, λ⟩ = n 0` has dimension
`n 0 + 1`. -/
theorem finrank_carrier_typeA_one (n : Fin 1 → ℕ) :
    Module.finrank (RatFunc ℚ) (Carrier (CartanDatum.typeA 1) n) = n 0 + 1 := by
  set C := CartanDatum.typeA 1
  have hind : iSupIndep fun k : Fin (n 0 + 1) =>
      Carrier.weightSpace C n (Finsupp.single 0 (k : ℕ)) :=
    (iSupIndep_weightSpace C n).comp fun a b hab => by
      have h1 := DFunLike.congr_fun hab 0
      simp only [Finsupp.single_eq_same] at h1
      exact Fin.ext h1
  have hli : LinearIndependent (RatFunc ℚ) fun k : Fin (n 0 + 1) =>
      LusztigAlgebraB.theta C 0 ^ (k : ℕ) • Carrier.vector C n := by
    refine hind.linearIndependent _ (fun k => ?_) fun k => ?_
    · exact (weightSpace_single C n 0 (k : ℕ)).ge (Submodule.subset_span rfl)
    · exact theta_pow_smul_vector_ne_zero C n 0 (Nat.lt_succ_iff.mp k.2)
  have hsp : ⊤ ≤ Submodule.span (RatFunc ℚ) (Set.range fun k : Fin (n 0 + 1) =>
      LusztigAlgebraB.theta C 0 ^ (k : ℕ) • Carrier.vector C n) := by
    rw [← iSup_weightSpace C n]
    refine iSup_le fun ν => ?_
    have hν : ν = Finsupp.single 0 (ν 0) :=
      Finsupp.ext fun j => by rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
    rw [hν]
    by_cases hk : ν 0 ≤ n 0
    · refine (weightSpace_single C n 0 (ν 0)).le.trans (Submodule.span_mono ?_)
      rintro _ rfl
      exact ⟨⟨ν 0, Nat.lt_succ_iff.mpr hk⟩, rfl⟩
    · exact (weightSpace_single_eq_bot C n (i := 0) (Nat.lt_of_not_ge hk)).le.trans bot_le
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- The value of an additive map to `ℤ` at `λ - ∑ ν_j r_j`. -/
theorem map_sub_sum_nsmul {P : Type*} [AddCommGroup P] (h : P →+ ℤ) (lam : P) (r : I → P)
    (ν : I →₀ ℕ) :
    h (lam - ν.sum fun j k => k • r j) = h lam - ν.sum fun j k => (k : ℤ) * h (r j) := by
  simp [Finsupp.sum, map_sub, map_sum]

end IntegrableModule

end QuantumGroup
