/-
`V(λ)` as a highest weight module of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableAction
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification

/-!
# `V(λ)` is a highest weight module

For lattice data `R` and a weight `wt : μ ↦ (μ | λ)` with `wt (α_i) = d_i n_i`, the space of
`V(λ)` with the action `QuantumGroup.IntegrableModule.rep` of the quantum group
`QuantumGroup.Uq` over `ℚ(q)` is a highest weight module of highest weight `λ`.

## Main results

* `QuantumGroup.IntegrableModule.isHighestWeightVector_vector`, `span_uq_vector`: `v_λ` is a
  highest weight vector of weight `λ` for the quantum group, and it generates `V(λ)`.
* `QuantumGroup.IntegrableModule.finiteDimensional`, `isSimpleModule`,
  `nonempty_equiv_simpleModule`: for a Cartan datum of finite type, `V(λ)` is finite-dimensional,
  simple, and isomorphic to the simple quotient `QuantumGroup.SimpleModule` of the Verma module
  of highest weight `λ`, over the root lattice datum.
-/

noncomputable section

namespace QuantumGroup

namespace IntegrableModule

open Triangular

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) {wt : Λ →+ ℤ}

section Module

/-- The generator `K_μ` multiplies the highest weight vector by `q ^ (μ | λ)`. -/
theorem opTorus_vector (μ : Λ) :
    opTorus C n R wt μ (Carrier.vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ wt μ) • Carrier.vector C n := by
  rw [opTorus_of_mem C n R wt μ (vector_mem_weightSpace C n)]
  simp [torusExp]

/-- The action of an element of the negative part `f` on `V(λ)` is the action of an element of
the quantum group. -/
theorem exists_rep_eq_actionHom (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (P : LusztigAlgebraB C) : ∃ u, rep C n R hwt u = actionHom C n P := by
  induction P using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => exact ⟨1, by rw [LusztigFree.word_nil, map_one, map_one, map_one]⟩
      | cons l w ih =>
        obtain ⟨u, hu⟩ := ih
        exact ⟨Uq.F _ _ R l * u, by
          rw [LusztigFree.word_cons, map_mul, map_mul, map_mul, hu, rep_F, LusztigAlgebraB.mk_ι,
            actionHom_theta]⟩
    | hadd a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨u', hu'⟩ := hb
      exact ⟨u + u', by rw [map_add, map_add, map_add, hu, hu']⟩
    | hsmul c a ha =>
      obtain ⟨u, hu⟩ := ha
      exact ⟨c • u, by rw [map_smul, map_smul, map_smul, hu]⟩

/-- The highest weight vector `v_λ` of `V(λ)` is a highest weight vector of weight `λ` for the
quantum group. -/
theorem isHighestWeightVector_vector (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
      (Carrier C n) wt (Carrier.vector C n) := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  refine ⟨vector_ne_zero C n, fun μ => ?_, fun i => ?_⟩
  · rw [uqModule_smul, rep_K, opTorus_vector, val_mk0_X_zpow]
  · rw [uqModule_smul, rep_E, opE_vector]

/-- The highest weight vector generates `V(λ)` over the quantum group. -/
theorem span_uq_vector (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    Submodule.span (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
      {Carrier.vector C n} = ⊤ := by
  let _ := uqModule C n R hwt
  rw [eq_top_iff]
  intro x _
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  obtain ⟨u, hu⟩ := exists_rep_eq_actionHom C n R hwt P
  rw [← actionHom_apply, ← hu, ← uqModule_smul]
  exact Submodule.smul_mem _ u (Submodule.subset_span rfl)

/-- The value at `μ` of the weight `λ - ν`, as an additive map of `μ`, is the exponent of `q` in
the action of `K_μ` on the vectors of weight `λ - ν`. -/
theorem sub_sum_pairing_apply (ν : I →₀ ℕ) (μ : Λ) :
    (wt - ν.sum fun j k => (k : ℤ) • R.pairing j) μ = torusExp C R wt μ ν := by
  simp [torusExp, Finsupp.sum]

/-- The vectors of `V(λ)` of weight `λ - ν` are weight vectors for the quantum group: they lie in
the weight space of the weight `μ ↦ (μ | λ) - (μ | ν)`. -/
theorem weightSpace_le_uq_weightSpace (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (ν : I →₀ ℕ) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    Carrier.weightSpace C n ν ≤
      QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
        (Carrier C n) (wt - ν.sum fun j k => (k : ℤ) • R.pairing j) := by
  let _ := uqModule C n R hwt
  intro x hx μ
  rw [uqModule_smul, rep_K, opTorus_of_mem C n R wt μ hx, val_mk0_X_zpow, sub_sum_pairing_apply]

/-- The weight space of the quantum group on `V(λ)` for the weight `λ - ν` is the space of the
vectors `P • v_λ` with `P` of degree `ν`, when the torus separates `λ - ν` from the other weights
`λ - ν'` of `V(λ)`. -/
theorem uq_weightSpace_eq (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (ν : I →₀ ℕ)
    (hsep : ∀ ν' : I →₀ ℕ, ν' ≠ ν → ∃ μ, torusExp C R wt μ ν' ≠ torusExp C R wt μ ν) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
        (Carrier C n) (wt - ν.sum fun j k => (k : ℤ) • R.pairing j) =
      Carrier.weightSpace C n ν := by
  classical
  let _ := uqModule C n R hwt
  refine le_antisymm ?_ (weightSpace_le_uq_weightSpace C n R hwt ν)
  intro x hx
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have hd : ∀ ν', ν' ≠ ν → (e.symm x) ν' = 0 := by
    intro ν' hν'
    obtain ⟨μ, hμ⟩ := hsep ν' hν'
    have h1 := hx μ
    rw [uqModule_smul, rep_K, val_mk0_X_zpow, sub_sum_pairing_apply] at h1
    have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) •
        (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm x) =
        ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) • e.symm x := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact h1
    have h3 := DFunLike.congr_fun h2 ν'
    rw [DirectSum.lmap_apply] at h3
    have h4 : ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν' -
        (RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) • (e.symm x) ν' = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h3
    exact (smul_eq_zero.mp h4).resolve_left
      (sub_ne_zero.mpr fun h => hμ (ratFunc_X_zpow_injective h))
  have h5 : e.symm x =
      DirectSum.lof (RatFunc ℚ) _ (fun ν => Carrier.weightSpace C n ν) ν ((e.symm x) ν) := by
    refine DFinsupp.ext fun ν' => ?_
    by_cases h : ν' = ν
    · subst h
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [hd ν' h, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h]
  have h6 : x = ((e.symm x) ν : Carrier C n) := by
    conv_lhs => rw [← e.apply_symm_apply x, h5]
    exact DirectSum.coeLinearMap_of (Carrier.weightSpace C n) ν _
  rw [h6]
  exact ((e.symm x) ν).2

end Module

section FiniteType

variable [Fintype I]

omit [Fintype I] in
/-- The weight `λ` with `⟨h_i, λ⟩ = n i` takes the value `d_i n_i` on the simple root `α_i` of
the root lattice datum. -/
theorem weight_root (i : I) :
    C.weight (fun i => (n i : ℤ)) ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * n i :=
  LatticeDatum.weight_rootLattice_root C _ i

/-- The parameter `q` of `ℚ(q)` is not a root of unity. -/
theorem mk0_X_pow_ne_one (m : ℕ) (hm : m ≠ 0) :
    Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m ≠ 1 := by
  intro h
  have h1 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  exact LusztigFree.X_pow_ne_one hm h1

/-- For a Cartan datum of finite type, `V(λ)` is finite-dimensional over `ℚ(q)`. -/
theorem finiteDimensional (hC : C.IsFiniteType) :
    FiniteDimensional (RatFunc ℚ) (Carrier C n) := by
  classical
  let _ := uqModule C n (RootDatum.rootLattice C) (weight_root C n)
  have _ := uqModule_isScalarTower C n (RootDatum.rootLattice C) (weight_root C n)
  have hv := isHighestWeightVector_vector C n (RootDatum.rootLattice C) (weight_root C n)
  have hspan := span_uq_vector C n (RootDatum.rootLattice C) (weight_root C n)
  refine Uq.finiteDimensional_of_nilF hC (mk0_X_pow_ne_one) (y := fun i => (n i : ℤ))
    (fun i => Int.natCast_nonneg _) hv.2.1 hv.2.2 hspan fun i => ?_
  refine Uq.nilF_eq_top_of_span hv.2.1 hv.2.2 hspan ⟨n i + 1, ?_⟩
  rw [uqModule_smul, map_pow, rep_F, opF_pow_apply, theta_pow_smul_vector]

/-- For a Cartan datum of finite type, `V(λ)` is a simple module over the quantum group of the
root lattice datum. -/
theorem isSimpleModule (hC : C.IsFiniteType) :
    letI := uqModule C n (RootDatum.rootLattice C) (weight_root C n)
    IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) (Carrier C n) := by
  classical
  let _ := uqModule C n (RootDatum.rootLattice C) (weight_root C n)
  have _ := uqModule_isScalarTower C n (RootDatum.rootLattice C) (weight_root C n)
  have _ := finiteDimensional C n hC
  have hv := isHighestWeightVector_vector C n (RootDatum.rootLattice C) (weight_root C n)
  have hspan := span_uq_vector C n (RootDatum.rootLattice C) (weight_root C n)
  have hprim : Uq.IsPrimitive (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (Carrier.vector C n)
      (fun i => (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^
        ((C.d i : ℤ) * (n i : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) n :=
    { E_smul := hv.2.2
      K_smul := fun i => by
        rw [hv.2.1 ((RootDatum.rootLattice C).root i), weight_root]
      sq := fun i => by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
        congr 2
        push_cast
        ring }
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice C).root) = ⊤ := by
    have h := closure_range_single_one (I := I)
    convert h using 3
    exact funext fun i => LatticeDatum.rootLattice_root C i
  have hsimple := Uq.isSimpleModule_span_singleton hC mk0_X_pow_ne_one hR hprim
    (vector_ne_zero C n)
  rw [hspan] at hsimple
  exact (Submodule.topEquiv (R := Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ)
    RatFunc.X_ne_zero) (RootDatum.rootLattice C))
    (M := Carrier C n)).isSimpleModule_iff.mp hsimple

/-- For a Cartan datum of finite type, `V(λ)` is isomorphic, as a module over the quantum group
of the root lattice datum, to the simple quotient `L(λ)` of the Verma module of highest weight
`λ`. -/
theorem nonempty_equiv_simpleModule (hC : C.IsFiniteType) :
    letI := uqModule C n (RootDatum.rootLattice C) (weight_root C n)
    Nonempty (Carrier C n ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)]
      SimpleModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) := by
  classical
  let _ := uqModule C n (RootDatum.rootLattice C) (weight_root C n)
  have _ := uqModule_isScalarTower C n (RootDatum.rootLattice C) (weight_root C n)
  have _ := isSimpleModule C n hC
  exact QuantumGroup.nonempty_equiv_simpleModule
    (Uq.serreDatum_wt_ne_one mk0_X_pow_ne_one (LatticeDatum.separates_rootLattice C hC))
    (isHighestWeightVector_vector C n (RootDatum.rootLattice C) (weight_root C n))

/-- For a Cartan datum of finite type the torus of the root lattice datum separates the weights
`λ - ν` of `V(λ)`: two different `ν` are told apart by some `K_μ`. -/
theorem exists_torusExp_ne (hC : C.IsFiniteType) (wt : (I →₀ ℤ) →+ ℤ) {ν ν' : I →₀ ℕ}
    (h : ν' ≠ ν) :
    ∃ μ, torusExp C (RootDatum.rootLattice C) wt μ ν' ≠
      torusExp C (RootDatum.rootLattice C) wt μ ν := by
  classical
  let β : I → ℤ := fun i => (ν' i : ℤ) - ν i
  have hβ : β ≠ 0 := by
    intro h0
    refine h (Finsupp.ext fun i => ?_)
    have h1 := congrFun h0 i
    simp only [β, Pi.zero_apply, sub_eq_zero] at h1
    exact_mod_cast h1
  have hpos := hC β hβ
  refine ⟨Finsupp.equivFunOnFinite.symm β, fun heq => hpos.ne' ?_⟩
  have hp : ∀ j, (RootDatum.rootLattice C).pairing j (Finsupp.equivFunOnFinite.symm β) =
      ∑ i, β i * ((C.d i : ℤ) * C.cartan i j) := by
    intro j
    rw [LatticeDatum.rootLattice_pairing, CartanDatum.weight_apply,
      Finsupp.sum_fintype _ _ (fun i => by simp)]
    rfl
  have hs : ∀ ν'' : I →₀ ℕ, (ν''.sum fun j k => (k : ℤ) *
      (RootDatum.rootLattice C).pairing j (Finsupp.equivFunOnFinite.symm β)) =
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

end FiniteType

end IntegrableModule

end QuantumGroup
