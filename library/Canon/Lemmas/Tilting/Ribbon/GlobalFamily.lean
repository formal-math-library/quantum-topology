/-
The global basis of `V(z)` as a global family.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.Consequences
import Canon.Lemmas.QuantumGroup.IntegrableProjector
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegralFormOperator

/-!
# The global basis of `V(z)` as a global family

For a Cartan datum of finite type, Kashiwara's lower global basis of the integrable highest weight
module `V(z) = QuantumGroup.IntegrableModule.RootForm C z` is a finite family with the clauses of
`Tilting.IsGlobalFamily`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.exists_mono_of_mem_globalBasis`: a member of the global
  basis is a weight vector, congruent modulo `q L` to a monomial in Kashiwara's operators.
* `QuantumGroup.IntegrableModule.RootForm.span_regularAtZero_globalBasis`: the global basis spans
  the crystal lattice over the functions regular at `q = 0`.
* `QuantumGroup.IntegrableModule.RootForm.mem_rationalForm_iff_mem_span_lusztigForm`: the form
  `U_A⁻ v` over `A = ℚ[q, q⁻¹]` is the submodule `U_A v` over Lusztig's form of the quantum group.
* `Tilting.exists_isGlobalFamily`: the global family.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- Two members of the global basis of `V(λ)` with the same class modulo `q L(λ)` are equal. -/
theorem eq_of_mk_eq_of_mem_globalBasis {G G' : IntegrableModule.RootForm C n}
    (hG : G ∈ globalBasis C n) (hG' : G' ∈ globalBasis C n)
    (hmk : (Submodule.Quotient.mk G : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = Submodule.Quotient.mk G') : G = G' :=
  ((global_basis_of_globalInv n (loopOutput C) (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C)
    (globalInv C n)).2.1 _ (mk_mem_crystalImage_of_mem_globalBasis hG)).unique ⟨hG, rfl⟩
      ⟨hG', hmk.symm⟩

/-- Every member of the global basis of `V(λ)` is a weight vector, congruent modulo `q L(λ)` to a
monomial in Kashiwara's operators of the same weight. -/
theorem exists_mono_of_mem_globalBasis {G : IntegrableModule.RootForm C n}
    (hG : G ∈ globalBasis C n) :
    ∃ w : List I, G ∈ weightSpace C n (LusztigFree.weight w) ∧
      G - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨hG0, w, hw⟩ :=
    mk_mem_crystalImage_iff.mp (mk_mem_crystalImage_of_mem_globalBasis hG)
  have hw0 : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro hc
    have h1 := add_mem hw hc
    rw [sub_add_cancel] at h1
    exact hG0 h1
  obtain ⟨G', hG', hG'w, hG'm⟩ := (globalInv C n w.length).exists_mk w le_rfl hw0
  have h1 : G = G' := by
    refine eq_of_mk_eq_of_mem_globalBasis C n hG hG' ((Submodule.Quotient.eq _).mpr ?_)
    have h2 := sub_mem hw hG'm
    rwa [sub_sub_sub_cancel_right] at h2
  exact ⟨w, h1 ▸ hG'w, hw⟩

/-- The global basis of `V(λ)` spans the crystal lattice `L(λ)` over the functions regular at
`q = 0`: weight by weight, the members of the global basis span the lattice modulo `q`, and the
parts of the lattice are finitely generated. -/
theorem span_regularAtZero_globalBasis :
    Submodule.span Crystal.regularAtZero (globalBasis C n) = crystalLattice C n := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun G hG => hG.2.1
  · rw [crystalLattice_eq_iSup C n]
    refine iSup_le fun ξ => ?_
    have hN : Submodule.span Crystal.regularAtZero
        (globalBasis C n ∩ (weightSpace C n ξ : Set (IntegrableModule.RootForm C n))) ≤
        latticePart C n ξ :=
      Submodule.span_le.mpr fun G hG => ⟨hG.1.2.1, hG.2⟩
    have hle : latticePart C n ξ ≤
        Submodule.span Crystal.regularAtZero
          (globalBasis C n ∩ (weightSpace C n ξ : Set (IntegrableModule.RootForm C n))) ⊔
        (RatFunc.X : RatFunc ℚ) • latticePart C n ξ := by
      rw [latticePart_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw' : LusztigFree.weight w = ξ := hw
      have hmw : mono C n w ∈ weightSpace C n ξ := hw' ▸ mono_mem_weightSpace C n w
      rw [← latticePart_eq_span]
      by_cases hq : mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
      · exact Submodule.mem_sup_right (mem_X_smul_latticePart C n hq hmw)
      · obtain ⟨G, hG, hGw, hGm⟩ := (globalInv C n w.length).exists_mk w le_rfl hq
        have hGξ : G ∈ weightSpace C n ξ := hw' ▸ hGw
        have e : mono C n w = G - (G - mono C n w) := by abel
        rw [e]
        exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨hG, hGξ⟩))
          (Submodule.mem_sup_right (mem_X_smul_latticePart C n hGm (sub_mem hGξ hmw)))
    have e := Crystal.eq_of_le_of_le_sup_X_smul (latticePart_fg C n ξ) hN hle
    exact e.ge.trans (Submodule.span_mono Set.inter_subset_left)

/-- The bar involution of `V(λ)` and the generators `K_μ` of the quantum group:
`bar (K_μ x) = K_{-μ} (bar x)`. -/
theorem bar_K_smul (μ : I →₀ ℤ) (x : IntegrableModule.RootForm C n) :
    bar C n (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ • x) =
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (-μ) • bar C n x := by
  have hx : x ∈ ⨆ ν, weightSpace C n ν := by
    rw [iSup_weightSpace C n]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem ν y hy =>
    have hexp : torusExp C (RootDatum.rootLattice C) (rootWeight C n) (-μ) ν =
        -torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν := by
      have h := torusExp_add C (RootDatum.rootLattice C) (rootWeight C n) μ (-μ) ν
      rw [add_neg_cancel, torusExp_zero] at h
      linarith
    rw [K_smul_of_mem_weightSpace C n μ hy, bar_smul,
      K_smul_of_mem_weightSpace C n (-μ) (bar_mem_weightSpace C n hy), ratFuncBar_X_zpow, hexp]
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add y z _ _ hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

/-- The bar involution of `V(λ)` commutes with the generator `E_i` of the quantum group. -/
theorem bar_E_smul (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x) =
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • bar C n x := by
  have h : ∀ y : IntegrableModule.RootForm C n,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • y = opE C n i y := fun y =>
    LinearMap.congr_fun (lsmul_E C n i) y
  rw [h, h, bar_opE]

/-- The bar involution of `V(λ)` commutes with the generator `F_i` of the quantum group. -/
theorem bar_F_smul (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x) =
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • bar C n x := by
  rw [F_smul, F_smul, bar_opF]

/-- The powers of `q` with integer exponents are Laurent polynomials with rational
coefficients. -/
private theorem X_zpow_mem_laurentSubalgebra_rat (e : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ e ∈ laurentSubalgebra ℚ ℚ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · rw [zpow_natCast]
    exact pow_mem (X_mem_laurentSubalgebra ℚ) k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_X_mem_laurentSubalgebra ℚ) k

/-- The rational form of `V(λ)` is stable under Lusztig's form of the quantum group over
`ℚ[q, q⁻¹]`: under the divided powers of the `E_i` and of the `F_i` and under the `K_μ`. -/
theorem smul_mem_rationalForm_of_mem_lusztigForm
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
    {y : IntegrableModule.RootForm C n} (hy : y ∈ rationalForm C n) :
    u • y ∈ rationalForm C n := by
  induction hu using Algebra.adjoin_induction generalizing y with
  | mem u hu =>
    rcases hu with (⟨i, s, rfl⟩ | ⟨i, s, rfl⟩) | ⟨μ, rfl⟩
    · have e : dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) s • y =
          dividedPowerB (genericParameter ℚ ^ C.d i) (opE C n i) s y := by
        change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y = _
        rw [map_dividedPower, rep_E]
      rw [e]
      exact dividedPower_opE_mem_rationalForm C n i s hy
    · have e : dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) s • y =
          dividedPowerB (genericParameter ℚ ^ C.d i) (opF C n i) s y := by
        change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y = _
        rw [map_dividedPower, rep_F]
      rw [e, dividedPower_opF_apply]
      exact smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i s) hy
    · have hy' := rationalForm_le_span_inter_weightSpace C n hy
      clear hy
      induction hy' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨hz1, ν, hν⟩ := hz
        rw [K_smul_of_mem_weightSpace C n μ hν]
        exact Submodule.smul_mem _ ⟨_, X_zpow_mem_laurentSubalgebra_rat _⟩ hz1
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add z z' _ _ hz hz' =>
        rw [smul_add]
        exact add_mem hz hz'
      | smul a z _ hz =>
        rw [smul_comm]
        exact Submodule.smul_mem _ a hz
  | algebraMap a =>
    have e : a • y ∈ rationalForm C n := Submodule.smul_mem _ a hy
    have e' : (algebraMap (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (a : RatFunc ℚ)) • y = (a : RatFunc ℚ) • y := algebraMap_smul _ _ _
    exact e'.symm ▸ e
  | add u v _ _ hu hv =>
    rw [add_smul]
    exact add_mem (hu hy) (hv hy)
  | mul u v _ _ hu hv =>
    rw [mul_smul]
    exact hu (hv hy)

/-- The submodule of `V(λ)` generated by the highest weight vector over Lusztig's form of the
quantum group is stable under the Laurent polynomials. -/
theorem laurent_smul_mem_span_lusztigForm (a : laurentSubalgebra ℚ ℚ)
    {y : IntegrableModule.RootForm C n}
    (hy : y ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C n}) :
    (a : RatFunc ℚ) • y ∈
      Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C n} := by
  have e : (algebraMap (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (a : RatFunc ℚ)) • y =
      (a : RatFunc ℚ) • y := algebraMap_smul _ _ _
  rw [← e]
  exact Submodule.smul_mem _
    (⟨_, Subalgebra.algebraMap_mem (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) a⟩ :
      Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) hy

/-- The rational form of the negative part maps the submodule of `V(λ)` generated by the highest
weight vector over Lusztig's form of the quantum group into itself: `θ_i^(s)` acts as
`F_i^(s)`. -/
theorem smul_mem_span_lusztigForm_of_mem_rationalForm {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.rationalForm C) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C n}) :
    P • y ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C n} := by
  induction hP using Algebra.adjoin_induction generalizing y with
  | mem P hP =>
    obtain ⟨i, s, rfl⟩ := hP
    have e : dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) s • y =
        dividedPowerB (genericParameter ℚ ^ C.d i) (opF C n i) s y := by
      change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y = _
      rw [map_dividedPower, rep_F]
    rw [← dividedPower_opF_apply, ← e]
    exact Submodule.smul_mem _
      (⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) hy
  | algebraMap a =>
    have e : (algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (a : RatFunc ℚ)) • y =
        (a : RatFunc ℚ) • y := algebraMap_smul _ _ _
    exact e.symm ▸ laurent_smul_mem_span_lusztigForm C n a hy
  | add u v _ _ hu hv =>
    rw [add_smul]
    exact add_mem (hu hy) (hv hy)
  | mul u v _ _ hu hv =>
    rw [mul_smul]
    exact hu (hv hy)

/-- The rational form `U_A⁻ v_λ` of `V(λ)` is the submodule generated by the highest weight
vector over Lusztig's form of the quantum group, `A = ℚ[q, q⁻¹]`. -/
theorem mem_rationalForm_iff_mem_span_lusztigForm (x : IntegrableModule.RootForm C n) :
    x ∈ rationalForm C n ↔
      x ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C n} := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨P, hP, rfl⟩ := hy
      exact smul_mem_span_lusztigForm_of_mem_rationalForm C n hP
        (Submodule.subset_span (Set.mem_singleton _))
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => exact laurent_smul_mem_span_lusztigForm C n a hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact vector_mem_dividedPowerSpan C n _
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul u y _ hy => exact smul_mem_rationalForm_of_mem_lusztigForm C n u.2 hy

end IntegrableModule.RootForm

end QuantumGroup

namespace Tilting

open QuantumGroup
open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- For a Cartan datum of finite type every `V(z)` has a finite global family: the members of
Kashiwara's lower global basis. -/
theorem exists_isGlobalFamily [Fintype I] (hC : C.IsFiniteType) (z : I → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (g : β → IntegrableModule.RootForm C z),
      IsGlobalFamily C z g := by
  classical
  obtain ⟨-, -, -, hspanA, hli, hspanK⟩ :=
    IntegrableModule.RootForm.global_basis_of_globalInv z (IntegrableModule.RootForm.loopOutput C)
      (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C)
      (IntegrableModule.RootForm.globalInv C z)
  have hfd : FiniteDimensional (RatFunc ℚ) (IntegrableModule.RootForm C z) :=
    IntegrableModule.finiteDimensional C z hC
  have hfin : Finite (IntegrableModule.RootForm.globalBasis C z) := hli.finite
  have := Fintype.ofFinite (IntegrableModule.RootForm.globalBasis C z)
  let e := Fintype.equivFin (IntegrableModule.RootForm.globalBasis C z)
  have hrange : Set.range (fun k => ((e.symm k : IntegrableModule.RootForm.globalBasis C z) :
      IntegrableModule.RootForm C z)) = IntegrableModule.RootForm.globalBasis C z := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  refine ⟨Fin (Fintype.card (IntegrableModule.RootForm.globalBasis C z)), inferInstance,
    fun k => ((e.symm k : IntegrableModule.RootForm.globalBasis C z) :
      IntegrableModule.RootForm C z), ?_⟩
  exact
    { linearIndependent := hli.comp e.symm e.symm.injective
      span_eq_top := by
        rw [hrange]
        exact hspanK
      span_eq_rationalForm := by
        rw [hrange]
        exact hspanA
      mem_rationalForm_iff :=
        IntegrableModule.RootForm.mem_rationalForm_iff_mem_span_lusztigForm C z
      span_eq_crystalLattice := by
        rw [hrange]
        exact IntegrableModule.RootForm.span_regularAtZero_globalBasis C z
      exists_mem_weightSpace := fun b => by
        obtain ⟨w, hw, -⟩ :=
          IntegrableModule.RootForm.exists_mono_of_mem_globalBasis C z (e.symm b).2
        exact ⟨_, hw⟩
      bar_eq := fun b => (e.symm b).2.2.2.1
      exists_monomial := fun b => by
        obtain ⟨w, -, hw⟩ :=
          IntegrableModule.RootForm.exists_mono_of_mem_globalBasis C z (e.symm b).2
        exact ⟨w, hw⟩ }

end Tilting
