/-
The exponential of a homotopy contraction of a closed series is closed.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterCombinations
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact

/-!
# Averages of closed series are closed

The exponential of a homotopy contraction of a series that the operator of the Feynman series
kills, restricted along the reduction and multiplied by the exponential of the smaller action,
solves the master equation of the propagator of the larger space.

## Main results

* `QuantisationTheory.BVBFV.masterOperator_eq_zero_of_contractionExp`
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {C : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {X : List (W.gaugeData.variables ι).Point → StateRing} {V : Interaction n P.M ι}

/-- The sums of products of one contraction are multiples of its powers. -/
theorem contractionSum_self (C : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) (j : ℕ) :
    contractionSum C C j X = ((j + 1 : ℕ) : StateRing) • (scaledContraction C)^[j] X := by
  induction j with
  | zero => simp [contractionSum_zero]
  | succ j ih =>
    rw [contractionSum_succ, ih, scaledContraction_smul,
      ← Function.iterate_succ_apply' (scaledContraction C) j]
    push_cast
    simp only [add_smul, one_smul, Nat.succ_eq_add_one]

/-- The mean of the exponentials of one contraction is its exponential. -/
theorem contractionMean_self (C : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) (N : ℕ) :
    contractionMean C C N X = contractionExp C N X := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contractionSum_self, smul_smul]
  refine congrArg (· • _) ?_
  rw [← map_natCast (algebraMap ℝ StateRing), ← map_mul, Nat.factorial_succ]
  refine congrArg _ ?_
  push_cast
  field_simp

/-- **The average of a closed series along a reduction is closed.** -/
theorem masterOperator_eq_zero_of_contractionExp (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hC : IsHomotopyTensor W W' M C)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hmaster : feynmanMaster V W X = 0) (hvan : ∀ K w, ∃ m, VanishesBeyond K w m X)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}
    (hΨ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp C N X)) l)) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation Ψ = 0 := by
  set S := substitutionMap (componentMatrix ι M)
  set G' : GaugeData n P.M P.N := { W'.gaugeData with eta := W.propagator }
  let E := fun N => mul (exp W'.residualAction) (comap S (contractionExp C N X))
  let T := fun N => mul (exp W'.residualAction) (comap S
    (algebraMap ℝ StateRing (-(((N + 1).factorial : ℝ)⁻¹)) •
      complementLaplacian W W' M (contractionSum C C N X)))
  have hstep : ∀ N, masterOperator V G' P.boundaryOrientation (E (N + 1)) = T N := fun N => by
    have hmem : contractionExp C (N + 1) X ∈
        formalFunctionals (W.gaugeData.variables ι) StateRing :=
      contractionMean_self C X (N + 1) ▸ contractionMean_mem hX (N + 1)
    rw [masterOperator_mul_exp_comap hn hM hmem, ← contractionMean_self,
      eq_neg_of_add_eq_zero_left (reducedMaster_contractionMean hn hM hC hC hX hmaster N),
      ← neg_smul, ← map_neg]
  funext l
  refine PowerSeries.ext fun K => ?_
  obtain ⟨p, hp⟩ := hasCombinations_masterOperator (V := V) (G := G') P.boundaryOrientation hn
    P.isClopen_aPart K l
  have hev : ∀ᶠ N in Filter.atTop, ∀ k ∈ {k | k ∈ p}, ∀ j ∈ Set.Iic K,
      PowerSeries.coeff j (Ψ k.2) = PowerSeries.coeff j (E (N + 1) k.2) :=
    (List.finite_toSet p).eventually_all.2 fun k _ => (Set.finite_Iic K).eventually_all.2
      fun j _ => (Filter.tendsto_add_atTop_nat 1).eventually (hΨ k.2 j)
  have htail : EventuallyAgree variableWeight T fun _ => 0 := by
    have hlap : EventuallyAgree (G := W.gaugeData.variables ι) variableWeight
        (fun N => complementLaplacian W W' M (contractionSum C C N X)) fun _ => 0 := fun K w => by
      obtain ⟨m, hm⟩ := hvan K w
      refine Filter.eventually_atTop.2 ⟨m, fun j hj k hk => ?_⟩
      have h := hm.contractionSum C C j
      rw [show m - 2 * j = 0 by omega] at h
      exact ((h.secondOrder _).smul _).eq_zero hk
    refine fun K w => ((((hlap.smul fun N => algebraMap ℝ StateRing
      (-(((N + 1).factorial : ℝ)⁻¹))).comap S (variableWeight_le_of_mem_apply_substitutionMap
      _)).mul
        (exp W'.residualAction)) K w).mono fun N hN k hk j hj => (hN k hk j hj).trans ?_
    dsimp only
    rw [smul_zero, show comap S (0 : List (W.gaugeData.variables ι).Point → StateRing) = 0 from
      funext fun k => List.sum_eq_zero fun v hv => by
        obtain ⟨k', -, rfl⟩ := List.mem_map.1 hv; rfl, mul_zero']
  obtain ⟨N, hN, ht⟩ := (hev.and (htail.apply l K)).exists
  rw [hp Ψ K le_rfl,
    show PowerSeries.coeff K (listKernelValue p Ψ) =
      PowerSeries.coeff K (listKernelValue p (E (N + 1))) from
      (AgreeUpTo.list_sum p fun k hk =>
        AgreeUpTo.mul_left (fun j hj => hN k hk j hj) k.1) K le_rfl,
    ← hp _ K le_rfl, hstep, ht]

end QuantisationTheory.BVBFV
