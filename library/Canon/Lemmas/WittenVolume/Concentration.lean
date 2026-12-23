/-
Products of commutators do not concentrate over null sets of the first pair.
-/
import Canon.Lemmas.WittenVolume.CommutatorLaw
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# No concentration over a null set of the first pair

Let `φ n` be continuous weights on pairs with values in `[0, 1]` whose averages tend to zero.
For `g + 1 ≥ 2` commutators the average of `φ n (x 0) χ (commutatorMap (g + 1) x)` tends to zero
uniformly in the nonnegative continuous functions `χ` of integral one.

* `WittenVolume.exists_forall_integral_weight_mul_le`: this statement.
-/

open Matrix MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {m : Type*} [Fintype m] [DecidableEq m] (ι : G →* Matrix m m ℂ) (hι : Continuous ι)
  (hinj : Function.Injective ι)
  {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
  (hπ : IsIrrepSystem π) (hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] in
/-- A tail of a square integrable function has small square integral. -/
theorem exists_forall_sq_le_const_mul_add {h : G → ℝ} (hm : Measurable h) (h2 : MemLp h 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : G → ℝ, Measurable k → (∀ z, 0 ≤ k z) → (∀ᵐ z ∂μ, k z ≤ h z) →
      Integrable k μ → ∫ z, k z ^ 2 ∂μ ≤ M * ∫ z, k z ∂μ + ε := by
  have hsq : Integrable (fun z => h z ^ 2) μ := h2.integrable_sq
  have htend : Tendsto (fun N : ℕ => ∫ z, if (N : ℝ) < h z then h z ^ 2 else 0 ∂μ) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (N : ℕ) z => if (N : ℝ) < h z then h z ^ 2 else 0) (f := fun _ => (0 : ℝ))
      (fun z => h z ^ 2)
      (fun N => ((Measurable.ite (measurableSet_lt measurable_const hm) (hm.pow_const 2)
        measurable_const)).aestronglyMeasurable) hsq
      (fun N => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · simpa using this
    · split_ifs
      · simp
      · simpa using sq_nonneg (h z)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (h z)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_neg (not_lt.2 (hN.trans (by exact_mod_cast hn)))]
  obtain ⟨N, hN⟩ := (htend.eventually_lt_const hε).exists
  refine ⟨N, Nat.cast_nonneg N, fun k hk hk0 hkh hki => ?_⟩
  have hksq : Integrable (fun z => k z ^ 2) μ := hsq.mono'
    (hk.pow_const 2).aestronglyMeasurable (hkh.mono fun z hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hk0 z) hz 2)
  have hti : Integrable (fun z => if (N : ℝ) < h z then h z ^ 2 else 0) μ :=
    hsq.mono' ((Measurable.ite (measurableSet_lt measurable_const hm) (hm.pow_const 2)
      measurable_const)).aestronglyMeasurable (.of_forall fun z => by
        split_ifs
        · simp
        · simpa using sq_nonneg (h z))
  calc ∫ z, k z ^ 2 ∂μ
      ≤ ∫ z, ((N : ℝ) * k z + if (N : ℝ) < h z then h z ^ 2 else 0) ∂μ := by
        refine integral_mono_ae hksq ((hki.const_mul _).add hti) (hkh.mono fun z hz => ?_)
        show k z ^ 2 ≤ (N : ℝ) * k z + _
        split_ifs with hlt
        · exact (pow_le_pow_left₀ (hk0 z) hz 2).trans
            (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (hk0 z)))
        · rw [add_zero, sq]
          exact mul_le_mul_of_nonneg_right (hz.trans (not_lt.1 hlt)) (hk0 z)
    _ = (N : ℝ) * ∫ z, k z ∂μ + ∫ z, (if (N : ℝ) < h z then h z ^ 2 else 0) ∂μ := by
        rw [integral_add (hki.const_mul _) hti, integral_const_mul]
    _ ≤ _ := add_le_add_right hN.le _

omit [T2Space G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- The average of a continuous nonnegative weight at the commutator of a pair has a density at
most that of the commutator. -/
theorem exists_weightDensity {h : G → ℝ}
    (hlaw : (pairMeasure μ 1).map (commutatorMap 1) ≤
      μ.withDensity fun z => ENNReal.ofReal (h z)) (h0 : ∀ z, 0 ≤ h z)
    {φ : G × G → ℝ} (hφ : Continuous φ) (hφ0 : ∀ p, 0 ≤ φ p) (hφ1 : ∀ p, φ p ≤ 1) :
    ∃ k : G → ℝ, Measurable k ∧ (∀ z, 0 ≤ k z) ∧ (∀ᵐ z ∂μ, k z ≤ h z) ∧ Integrable k μ ∧
      (∫ z, k z ∂μ = ∫ p, φ p ∂μ.prod μ) ∧
      ∀ ψ : G → ℝ, Continuous ψ →
        ∫ p, φ p * ψ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) ∂μ.prod μ = ∫ z, k z * ψ z ∂μ := by
  set c : G × G → G := fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ with hc
  have hcc : Continuous c := by fun_prop
  have hφm : Measurable fun p => ENNReal.ofReal (φ p) := hφ.measurable.ennreal_ofReal
  set ν := ((μ.prod μ).withDensity fun p => ENNReal.ofReal (φ p)).map c with hν
  have hφi : Integrable φ (μ.prod μ) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have : IsFiniteMeasure ((μ.prod μ).withDensity fun p => ENNReal.ofReal (φ p)) :=
    isFiniteMeasure_withDensity_ofReal hφi.2
  have hle1 : (μ.prod μ).withDensity (fun p => ENNReal.ofReal (φ p)) ≤ μ.prod μ := by
    refine (withDensity_mono (g := fun _ => (1 : ℝ≥0∞)) (.of_forall fun p => ?_)).trans
      (by rw [← Pi.one_def, withDensity_one])
    exact ENNReal.ofReal_le_one.2 (hφ1 p)
  have hone : (pairMeasure μ 1).map (commutatorMap 1) = (μ.prod μ).map c := by
    have e : commutatorMap (G := G) 1 = c ∘ fun x => x 0 := funext fun x => by
      simp [commutatorMap_succ, hc]
    rw [e, ← Measure.map_map hcc.measurable (measurable_pi_apply 0)]
    congr 1
    exact (measurePreserving_eval (fun _ : Fin 1 => μ.prod μ) 0).map_eq
  have hνle : ν ≤ μ.withDensity fun z => ENNReal.ofReal (h z) :=
    (Measure.map_mono hle1 hcc.measurable).trans (hone ▸ hlaw)
  have hac : ν ≪ μ := (Measure.absolutelyContinuous_of_le hνle).trans
    (withDensity_absolutelyContinuous _ _)
  have hrle : ν.rnDeriv μ ≤ᵐ[μ] fun z => ENNReal.ofReal (h z) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => ?_
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs,
      Measure.withDensity_rnDeriv_eq ν μ hac]
    exact hνle s
  have hint : ∀ ψ : G → ℝ, Continuous ψ →
      ∫ p, φ p * ψ (c p) ∂μ.prod μ = ∫ z, (ν.rnDeriv μ z).toReal * ψ z ∂μ := by
    intro ψ hψ
    calc ∫ p, φ p * ψ (c p) ∂μ.prod μ
        = ∫ p, ψ (c p) ∂(μ.prod μ).withDensity fun p => ENNReal.ofReal (φ p) := by
          rw [integral_withDensity_eq_integral_toReal_smul hφm (.of_forall fun _ => by simp)]
          exact integral_congr_ae (.of_forall fun p => by simp [ENNReal.toReal_ofReal (hφ0 p)])
      _ = ∫ z, ψ z ∂ν :=
          (integral_map hcc.aemeasurable hψ.aestronglyMeasurable).symm
      _ = ∫ z, (ν.rnDeriv μ z).toReal * ψ z ∂μ := (integral_rnDeriv_smul hac).symm
  refine ⟨fun z => (ν.rnDeriv μ z).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun z => ENNReal.toReal_nonneg, hrle.mono fun z hz => ?_, Measure.integrable_toReal_rnDeriv,
    ?_, hint⟩
  · simpa [ENNReal.toReal_ofReal (h0 z)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  · simpa using (hint (fun _ => 1) continuous_const).symm

include ι hι hinj hπ hsum in
/-- **No concentration.** If continuous weights `φ n` on pairs with values in `[0, 1]` have
averages tending to zero, then for `g + 1 ≥ 2` commutators the averages of
`φ n (x 0) χ (commutatorMap (g + 1) x)` are eventually small, uniformly in the nonnegative
continuous functions `χ` of integral one. -/
theorem exists_forall_integral_weight_mul_le {g : ℕ} (hg : 1 ≤ g) {α : Type*} {l : Filter α}
    {φ : α → G × G → ℝ} (hφ : ∀ n, Continuous (φ n)) (hφ0 : ∀ n p, 0 ≤ φ n p)
    (hφ1 : ∀ n p, φ n p ≤ 1) (hlim : Tendsto (fun n => ∫ p, φ n p ∂μ.prod μ) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ χ : G → ℝ, Continuous χ → (∀ z, 0 ≤ χ z) → ∫ z, χ z ∂μ = 1 →
      ∫ x, φ n (x 0) * χ (commutatorMap (g + 1) x) ∂pairMeasure μ (g + 1) ≤ ε := by
  obtain ⟨h, hm, h2, h0, hlaw⟩ := exists_lawDensity μ ι hι hinj hπ hsum (le_refl 1)
  obtain ⟨C, hC0, hC⟩ := exists_norm_integral_commutatorMap_le μ ι hι hinj hπ hsum hg
  obtain ⟨M, hM0, hM⟩ := exists_forall_sq_le_const_mul_add μ hm h2
    (show (0 : ℝ) < (ε / (C + 1)) ^ 2 / 2 by positivity)
  filter_upwards [hlim.eventually_lt_const
    (show (0 : ℝ) < (ε / (C + 1)) ^ 2 / 2 / (M + 1) by positivity)] with n hn χ hχ hχ0 hχ1
  obtain ⟨k, hkm, hk0, hkh, hki, hk1, hkψ⟩ :=
    exists_weightDensity μ hlaw h0 (hφ n) (hφ0 n) (hφ1 n)
  have hksq : Integrable (fun z => k z ^ 2) μ := h2.integrable_sq.mono'
    (hkm.pow_const 2).aestronglyMeasurable (hkh.mono fun z hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hk0 z) hz 2)
  have hkI : ∫ z, k z ^ 2 ∂μ ≤ (ε / (C + 1)) ^ 2 := by
    refine (hM k hkm hk0 hkh hki).trans ?_
    rw [hk1]
    have : M * ∫ p, φ n p ∂μ.prod μ ≤ (ε / (C + 1)) ^ 2 / 2 := by
      refine (mul_le_mul_of_nonneg_left hn.le hM0).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  let t : C(G, ℝ) := ⟨fun w => ∫ p, φ n p * χ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * w) ∂μ.prod μ, by
    refine continuous_parametric_integral_of_continuous ?_ isCompact_univ |>.congr
      fun w => setIntegral_univ
    show Continuous fun q : G × (G × G) =>
      φ n q.2 * χ (q.2.1 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹ * q.1)
    exact ((hφ n).comp continuous_snd).mul (hχ.comp (by fun_prop))⟩
  have hbd : ∀ (w : G) (f : G → ℝ), Integrable f μ → Integrable (fun z => χ (z * w) * f z) μ := by
    intro w f hf
    obtain ⟨B, hB⟩ := (isCompact_range hχ).isBounded.exists_norm_le
    exact hf.bdd_mul (c := B) ((hχ.comp (continuous_mul_const w)).aestronglyMeasurable)
      (.of_forall fun z => hB _ ⟨z * w, rfl⟩)
  have htw : ∀ w, t w = ∫ z, χ (z * w) * k z ∂μ := fun w => by
    show ∫ p, φ n p * χ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * w) ∂μ.prod μ = _
    rw [hkψ (fun z => χ (z * w)) (hχ.comp (continuous_mul_const w))]
    exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have hjen : ∀ w, t w ^ 2 ≤ ∫ z, χ (z * w) * k z ^ 2 ∂μ := by
    intro w
    have hmass : ∫ z, χ (z * w) ∂μ = 1 := by rw [integral_mul_right_eq_self χ w, hχ1]
    have hnn : 0 ≤ ∫ z, χ (z * w) * (k z - t w) ^ 2 ∂μ :=
      integral_nonneg fun z => mul_nonneg (hχ0 _) (sq_nonneg _)
    have hexp : ∀ z, χ (z * w) * (k z - t w) ^ 2 =
        χ (z * w) * k z ^ 2 - (2 * t w) * (χ (z * w) * k z) + t w ^ 2 * χ (z * w) := fun z => by
      ring
    have h1 : Integrable (fun z => χ (z * w)) μ :=
      (hχ.comp (continuous_mul_const w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [hexp] at hnn
    rw [integral_add ((hbd w _ hksq).sub' ((hbd w _ hki).const_mul _)) (h1.const_mul _),
      integral_sub (hbd w _ hksq) ((hbd w _ hki).const_mul _), integral_const_mul,
      integral_const_mul, hmass, ← htw w] at hnn
    nlinarith
  have htI : ∫ w, t w ^ 2 ∂μ ≤ (ε / (C + 1)) ^ 2 := by
    obtain ⟨B, hB⟩ := (isCompact_range hχ).isBounded.exists_norm_le
    have hp : Integrable (fun q : G × G => χ (q.2 * q.1) * k q.2 ^ 2) (μ.prod μ) :=
      (hksq.comp_snd μ).bdd_mul (c := B)
        (hχ.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable
        (.of_forall fun q => hB _ ⟨_, rfl⟩)
    refine le_trans ?_ hkI
    calc ∫ w, t w ^ 2 ∂μ ≤ ∫ w, ∫ z, χ (z * w) * k z ^ 2 ∂μ ∂μ :=
          integral_mono ((t.continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hp.integral_prod_left hjen
      _ = ∫ z, ∫ w, χ (z * w) * k z ^ 2 ∂μ ∂μ := integral_integral_swap hp
      _ = ∫ z, k z ^ 2 ∂μ := by
          simp [integral_mul_const, integral_mul_left_eq_self χ, hχ1]
  have hcont : Continuous fun x : Fin (g + 1) → G × G =>
      φ n (x 0) * χ (commutatorMap (g + 1) x) :=
    ((hφ n).comp (continuous_apply 0)).mul (hχ.comp (continuous_commutatorMap _))
  rw [integral_pairMeasure_succ μ _ (integrable_pairMeasure μ hcont)]
  simp only [commutatorMap_succ, Fin.cons_zero, Fin.tail_cons]
  have hswap : Integrable (fun q : (G × G) × (Fin g → G × G) =>
      φ n q.1 * χ (q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹ * commutatorMap g q.2))
      ((μ.prod μ).prod (pairMeasure μ g)) :=
    (((hφ n).comp continuous_fst).mul (hχ.comp ((by fun_prop : Continuous fun
      q : (G × G) × (Fin g → G × G) => q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹).mul
      ((continuous_commutatorMap g).comp continuous_snd)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hswap]
  calc ∫ y, t (commutatorMap g y) ∂pairMeasure μ g
      ≤ C * Real.sqrt (∫ z, t z ^ 2 ∂μ) := (le_abs_self _).trans (hC t)
    _ ≤ C * (ε / (C + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact (Real.sqrt_le_sqrt htI).trans (Real.sqrt_sq (by positivity)).le
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [Group G] in
/-- Continuous weights with values in `[0, 1]`, equal to one on a closed null set, whose averages
tend to zero. -/
theorem exists_weights_tendsto_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {E : Set X} (hE : IsClosed E)
    (hnull : ν E = 0) :
    ∃ φ : ℕ → X → ℝ, (∀ n, Continuous (φ n)) ∧ (∀ n x, 0 ≤ φ n x) ∧ (∀ n x, φ n x ≤ 1) ∧
      (∀ n, ∀ x ∈ E, φ n x = 1) ∧ Tendsto (fun n => ∫ x, φ n x ∂ν) atTop (𝓝 0) := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  refine ⟨fun n x => (thickenedIndicator (hδ n) E x : ℝ), fun n => ?_, fun n x => NNReal.coe_nonneg _,
    fun n x => by exact_mod_cast thickenedIndicator_le_one (hδ n) E x,
    fun n x hx => by
      show (thickenedIndicator (hδ n) E x : ℝ) = 1
      rw [thickenedIndicator_one (hδ n) E hx]; rfl, ?_⟩
  · exact NNReal.continuous_coe.comp (thickenedIndicator (hδ n) E).continuous
  · have := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun n x => (thickenedIndicator (hδ n) E x : ℝ))
      (f := E.indicator fun _ => (1 : ℝ)) (fun _ => 1)
      (fun n => (NNReal.continuous_coe.comp
        (thickenedIndicator (hδ n) E).continuous).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one (hδ n) E x) (.of_forall fun x => ?_)
    · simpa [integral_indicator_const (μ := ν) (1 : ℝ) hE.measurableSet, measureReal_def,
        hnull] using this
    · have h := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat E) x
      rw [hE.closure_eq] at h
      have h' := (NNReal.continuous_coe.tendsto _).comp h
      by_cases hx : x ∈ E <;> simpa [Set.indicator, hx, Function.comp_def] using h'

end WittenVolume
