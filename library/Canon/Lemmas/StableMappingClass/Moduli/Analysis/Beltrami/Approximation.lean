/-
Test functions which nearly solve the Beltrami equation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.EntireSquare
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Approximate solutions of the Beltrami equation

On test functions `∂` and `∂̄` have the same norm in `L²(ℂ)`, and `∂̄` has dense range, so
`∂φ = S ∂̄φ` for an isometry `S`.  For `|μ| ≤ ε < 1` and a set `A` of finite measure the map
`v ↦ μ (1_A + S v)` contracts; approximating its fixed point by `∂̄φ` gives test functions with
small derivatives and `∂̄φ - μ (1 + ∂φ)` tending to zero.

## Main statements

* `StableMappingClass.Moduli.exists_seq_almost_beltrami`: the approximate solutions, measured in
  `L¹` of the set.
-/

open Complex Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The smooth complex functions with compact support on the plane. -/
def testFunctions : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' _ _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- Test functions are differentiable. -/
theorem differentiableAt_testFunctions (φ : testFunctions) (z : ℂ) :
    DifferentiableAt ℝ (φ : ℂ → ℂ) z :=
  φ.2.1.differentiable (by simp) z

/-- The derivatives of test functions are square integrable. -/
theorem memLp_wirtinger (φ : testFunctions) :
    MemLp (wirtinger (φ : ℂ → ℂ)) 2 volume ∧ MemLp (wirtingerBar (φ : ℂ → ℂ)) 2 volume :=
  ⟨(contDiff_wirtinger φ.2.1).1.continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_wirtinger φ.2.2).1,
    (contDiff_wirtinger φ.2.1).2.continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_wirtinger φ.2.2).2⟩

/-- The map `φ ↦ ∂φ` from test functions to `L²`. -/
def wirtingerLp : testFunctions →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun φ := (memLp_wirtinger φ).1.toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z =>
      (wirtinger_add (differentiableAt_testFunctions φ z) (differentiableAt_testFunctions ψ z)).1)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z =>
      (wirtinger_const_mul c (differentiableAt_testFunctions φ z)).1)

/-- The map `φ ↦ ∂̄φ` from test functions to `L²`. -/
def wirtingerBarLp : testFunctions →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun φ := (memLp_wirtinger φ).2.toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z =>
      (wirtinger_add (differentiableAt_testFunctions φ z) (differentiableAt_testFunctions ψ z)).2)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z =>
      (wirtinger_const_mul c (differentiableAt_testFunctions φ z)).2)

/-- On test functions `∂` and `∂̄` have the same norm in `L²`. -/
theorem norm_wirtingerLp (φ : testFunctions) : ‖wirtingerLp φ‖ = ‖wirtingerBarLp φ‖ := by
  have hd : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.2.1.of_le (by simp)
  have hb : ContDiff ℝ 1 fun z => conj ((φ : ℂ → ℂ) z) := conjCLE.contDiff.comp hd
  have h := integral_wirtinger_mul_sub_eq_zero isOpen_univ hd.contDiffOn hb
    (φ.2.2.comp_left (g := conj) (map_zero _)) (subset_univ _)
  have hc : ∀ z, wirtinger (fun w => conj ((φ : ℂ → ℂ) w)) z = conj (wirtingerBar (φ : ℂ → ℂ) z) ∧
      wirtingerBar (fun w => conj ((φ : ℂ → ℂ) w)) z = conj (wirtinger (φ : ℂ → ℂ) z) :=
    fun z => wirtinger_conj (differentiableAt_testFunctions φ z)
  simp only [fun z => (hc z).1, fun z => (hc z).2] at h
  have hint : ∀ f : ℂ → ℂ, MemLp f 2 volume → Integrable fun z => f z * conj (f z) := fun f hf => by
    have h2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using h2.ofReal (𝕜 := ℂ)
  rw [integral_sub (hint _ (memLp_wirtinger φ).1) (hint _ (memLp_wirtinger φ).2), sub_eq_zero] at h
  have hsq : ∀ (f : ℂ → ℂ) (hf : MemLp f 2 volume),
      ((‖hf.toLp f‖ : ℂ)) ^ 2 = ∫ z, f z * conj (f z) := fun f hf => by
    rw [show ((‖hf.toLp f‖ : ℂ)) ^ 2 = ⟪hf.toLp f, hf.toLp f⟫ from by
      rw [inner_self_eq_norm_sq_to_K]; rfl, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply]
  have h' : ((‖wirtingerLp φ‖ : ℂ)) ^ 2 = ((‖wirtingerBarLp φ‖ : ℂ)) ^ 2 :=
    (hsq _ (memLp_wirtinger φ).1).trans (h.trans (hsq _ (memLp_wirtinger φ).2).symm)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h')

/-- The range of `∂̄` on test functions is dense in `L²`. -/
theorem denseRange_wirtingerBarLp : DenseRange wirtingerBarLp := by
  have hbot : (LinearMap.range wirtingerBarLp)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have hg2 : MemLp (fun z => conj (g z)) 2 volume :=
      (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (Lp.memLp g)
    obtain ⟨k, hk, hgk⟩ := exists_differentiableOn_ae_eq isOpen_univ
      ((hg2.locallyIntegrable one_le_two).locallyIntegrableOn _) fun φ hφ hφc _ => by
        have h0 := Submodule.mem_orthogonal _ g |>.1 hg _
          (LinearMap.mem_range_self wirtingerBarLp ⟨φ, hφ, hφc⟩)
        rw [L2.inner_def] at h0
        have h1 : ∫ z, g z * conj (wirtingerBar φ z) = 0 := by
          refine Eq.trans (integral_congr_ae ?_) h0
          filter_upwards [(memLp_wirtinger ⟨φ, hφ, hφc⟩).2.coeFn_toLp] with z hz
          rw [RCLike.inner_apply]
          exact congrArg (fun w => g z * conj w) hz.symm
        simpa [← integral_conj] using congrArg conj h1
    rw [Measure.restrict_univ] at hgk
    have hk2 : k = 0 := eq_zero_of_differentiable_of_integrable_sq (differentiableOn_univ.1 hk)
      (((memLp_two_iff_integrable_sq_norm hg2.1).1 hg2).congr
        (hgk.mono fun z hz => by simp only [hz]))
    refine Lp.ext ?_
    filter_upwards [hgk, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz h0
    simpa [hk2, h0] using hz
  intro x
  have := Submodule.topologicalClosure_eq_top_iff.2 hbot
  have hx : x ∈ (LinearMap.range wirtingerBarLp).topologicalClosure := this ▸ Submodule.mem_top
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hx

/-- The isometry of `L²` taking `∂̄φ` to `∂φ`. -/
def beurlingTransform : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  wirtingerLp.extendOfNorm wirtingerBarLp

/-- The transform takes `∂̄φ` to `∂φ`. -/
theorem beurlingTransform_wirtingerBarLp (φ : testFunctions) :
    beurlingTransform (wirtingerBarLp φ) = wirtingerLp φ :=
  LinearMap.extendOfNorm_eq denseRange_wirtingerBarLp
    ⟨1, fun ψ => by rw [one_mul, norm_wirtingerLp]⟩ φ

/-- The transform does not increase norms. -/
theorem norm_beurlingTransform_le (v : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖beurlingTransform v‖ ≤ ‖v‖ := by
  simpa [beurlingTransform] using LinearMap.norm_extendOfNorm_apply_le denseRange_wirtingerBarLp 1
    (fun ψ => by rw [one_mul, norm_wirtingerLp]) v

/-- The integral of the norm over a set of finite measure is at most the square root of the
measure times the norm in `L²`. -/
theorem setIntegral_norm_le {f : ℂ → ℂ} (hf : MemLp f 2 volume) {S : Set ℂ}
    (hS : volume S ≠ ⊤) : ∫ z in S, ‖f z‖ ≤ Real.sqrt (volume.real S) * ‖hf.toLp f‖ := by
  rw [integral_norm_eq_lintegral_enorm hf.1.restrict,
    ← (eLpNorm_one_eq_lintegral_enorm : eLpNorm f 1 (volume.restrict S) = _),
    Lp.norm_toLp, Real.sqrt_eq_rpow, measureReal_def, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS) hf.eLpNorm_ne_top) ?_
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hf.1.restrict).trans ?_
  rw [Measure.restrict_apply_univ, mul_comm]
  have he : (1 : ℝ) / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal = 1 / 2 := by norm_num
  rw [he]
  exact mul_le_mul' le_rfl (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- **Approximate solutions of the Beltrami equation.**  For `|μ| ≤ ε ≤ 1/2` there are test
functions `φ n` whose derivatives are `O(ε)` in `L¹(S)`, form Cauchy sequences there
and satisfy `∂̄(φ n) - μ (1 + ∂(φ n)) → 0` there. -/
theorem exists_seq_almost_beltrami {μ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
    (hμ : AEStronglyMeasurable μ volume) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hbound : ∀ z, ‖μ z‖ ≤ ε) (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    ∃ φ : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ n, ∫ z in S, ‖wirtinger (φ n) z‖ ≤
          2 * ε * volume.real S + Real.sqrt (volume.real S) / (n + 1)) ∧
      (∀ n, ∫ z in S, ‖wirtingerBar (φ n) z‖ ≤
          2 * ε * volume.real S + Real.sqrt (volume.real S) / (n + 1)) ∧
      (∀ m n, ∫ z in S, ‖wirtinger (φ m) z - wirtinger (φ n) z‖ ≤
          Real.sqrt (volume.real S) * (1 / (m + 1) + 1 / (n + 1))) ∧
      (∀ m n, ∫ z in S, ‖wirtingerBar (φ m) z - wirtingerBar (φ n) z‖ ≤
          Real.sqrt (volume.real S) * (1 / (m + 1) + 1 / (n + 1))) ∧
      Tendsto (fun n => ∫ z in S, ‖wirtingerBar (φ n) z - μ z * (1 + wirtinger (φ n) z)‖)
        atTop (𝓝 0) := by
  set one : Lp ℂ 2 (volume : Measure ℂ) := indicatorConstLp 2 hS hfin 1
  have hmul : ∀ f : Lp ℂ 2 (volume : Measure ℂ), MemLp (fun z => μ z * (one + f : Lp ℂ 2 _) z) 2
      volume := fun f => (Lp.memLp (one + f)).of_le_mul (hμ.mul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _))
  set T : Lp ℂ 2 (volume : Measure ℂ) → Lp ℂ 2 (volume : Measure ℂ) :=
    fun f => (hmul (beurlingTransform f)).toLp _ with hT
  have hTsub : ∀ f g, ‖T f - T g‖ ≤ ε * ‖f - g‖ := by
    intro f g
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_beurlingTransform_le (f - g)) hε₀)
    rw [map_sub]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (T f) (T g), (hmul (beurlingTransform f)).coeFn_toLp,
      (hmul (beurlingTransform g)).coeFn_toLp,
      Lp.coeFn_sub (beurlingTransform f) (beurlingTransform g),
      Lp.coeFn_add one (beurlingTransform f), Lp.coeFn_add one (beurlingTransform g)]
      with z h1 h2 h3 h4 h5 h6
    simp only [hT, Pi.sub_apply, Pi.add_apply] at h1 h4 h5 h6 ⊢
    rw [h1, h2, h3, h4, h5, h6, ← mul_sub, norm_mul, add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)
  have hc : ContractingWith ⟨ε, hε₀⟩ T :=
    ⟨show ε < 1 by linarith, LipschitzWith.of_dist_le_mul fun f g => by
      simpa [dist_eq_norm, NNReal.coe_mk] using! hTsub f g⟩
  obtain ⟨v, hv⟩ : ∃ v, T v = v := ⟨_, hc.fixedPoint_isFixedPt⟩
  have hone : ‖one‖ = Real.sqrt (volume.real S) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      Real.sqrt_eq_rpow]
    norm_num
  have hvn : ‖v‖ ≤ 2 * ε * Real.sqrt (volume.real S) := by
    have h1 : ‖T v‖ ≤ ε * ‖one + beurlingTransform v‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(hmul (beurlingTransform v)).coeFn_toLp] with z hz
      simp only [hT]
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)
    rw [hv] at h1
    have h2 := mul_le_mul_of_nonneg_left ((norm_add_le one (beurlingTransform v)).trans
      (add_le_add hone.le (norm_beurlingTransform_le v))) hε₀
    nlinarith [norm_nonneg v]
  choose φ hφ using fun n : ℕ => denseRange_wirtingerBarLp.exists_dist_lt v
    (show (0 : ℝ) < 1 / (n + 1) by positivity)
  have hbar : ∀ n, ‖wirtingerBarLp (φ n) - v‖ ≤ 1 / (n + 1) := fun n => by
    rw [← dist_eq_norm, dist_comm]; exact (hφ n).le
  have hA : volume.real S = Real.sqrt (volume.real S) * Real.sqrt (volume.real S) :=
    (Real.mul_self_sqrt measureReal_nonneg).symm
  have hnorm : ∀ n, ‖wirtingerBarLp (φ n)‖ ≤ 2 * ε * Real.sqrt (volume.real S) + 1 / (n + 1) :=
    fun n => by
      linarith [norm_le_norm_add_norm_sub' (wirtingerBarLp (φ n)) v, hbar n, hvn]
  have hdiff : ∀ m n, ‖wirtingerBarLp (φ m - φ n)‖ ≤ 1 / (m + 1) + 1 / (n + 1) := fun m n => by
    rw [map_sub]
    calc ‖wirtingerBarLp (φ m) - wirtingerBarLp (φ n)‖
        = ‖(wirtingerBarLp (φ m) - v) - (wirtingerBarLp (φ n) - v)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖wirtingerBarLp (φ m) - v‖ + ‖wirtingerBarLp (φ n) - v‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hbar m) (hbar n)
  have hsmall : ∀ n (c : ℝ), ‖wirtingerBarLp (φ n)‖ ≤ 2 * ε * Real.sqrt (volume.real S) + c →
      Real.sqrt (volume.real S) * ‖wirtingerBarLp (φ n)‖ ≤
        2 * ε * volume.real S + Real.sqrt (volume.real S) * c := fun n c h => by
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
    linear_combination (-(2 * ε)) * hA
  have hpw : ∀ m n, ∀ z, wirtinger ((φ m - φ n : testFunctions) : ℂ → ℂ) z =
      wirtinger (φ m : ℂ → ℂ) z - wirtinger (φ n : ℂ → ℂ) z ∧
      wirtingerBar ((φ m - φ n : testFunctions) : ℂ → ℂ) z =
      wirtingerBar (φ m : ℂ → ℂ) z - wirtingerBar (φ n : ℂ → ℂ) z := fun m n z => by
    have h := wirtinger_add (differentiableAt_testFunctions (φ m - φ n) z)
      (differentiableAt_testFunctions (φ n) z)
    have he : (fun w => ((φ m - φ n : testFunctions) : ℂ → ℂ) w + (φ n : ℂ → ℂ) w) =
        (φ m : ℂ → ℂ) := by funext w; simp
    rw [he] at h
    exact ⟨(sub_eq_of_eq_add h.1).symm, (sub_eq_of_eq_add h.2).symm⟩
  refine ⟨fun n => φ n, fun n => (φ n).2, fun n => ?_, fun n => ?_, fun m n => ?_, fun m n => ?_,
    ?_⟩
  · refine ((setIntegral_norm_le (memLp_wirtinger (φ n)).1 hfin).trans ?_)
    rw [show ‖(memLp_wirtinger (φ n)).1.toLp _‖ = ‖wirtingerBarLp (φ n)‖ from norm_wirtingerLp _,
      div_eq_mul_one_div (Real.sqrt _)]
    exact hsmall n _ (hnorm n)
  · refine ((setIntegral_norm_le (memLp_wirtinger (φ n)).2 hfin).trans ?_)
    rw [div_eq_mul_one_div (Real.sqrt _)]
    exact hsmall n _ (hnorm n)
  · simp only [← fun z => (hpw m n z).1]
    refine (setIntegral_norm_le (memLp_wirtinger (φ m - φ n)).1 hfin).trans ?_
    rw [show ‖(memLp_wirtinger (φ m - φ n)).1.toLp _‖ = ‖wirtingerBarLp (φ m - φ n)‖ from
      norm_wirtingerLp _]
    exact mul_le_mul_of_nonneg_left (hdiff m n) (Real.sqrt_nonneg _)
  · simp only [← fun z => (hpw m n z).2]
    exact (setIntegral_norm_le (memLp_wirtinger (φ m - φ n)).2 hfin).trans
      (mul_le_mul_of_nonneg_left (hdiff m n) (Real.sqrt_nonneg _))
  · have hd : ∀ n, ‖wirtingerBarLp (φ n) - T (wirtingerBarLp (φ n))‖ ≤ 2 / (n + 1) := fun n => by
      calc ‖wirtingerBarLp (φ n) - T (wirtingerBarLp (φ n))‖
          = ‖(wirtingerBarLp (φ n) - v) + (T v - T (wirtingerBarLp (φ n)))‖ := by
            rw [hv, sub_add_sub_cancel]
        _ ≤ ‖wirtingerBarLp (φ n) - v‖ + ε * ‖v - wirtingerBarLp (φ n)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (hTsub _ _))
        _ ≤ 2 / (n + 1) := by
            rw [norm_sub_rev v]
            have := mul_le_mul (hε.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) (hbar n) (norm_nonneg _)
              zero_le_one
            linarith [hbar n, show (2 : ℝ) / (n + 1) = 1 / (n + 1) + 1 * (1 / (n + 1)) by ring]
    have h0 : Tendsto (fun n : ℕ => Real.sqrt (volume.real S) * (2 / (n + 1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (Real.sqrt (volume.real S) * 2)
    refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) h0
    have hm : MemLp (fun z => (wirtingerBarLp (φ n) - T (wirtingerBarLp (φ n)) : Lp ℂ 2 _) z) 2
        volume := Lp.memLp _
    refine le_trans (le_of_eq ?_) ((setIntegral_norm_le hm hfin).trans
      (mul_le_mul_of_nonneg_left ((by rw [Lp.toLp_coeFn]; exact hd n)) (Real.sqrt_nonneg _)))
    refine setIntegral_congr_ae hS ?_
    filter_upwards [Lp.coeFn_sub (wirtingerBarLp (φ n)) (T (wirtingerBarLp (φ n))),
      (memLp_wirtinger (φ n)).2.coeFn_toLp, (memLp_wirtinger (φ n)).1.coeFn_toLp,
      (hmul (beurlingTransform (wirtingerBarLp (φ n)))).coeFn_toLp,
      Lp.coeFn_add one (beurlingTransform (wirtingerBarLp (φ n))),
      (indicatorConstLp_coeFn : ⇑one =ᵐ[volume] S.indicator fun _ => (1 : ℂ))]
      with z h1 h2 h3 h4 h5 h6 hz
    simp only [hT, Pi.sub_apply, Pi.add_apply, beurlingTransform_wirtingerBarLp] at h1 h4 h5 ⊢
    rw [h1, h4, h5, h6, indicator_of_mem hz]
    exact (congrArg₂ (fun a b => ‖a - μ z * (1 + b)‖) h2 h3).symm

end StableMappingClass.Moduli
