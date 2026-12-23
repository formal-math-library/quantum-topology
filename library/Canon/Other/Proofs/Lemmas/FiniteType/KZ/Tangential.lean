import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentExp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tangential solutions at a simple pole

For `ω t = t⁻¹ • C + R t`, with `R` bounded near zero, there is exactly one solution `G` of
`G' = ω G` with `t ^ (-C) G t → 1` as `t` tends to zero from the right.
-/

noncomputable section

open Set Filter Topology NormedSpace MeasureTheory

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {I : Submodule ℂ 𝔸} {n : ℕ}

/-- The element `t ^ C`. -/
def logExp (C : 𝔸) (t : ℝ) : 𝔸 := exp ((Real.log t : ℂ) • C)

/-- The coefficient with a simple pole of residue `C` at zero and regular part `R`. -/
def poleCoeff (C : 𝔸) (R : ℝ → 𝔸) (t : ℝ) : 𝔸 := (t : ℂ)⁻¹ • C + R t

/-- `G` solves the equation with a simple pole on `(0, b)` and is asymptotic to `t ^ C` at zero. -/
def IsTangentialSolution (C : 𝔸) (R G : ℝ → 𝔸) (b : ℝ) : Prop :=
  IsSolutionOn (poleCoeff C R) G (Ioo 0 b) ∧
    Tendsto (fun t => logExp (-C) t * G t) (𝓝[>] 0) (𝓝 1)

/-- The regular part conjugated by `t ^ C`. -/
def logConj (C : 𝔸) (R : ℝ → 𝔸) (t : ℝ) : 𝔸 := logExp (-C) t * R t * logExp C t

variable {C : 𝔸} {R G Y : ℝ → 𝔸} {b : ℝ}

theorem logExp_one (C : 𝔸) : logExp C 1 = 1 := by simp [logExp]

theorem logExp_neg_eq (C : 𝔸) (t : ℝ) : logExp (-C) t = exp (-(Real.log t : ℂ) • C) := by
  simp [logExp]

variable [CompleteSpace 𝔸]

theorem logExp_neg_mul (C : 𝔸) (t : ℝ) : logExp (-C) t * logExp C t = 1 := by
  rw [logExp_neg_eq]; exact exp_neg_smul_mul C _

theorem logExp_mul_neg (C : 𝔸) (t : ℝ) : logExp C t * logExp (-C) t = 1 := by
  rw [logExp_neg_eq]; exact exp_smul_mul_neg C _

theorem continuousAt_logExp (C : 𝔸) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (logExp C) t :=
  (hasDerivAt_exp_smul C (Real.hasDerivAt_log ht).ofReal_comp).continuousAt

omit [CompleteSpace 𝔸] in
theorem logExp_gauge (t : ℝ) :
    exp (-(Real.log t : ℂ) • C) * (poleCoeff C R t - ((t⁻¹ : ℝ) : ℂ) • C) *
      exp ((Real.log t : ℂ) • C) = logConj C R t := by
  simp [logConj, poleCoeff, logExp]

theorem IsSolutionOn.logGauge (h : IsSolutionOn (poleCoeff C R) G (Ioo 0 b)) :
    IsSolutionOn (logConj C R) (fun t => logExp (-C) t * G t) (Ioo 0 b) := fun t ht => by
  have := h.gauge (C := C) (fun u hu => (Real.hasDerivAt_log hu.1.ne').ofReal_comp) t ht
  simp only [logExp_gauge] at this
  simpa [logExp] using this

theorem logConj_mem (h : IsNilpotentSpace I n) (hC : C ∈ I) {t : ℝ} (hR : R t ∈ I) :
    logConj C R t ∈ I := by
  simpa [logConj, logExp] using h.exp_conj_mem hC (-(Real.log t : ℂ)) (Real.log t : ℂ) hR

omit [CompleteSpace 𝔸] in
theorem poleCoeff_mem (hC : C ∈ I) {t : ℝ} (hR : R t ∈ I) : poleCoeff C R t ∈ I :=
  I.add_mem (I.smul_mem _ hC) hR

theorem continuousOn_logConj {s : Set ℝ} (hs : ∀ t ∈ s, t ≠ 0) (hR : ContinuousOn R s) :
    ContinuousOn (logConj C R) s := by
  have h := fun D : 𝔸 => fun t ht => (continuousAt_logExp D (hs t ht)).continuousWithinAt (s := s)
  exact ((show ContinuousOn (logExp (-C)) s from h (-C)).mul hR).mul (h C)

theorem intervalIntegrable_logConj (h : IsNilpotentSpace I n) (hC : C ∈ I)
    (hR : ContinuousOn R (Ico 0 b)) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    IntervalIntegrable (logConj C R) volume 0 t := by
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_logConj_le hC
  set c := min t 1
  have hc0 : 0 < c := lt_min ht.1 one_pos
  have hsub : Icc 0 c ⊆ Ico 0 b := fun u hu => ⟨hu.1, (hu.2.trans (min_le_left _ _)).trans_lt ht.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hR.mono hsub)
  refine IntervalIntegrable.trans (b := c) ?_ ?_
  · refine IntervalIntegrable.mono_fun'
      ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul
        (K * max M 0)) ?_ ?_
    · rw [uIoc_of_le hc0.le]
      exact ((continuousOn_logConj (fun u hu => hu.1.ne') (hR.mono
        (Ioc_subset_Icc_self.trans hsub))).aestronglyMeasurable measurableSet_Ioc)
    · rw [uIoc_of_le hc0.le]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      refine (le_of_eq ?_).trans ((hK u hu.1 (hu.2.trans (min_le_right _ _)) (R u)).trans ?_)
      · simp [logConj, logExp]
      · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.1.le _)
        exact mul_le_mul_of_nonneg_left
          ((hM u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)) hK0
  · refine (continuousOn_logConj (fun u hu => ?_) (hR.mono fun u hu => ?_)).intervalIntegrable
      <;> rw [uIcc_of_le (min_le_left _ _)] at hu
    · exact (hc0.trans_le hu.1).ne'
    · exact ⟨hc0.le.trans hu.1, hu.2.trans_lt ht.2⟩

theorem exists_isTangentialSolution (h : IsNilpotentSpace I n) (hb : 0 < b) (hC : C ∈ I)
    (hR : ContinuousOn R (Ico 0 b)) (hmem : ∀ t ∈ Ioo 0 b, R t ∈ I) :
    ∃ G, IsTangentialSolution C R G b := by
  obtain ⟨Q, hQ, hlim, -⟩ := exists_solution h.pow_eq_bot
    (continuousOn_logConj (C := C) (fun u hu => hu.1.ne') (hR.mono Ioo_subset_Ico_self))
    (fun t ht => logConj_mem h hC (hmem t ht)) (left_mem_Icc.2 hb.le)
    fun t ht => intervalIntegrable_logConj h hC hR ht
  refine ⟨fun t => logExp C t * Q t, ?_, ?_⟩
  · refine IsSolutionOn.ungauge (C := C) (fun t ht => ?_)
      fun u hu => (Real.hasDerivAt_log hu.1.ne').ofReal_comp
    simp only [logExp_gauge]
    exact hQ t ht
  · rw [nhdsWithin_Ioo_eq_nhdsGT hb] at hlim
    simpa [← mul_assoc, logExp_neg_mul] using hlim

namespace IsTangentialSolution

theorem logExp_neg_mul_isSolutionOn (hG : IsTangentialSolution C R G b) :
    IsSolutionOn (logConj C R) (fun t => logExp (-C) t * G t) (Ioo 0 b) :=
  hG.1.logGauge

theorem eqOn (h : IsNilpotentSpace I n) (hC : C ∈ I) (hmem : ∀ t ∈ Ioo 0 b, R t ∈ I)
    (hG : IsTangentialSolution C R G b) (hY : IsTangentialSolution C R Y b) :
    EqOn G Y (Ioo 0 b) := fun t ht => by
  have hb : 0 < b := ht.1.trans ht.2
  have := hG.logExp_neg_mul_isSolutionOn.eqOn h.pow_eq_bot hY.logExp_neg_mul_isSolutionOn
    (fun u hu => logConj_mem h hC (hmem u hu)) isOpen_Ioo isPreconnected_Ioo
    (l := 𝓝[>] 0) (Ioo_mem_nhdsGT hb) hG.2 hY.2 ht
  simpa [← mul_assoc, logExp_mul_neg] using congrArg (logExp C t * ·) this

/-- The distance of `t ^ (-C) G t` from one is at most a multiple of the square root of `t`. -/
theorem exists_norm_sub_one_le (h : IsNilpotentSpace I n) (hC : C ∈ I) (M : ℝ) :
    ∃ K, ∀ (R G : ℝ → 𝔸) (b t : ℝ), ContinuousOn R (Ico 0 b) → (∀ u ∈ Ioo 0 b, R u ∈ I) →
      IsTangentialSolution C R G b → t ∈ Ioo 0 b → t ≤ 1 → (∀ u ∈ Ioc 0 t, ‖R u‖ ≤ M) →
        ‖logExp (-C) t * G t - 1‖ ≤ K * Real.sqrt t := by
  obtain ⟨L, hL0, hL⟩ := h.exists_norm_logConj_le hC
  set c := 2 * (L * max M 0) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * (∑ k ∈ Finset.range n, c ^ k) * ‖(1 : 𝔸)‖, fun R G b t hR hmem hG ht ht1 hM => ?_⟩
  have hb : 0 < b := ht.1.trans ht.2
  obtain ⟨Q, hQ, hlim, hbound⟩ := exists_solution h.pow_eq_bot
    (continuousOn_logConj (C := C) (fun u hu => hu.1.ne') (hR.mono Ioo_subset_Ico_self))
    (fun u hu => logConj_mem h hC (hmem u hu)) (left_mem_Icc.2 hb.le)
    fun u hu => intervalIntegrable_logConj h hC hR hu
  rw [nhdsWithin_Ioo_eq_nhdsGT hb] at hlim
  have heq := hG.logExp_neg_mul_isSolutionOn.eqOn h.pow_eq_bot hQ
    (fun u hu => logConj_mem h hC (hmem u hu)) isOpen_Ioo isPreconnected_Ioo
    (l := 𝓝[>] 0) (Ioo_mem_nhdsGT hb) hG.2 hlim ht
  simp only [] at heq
  rw [heq]
  refine (hbound t ht ht.1.le).trans ?_
  set x := ∫ v in (0 : ℝ)..t, ‖logConj C R v‖
  have hx0 : 0 ≤ x := intervalIntegral.integral_nonneg ht.1.le fun u _ => norm_nonneg _
  have hx : x ≤ c * Real.sqrt t := by
    have hg : IntervalIntegrable (fun u => L * max M 0 * u ^ (-(1 / 2) : ℝ)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    refine (intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
      (intervalIntegrable_logConj h hC hR ht).norm hg fun u hu => ?_).trans ?_
    · refine (le_of_eq ?_).trans ((hL u hu.1 (hu.2.le.trans ht1) (R u)).trans ?_)
      · simp [logConj, logExp]
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hM u ⟨hu.1, hu.2.le⟩).trans (le_max_left _ _)) hL0) (Real.rpow_nonneg hu.1.le _)
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        Real.sqrt_eq_rpow, hc]
      rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
      exact le_of_eq (by ring)
  have hxc : x ≤ c := hx.trans (mul_le_of_le_one_right hc0 (Real.sqrt_le_one.2 ht1))
  calc (∑ k ∈ Finset.range n, x ^ (k + 1)) * ‖(1 : 𝔸)‖
      ≤ (c * Real.sqrt t * ∑ k ∈ Finset.range n, c ^ k) * ‖(1 : 𝔸)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [Finset.mul_sum, pow_succ']
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul hx (pow_le_pow_left₀ hx0 hxc k) (by positivity) (by positivity)
    _ = _ := by ring

theorem isUnit (h : IsNilpotentSpace I n) (hC : C ∈ I) (hR : ContinuousOn R (Ico 0 b))
    (hmem : ∀ t ∈ Ioo 0 b, R t ∈ I) (hG : IsTangentialSolution C R G b) {t : ℝ}
    (ht : t ∈ Ioo 0 b) : IsUnit (G t) := by
  have hb : 0 < b := ht.1.trans ht.2
  obtain ⟨s, hs, hu⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT hb) fun x hx => hx).and
    (hG.2.eventually (Units.isOpen.mem_nhds isUnit_one))).exists
  have hGs : IsUnit (G s) := by
    have := (isUnit_exp_smul C (Real.log s : ℂ)).mul hu
    rwa [show exp ((Real.log s : ℂ) • C) = logExp C s from rfl, ← mul_assoc, logExp_mul_neg,
      one_mul] at this
  refine hG.1.isUnit h.pow_eq_bot ?_ (fun u hu => poleCoeff_mem hC (hmem u hu)) hs hGs ht
  exact (((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu => by simpa using hu.1.ne').smul
    continuousOn_const).add (hR.mono Ioo_subset_Ico_self))

end IsTangentialSolution

end Canon.NilpotentODE
