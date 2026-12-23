/-
The limit of `R g` along a pinched flow.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.Comparable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The metric `R g` has a limit at the final time

* `Riemannian.Global.IsPinchedFlow.integrableOn_rpow_scal`: `R^(1-d/2)` is integrable in time at
  each point.
* `Riemannian.Global.IsPinchedFlow.exists_comparable_of_bounds`: the scalar curvature is comparable at all
  points and tends to infinity, and `R g` is equivalent to the initial metric.
* `Riemannian.Global.IsPinchedFlow.exists_tendstoUniformlyOn_of_bounds`: in each chart `R g` converges
  uniformly on compact sets.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- The norm of a symmetric bilinear form is bounded by its values on the diagonal. -/
theorem opNorm_le_of_abs_apply_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, |B v v| ≤ b * ‖v‖ ^ 2) : ‖B‖ ≤ 2 * b := by
  have key : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → |B v w| ≤ 2 * b := by
    intro v w hv hw
    have e : B v w = (B (v + w) (v + w) - B (v - w) (v - w)) / 4 := by
      simp [map_add, map_sub, hs w v]
      ring
    have h1 : ‖v + w‖ ^ 2 ≤ 4 := by nlinarith [norm_add_le v w, norm_nonneg (v + w)]
    have h2 : ‖v - w‖ ^ 2 ≤ 4 := by nlinarith [norm_sub_le v w, norm_nonneg (v - w)]
    rw [e, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4), div_le_iff₀ four_pos]
    have := abs_sub (B (v + w) (v + w)) (B (v - w) (v - w))
    have h3 := h (v + w)
    have h4 := h (v - w)
    nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 hb]
  refine B.opNorm_le_bound₂ (by positivity) fun v w => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h5 := key (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (norm_smul_inv_norm hv) (norm_smul_inv_norm hw)
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h5
  rw [Real.norm_eq_abs]
  field_simp at h5
  linarith

namespace Global.IsPinchedFlow

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C C₁ : ℝ}

/-- At each point `R^(1-d/2)` is integrable up to the final time. -/
theorem integrableOn_rpow_scal (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁)
    (hT : 0 < T) (x : M) :
    IntegrableOn (fun t => scal (g t) x ^ (1 - d / 2)) (Ico 0 T) := by
  obtain ⟨C₀, hC₀, hΦ⟩ := h.exists_potential hb
  obtain ⟨hΦd, hΦc, hΦs⟩ := hΦ x
  set Φ := SmoothLimit.powerPotential (d / 2) C₀ (fun s => scal (g s) x)
  set f : ℝ → ℝ := fun t => scal (g t) x ^ (1 - d / 2)
  have hfc : ContinuousOn f (Ico 0 T) :=
    (h.continuousOn_scal x).rpow_const fun t ht => Or.inl (h.scal_pos ht x).ne'
  set B := 6 / d * ρ ^ (-(d / 2)) + C₀ * T
  rw [integrableOn_Ico_iff_integrableOn_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo]
  let a : ℕ → ℝ := fun i => T / (i + 3)
  have ha0 : ∀ i, 0 < a i := fun i => by positivity
  have ha2 : ∀ i, a i < T - a i := fun i => by
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    have h3 : a i * ((i : ℝ) + 3) = T := div_mul_cancel₀ _ (by positivity)
    nlinarith [ha0 i]
  have hat : Tendsto a atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsub : ∀ i, Icc (a i) (T - a i) ⊆ Ico 0 T := fun i t ht =>
    ⟨(ha0 i).le.trans ht.1, by linarith [ht.2, ha0 i]⟩
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := B) (l := atTop) (a := a)
    (b := fun i => T - a i) (fun i => ((hfc.mono (hsub i)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    hat (by simpa using hat.const_sub T) (Eventually.of_forall fun i => ?_)
  have hint : IntegrableOn (fun t => ‖f t‖) (Icc (a i) (T - a i)) :=
    ((hfc.mono (hsub i)).norm).integrableOn_Icc
  choose D hD hDle using fun t (ht : t ∈ Ioo 0 T) => hΦd t ht
  have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := Φ)
    (g' := fun t => if ht : t ∈ Ioo 0 T then D t ht else 0) (φ := fun t => ‖f t‖) (ha2 i).le
    (hΦc.mono (hsub i)) (fun t ht => ?_) hint (fun t ht => ?_)
  · rw [← intervalIntegral.integral_of_le (ha2 i).le]
    refine hle.trans ((hΦs (a i) (hsub i (left_mem_Icc.2 (ha2 i).le)) (T - a i)
      ⟨(ha2 i).le, by linarith [ha0 i]⟩).trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h.rho_pos
      (h.rho_le_scal _ (hsub i (left_mem_Icc.2 (ha2 i).le)) x)
      (by linarith [h.exponent_pos])) (div_nonneg (by norm_num) h.exponent_pos.le))
      (mul_le_mul_of_nonneg_left (by linarith [ha0 i]) hC₀)
  all_goals have ht' : t ∈ Ioo 0 T := ⟨(ha0 i).trans ht.1, by linarith [ht.2, ha0 i]⟩
  all_goals simp only [dif_pos ht']
  · exact (hD t ht').hasDerivWithinAt
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (h.scal_pos ⟨ht'.1.le, ht'.2⟩ x).le _)]
    exact hDle t ht'

/-- The scalar curvature tends to infinity and is comparable at all points, and `R g` is
equivalent to the initial metric. -/
theorem exists_comparable_of_bounds [CompactSpace M] [PreconnectedSpace M]
    (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) (hT : 0 < T)
    (hblow : ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, B < curvatureNorm (g t) x) (x₀ : M) :
    Tendsto (fun t => scal (g t) x₀) (𝓝[<] T) atTop ∧
    IntegrableOn (fun t => scal (g t) x₀ ^ (1 - d / 2)) (Ico 0 T) ∧
    ∃ C' > 0, ∀ t ∈ Ico 0 T, ∀ x, C'⁻¹ * scal (g t) x₀ ≤ scal (g t) x ∧
      scal (g t) x ≤ C' * scal (g t) x₀ ∧
      ∀ v, C'⁻¹ * (g 0).inner x v v ≤ scal (g t) x * (g t).inner x v v ∧
        scal (g t) x * (g t).inner x v v ≤ C' * (g 0).inner x v v := by
  refine ⟨tendsto_atTop.2 fun B => (h.exists_forall_le_scal hb hT hblow B).mono fun t ht => ht x₀,
    h.integrableOn_rpow_scal hb hT x₀, ?_⟩
  obtain ⟨K, hK⟩ := h.exists_scal_comparable hb
  obtain ⟨L, hL⟩ := h.exists_inner_comparable hb
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_scal (g 0)).continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hρ := h.rho_pos
  set C' := Real.exp K + Real.exp L * |A| + Real.exp L / ρ with hC'
  have e1 : Real.exp K ≤ C' := by
    have : 0 ≤ Real.exp L * |A| + Real.exp L / ρ := by positivity
    linarith
  have e2 : Real.exp L * |A| ≤ C' := by
    have : 0 ≤ Real.exp K + Real.exp L / ρ := by positivity
    linarith
  have e3 : Real.exp L / ρ ≤ C' := by
    have : 0 ≤ Real.exp K + Real.exp L * |A| := by positivity
    linarith
  have hC0 : 0 < C' := (Real.exp_pos K).trans_le e1
  refine ⟨C', hC0, fun t ht x => ⟨?_, ?_, fun v => ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC0]
    exact (hK t ht x₀ x).trans (mul_le_mul_of_nonneg_right e1 (h.scal_pos ht x).le)
  · exact (hK t ht x x₀).trans (mul_le_mul_of_nonneg_right e1 (h.scal_pos ht x₀).le)
  have hG : 0 ≤ (g 0).inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [by simp, ((g 0).pos x v hv).le]
  obtain ⟨hL1, hL2⟩ := hL t ht x v
  constructor
  · rw [inv_mul_le_iff₀ hC0]
    have hGt : 0 ≤ scal (g t) x * (g t).inner x v v := by
      rcases eq_or_ne v 0 with rfl | hv
      exacts [by simp, (mul_pos (h.scal_pos ht x) ((g t).pos x v hv)).le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e3 hGt)
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [mul_le_mul_of_nonneg_right (h.rho_le_scal 0 h0 x) hG]
  · refine hL1.trans ?_
    have hAx : scal (g 0) x ≤ |A| :=
      ((le_abs_self _).trans (hA x (mem_univ _))).trans (le_abs_self A)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAx (Real.exp_pos L).le) hG,
      mul_le_mul_of_nonneg_right e2 hG]

/-- In each chart `R g` converges uniformly on compact sets at the final time. -/
theorem exists_tendstoUniformlyOn_of_bounds [CompactSpace M] [PreconnectedSpace M]
    (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) (hT : 0 < T)
    (hblow : ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, B < curvatureNorm (g t) x) :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, ∃ H, ∀ K ⊆ e.target, IsCompact K →
      TendstoUniformlyOn
        (fun t y => scal (g t) (e.symm y) • chartMetric (g t).inner e y) H (𝓝[<] T) K := by
  intro e he
  set F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun t y => scal (g t) (e.symm y) • chartMetric (g t).inner e y
  suffices hC : ∀ K ⊆ e.target, IsCompact K → UniformCauchySeqOn F (𝓝[<] T) K from
    ⟨fun y => limUnder (𝓝[<] T) (F · y), fun K hKU hK =>
      (hC K hKU hK).tendstoUniformlyOn_of_tendsto fun y hy =>
        tendsto_nhds_limUnder (CompleteSpace.complete ((hC K hKU hK).cauchy_map hy))⟩
  intro K hKU hK
  obtain ⟨C₀, hC₀, hΦ⟩ := h.exists_potential hb
  obtain ⟨L, hL⟩ := h.exists_inner_comparable hb
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (((contDiffOn_comp_symm he (contMDiff_scal (g 0))).continuousOn.smul
      (contDiffOn_chartMetric (g 0) he).continuousOn).mono hKU)
  set c := |C₁| + 2 * √|C| with hc
  set b := c * (Real.exp L * |A|)
  have hb0 : 0 ≤ 2 * b := by positivity
  choose hΦd hΦc hΦs using hΦ
  choose D hD hDle using hΦd
  have hhalf : ∀ t ∈ Ico (T / 2) T, t ∈ Ioo 0 T := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hFd : ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ∃ F', HasDerivAt (fun s => F s y) F' t ∧
      ‖F'‖ ≤ 2 * b * scal (g t) (e.symm y) ^ (1 - d / 2) := by
    intro t ht y hy
    have ht' := hhalf t ht
    have hyU := hKU hy
    obtain ⟨D', hD', -⟩ := hb.deriv t ht' (e.symm y)
    have hF := h.flow.isFlowOn_chart he
    have hline : HasDerivAt (fun s : ℝ => (s, y))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    have hjoint : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => chartMetric (g p.1).inner e p.2) (t, y) :=
      (hF.contDiffOn.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht'.1 ht'.2)
        (e.open_target.mem_nhds hyU))).differentiableAt (by simp)
    have hGd := hjoint.hasFDerivAt.comp_hasDerivAt t hline
    have hGs : DifferentiableAt ℝ (fun s => chartMetric (g s).inner e y) t := hGd.differentiableAt
    have hFy : HasDerivAt (fun s => F s y) _ t := hD'.smul hGs.hasDerivAt
    refine ⟨_, hFy, ?_⟩
    set F' := scal (g t) (e.symm y) • deriv (fun s => chartMetric (g s).inner e y) t +
      D' • chartMetric (g t).inner e y
    have happ : ∀ v w, HasDerivAt (fun s => F s y v w) (F' v w) t := fun v w => by
      simpa using (hFy.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
    have hR : 0 ≤ scal (g t) (e.symm y) ^ (1 - d / 2) :=
      Real.rpow_nonneg (h.scal_pos ⟨ht'.1.le, ht'.2⟩ _).le _
    rw [mul_assoc]
    refine opNorm_le_of_abs_apply_self_le F' (fun v w => ?_) (by positivity) fun v => ?_
    · refine (happ v w).unique ((happ w v).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      exact congrArg (scal (g s) (e.symm y) * ·) ((hF.isMetricOn s).symm y v w)
    obtain ⟨E, hE, hEle⟩ := h.hasDerivAt_scal_mul_inner hb ht' (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y v)
    rw [(happ v v).unique hE]
    refine hEle.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left ((hL t ⟨ht'.1.le, ht'.2⟩ _ _).1)
      (mul_nonneg (by positivity) hR)) ?_
    have h0 : scal (g 0) (e.symm y) * chartMetric (g 0).inner e y v v ≤ |A| * ‖v‖ ^ 2 := by
      refine (le_abs_self _).trans ?_
      change ‖(scal (g 0) (e.symm y) • chartMetric (g 0).inner e y) v v‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hA y hy).trans (le_abs_self A)) (by positivity)
    calc _ ≤ c * scal (g t) (e.symm y) ^ (1 - d / 2) * (Real.exp L * (|A| * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (Real.exp_pos L).le)
            (mul_nonneg (by positivity) hR)
      _ = _ := by ring
  choose F' hF' hF'le using hFd
  classical
  refine SmoothLimit.uniformCauchySeqOn_of_dominated (T := T) (a := T / 2) (f := F)
    (f' := fun t y => if ht : t ∈ Ico (T / 2) T ∧ y ∈ K then F' t ht.1 y ht.2 else 0)
    (Φ := fun t y => 2 * b * SmoothLimit.powerPotential (d / 2) C₀
      (fun s => scal (g s) (e.symm y)) t)
    (Φ' := fun t y => if ht : t ∈ Ico (T / 2) T then
      2 * b * D (e.symm y) t (hhalf t ht) else 0) ?_ ?_ ?_ ?_
  · intro t ht y hy
    simp only [dif_pos (show t ∈ Ico (T / 2) T ∧ y ∈ K from ⟨ht, hy⟩)]
    exact hF' t ht y hy
  · intro t ht y hy
    simp only [dif_pos ht]
    exact (hD (e.symm y) t (hhalf t ht)).const_mul _
  · intro t ht y hy
    simp only [dif_pos (show t ∈ Ico (T / 2) T ∧ y ∈ K from ⟨ht, hy⟩), dif_pos ht]
    exact (hF'le t ht y hy).trans
      (mul_le_mul_of_nonneg_left (hDle (e.symm y) t (hhalf t ht)) hb0)
  · intro ε hε
    have hd : 0 < d := h.exponent_pos
    set η := ε / (2 * b + 1) / 2
    have hη : 0 < η := by positivity
    -- a threshold for `R` beyond which the tail is small
    obtain ⟨B, hB, hBη⟩ : ∃ B > 0, 6 / d * B ^ (-(d / 2)) ≤ η := by
      have h1 := (tendsto_rpow_neg_atTop (half_pos hd)).const_mul (6 / d)
      rw [mul_zero] at h1
      obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (h1.eventually_le_const hη)).exists
      exact ⟨B, hB, hB'⟩
    have hlast : max (T / 2) (T - η / (C₀ + 1)) < T :=
      max_lt (by linarith) (sub_lt_self _ (by positivity))
    obtain ⟨s, hsB, hsI⟩ := ((h.exists_forall_le_scal hb hT hblow B).and
      (Ico_mem_nhdsLT hlast)).exists
    have hs : s ∈ Ico (T / 2) T := ⟨(le_max_left _ _).trans hsI.1, hsI.2⟩
    refine ⟨s, hs, fun t ht y _ => ?_⟩
    rw [← mul_sub]
    have h2 : C₀ * (T - s) ≤ η := by
      have h3 : T - s ≤ η / (C₀ + 1) := by linarith [(le_max_right _ _).trans hsI.1]
      rw [le_div_iff₀ (by linarith)] at h3
      nlinarith [sub_nonneg.2 hsI.2.le]
    have h4 : SmoothLimit.powerPotential (d / 2) C₀ (fun s => scal (g s) (e.symm y)) t -
        SmoothLimit.powerPotential (d / 2) C₀ (fun s => scal (g s) (e.symm y)) s ≤ η + η :=
      (hΦs (e.symm y) s ⟨(hhalf s hs).1.le, hs.2⟩ t ht).trans (add_le_add
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hB (hsB _) (by linarith))
          (by positivity)).trans hBη) h2)
    refine (mul_le_mul_of_nonneg_left h4 hb0).trans ?_
    rw [add_halves, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Global.IsPinchedFlow

end Riemannian
