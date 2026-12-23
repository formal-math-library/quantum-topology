/-
Approximate solutions of linear equations of order one on closed parts of the plane.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneDuality
import Canon.Lemmas.SeibergWitten.DiscSurface.SmallDiscs

/-!
# Cut-offs of approximate solutions

Approximate solutions on compact sets give approximate solutions on closed sets, by cut-offs with
small derivatives. If the solutions are cut off near the edge of a region, the error is a multiple
of the solution there. When the solutions lie near finitely many functions, the errors do.

## Main results

* `SeibergWitten.DiscSurface.exists_integral_planeOperator_sub_le_of_isClosed`: approximate
  solutions on closed sets.
* `SeibergWitten.DiscSurface.exists_integral_planeOperator_cutoff_le`: solutions that are cut off.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

section Closed

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {U : Set ℂ}
  {A B C : ℂ → E →L[ℝ] F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The product rule for operators of order one. -/
theorem planeOperator_smul {ψ : ℂ → ℝ} {g : ℂ → E} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (hg : DifferentiableAt ℝ g z) : planeOperator A B C (fun z => ψ z • g z) z =
      ψ z • planeOperator A B C g z +
        (fderiv ℝ ψ z 1 • A z (g z) + fderiv ℝ ψ z I • B z (g z)) := by
  rw [planeOperator, fderiv_fun_smul hψ hg]
  simp only [planeOperator, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
    map_smul]
  module

omit [FiniteDimensional ℝ E] in
/-- Smooth multiples of test functions. -/
theorem IsPlaneTest.smul {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {g : ℂ → E} (hg : IsPlaneTest U g) :
    IsPlaneTest U fun z => ψ z • g z :=
  ⟨hψ.smul hg.contDiff, hg.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans
    hg.tsupport_subset⟩

/-- **Approximate solutions on closed sets** from an estimate for the adjoint. -/
theorem exists_integral_planeOperator_sub_le_of_isClosed (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, IsPlaneTest U w → ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A B C w z‖ ^ 2)
    {f : ℂ → F} (hf : IsPlaneTest U f) {X : Set ℂ} (hX : IsClosed X) (hXU : X ⊆ U) {M : ℝ}
    (hM : ∀ z ∈ X, ‖A z‖ ≤ M ∧ ‖B z‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → E, IsPlaneTest U g ∧ ∫ z, ‖g z‖ ^ 2 ≤ c * ∫ z, ‖f z‖ ^ 2 ∧
      ∫ z in X, ‖planeOperator A B C g z - f z‖ ^ 2 ≤ δ := by
  -- a cut-off with a small derivative
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K, hK⟩ := ((b.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨r, hr, hfr, hrK⟩ : ∃ r : ℝ, 0 < r ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ r) ∧
      2 * (2 * |M| * (K / r)) ^ 2 * (c * ∫ z, ‖f z‖ ^ 2) ≤ δ / 2 := by
    have h1 : Tendsto (fun r : ℝ => 2 * (2 * |M| * (K / r)) ^ 2 * (c * ∫ z, ‖f z‖ ^ 2)) atTop
        (𝓝 (2 * (2 * |M| * 0) ^ 2 * (c * ∫ z, ‖f z‖ ^ 2))) :=
      ((((tendsto_const_nhds.div_atTop tendsto_id).const_mul _).pow 2).const_mul _).mul_const _
    obtain ⟨R, hR⟩ := hf.hasCompactSupport.isBounded.exists_norm_le
    obtain ⟨r, h2, h3, h4⟩ := ((h1.eventually_le_const (u := δ / 2) (by simpa using hδ)).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop R))).exists
    exact ⟨r, h3, fun z hz => (hR z (subset_tsupport f hz)).trans h4, h2⟩
  let θ (z : ℂ) : ℝ := b (r⁻¹ • z)
  have hθ : ContDiff ℝ ∞ θ := b.contDiff.comp (contDiff_const_smul _)
  have hθ1 (z : ℂ) (hz : ‖z‖ ≤ r) : θ z = 1 := b.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact inv_mul_le_one_of_le₀ hz hr.le
  have hθ2 (z : ℂ) (hz : 2 * r < ‖z‖) : θ z = 0 := b.zero_of_le_dist <| by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
    linarith
  have hθ3 (z v : ℂ) (hv : ‖v‖ = 1) : |fderiv ℝ θ z v| ≤ K / r := by
    have h1 : fderiv ℝ θ z = r⁻¹ • fderiv ℝ b (r⁻¹ • z) := fderiv_comp_smul _
    rw [h1, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (((fderiv ℝ b _).le_opNorm v).trans ?_) (by positivity)
    rw [hv, mul_one]
    exact hK _
  obtain ⟨g, hg, hgf, hgQ⟩ := exists_integral_planeOperator_sub_le hU hA hB hC hc h hf
    (Q := X ∩ closedBall 0 (2 * r)) ((isCompact_closedBall 0 _).inter_left hX)
    (inter_subset_left.trans hXU) (δ := δ / 4) (by positivity)
  have hθg := hg.smul hθ
  have hg2 := integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport
  have hθ01 (z : ℂ) : |θ z| ≤ 1 := abs_le.2 ⟨by linarith [b.nonneg' (r⁻¹ • z)], b.le_one⟩
  refine ⟨_, hθg, (integral_mono (integrable_norm_sq hθg.contDiff.continuous
    hθg.hasCompactSupport) hg2 fun z => ?_).trans hgf, ?_⟩
  · show ‖θ z • g z‖ ^ 2 ≤ ‖g z‖ ^ 2
    rw [norm_smul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hθ01 z))
  · obtain ⟨h1, h2⟩ := hg.continuous_planeOperator hU hA.continuousOn hB.continuousOn
      hC.continuousOn
    obtain ⟨h3, h4⟩ := hθg.continuous_planeOperator hU hA.continuousOn hB.continuousOn
      hC.continuousOn
    have h5 : Integrable fun z => ‖planeOperator A B C g z - f z‖ ^ 2 :=
      integrable_norm_sq (h1.sub hf.contDiff.continuous) (h2.sub hf.hasCompactSupport)
    have h6 : Integrable fun z => ‖planeOperator A B C (fun z => θ z • g z) z - f z‖ ^ 2 :=
      integrable_norm_sq (h3.sub hf.contDiff.continuous) (h4.sub hf.hasCompactSupport)
    have hQ : MeasurableSet (X ∩ closedBall (0 : ℂ) (2 * r)) :=
      (hX.inter isClosed_closedBall).measurableSet
    have h7 := integral_mono (h6.indicator hX.measurableSet) (((h5.indicator hQ).const_mul 2).add
      (hg2.const_mul (2 * (2 * |M| * (K / r)) ^ 2))) fun z => ?_
    · rw [integral_add' ((h5.indicator hQ).const_mul 2) (hg2.const_mul _), integral_const_mul,
        integral_const_mul, integral_indicator hQ, integral_indicator hX.measurableSet] at h7
      have h8 := mul_le_mul_of_nonneg_left hgf (show 0 ≤ 2 * (2 * |M| * (K / r)) ^ 2 by positivity)
      linarith
    · show X.indicator _ z ≤ 2 * (X ∩ closedBall 0 (2 * r)).indicator _ z + _ * ‖g z‖ ^ 2
      by_cases hz : z ∈ X
      · have h8 : planeOperator A B C (fun z => θ z • g z) z - f z =
            θ z • (planeOperator A B C g z - f z) +
              (fderiv ℝ θ z 1 • A z (g z) + fderiv ℝ θ z I • B z (g z)) := by
          have h9 : θ z • f z = f z := by
            by_cases hfz : f z = 0
            · rw [hfz, smul_zero]
            · rw [hθ1 z (hfr z hfz), one_smul]
          rw [planeOperator_smul (hθ.differentiable (by simp) z)
            (hg.contDiff.differentiable (by simp) z), smul_sub, h9]
          abel
        have h9 : ‖θ z • (planeOperator A B C g z - f z)‖ ^ 2 ≤ (X ∩ closedBall 0 (2 * r)).indicator
            (fun z => ‖planeOperator A B C g z - f z‖ ^ 2) z := by
          by_cases hzr : ‖z‖ ≤ 2 * r
          · rw [indicator_of_mem (mem_inter hz (mem_closedBall_zero_iff.2 hzr)), norm_smul, mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hθ01 z))
          · rw [hθ2 z (not_le.1 hzr), zero_smul, norm_zero, zero_pow two_ne_zero]
            exact indicator_nonneg (fun _ _ => sq_nonneg _) z
        have h10 : ‖fderiv ℝ θ z 1 • A z (g z) + fderiv ℝ θ z I • B z (g z)‖ ≤
            2 * |M| * (K / r) * ‖g z‖ := by
          have h10 (v : ℂ) (hv : ‖v‖ = 1) {L : E →L[ℝ] F} (hL : ‖L‖ ≤ M) :
              ‖fderiv ℝ θ z v • L (g z)‖ ≤ K / r * (|M| * ‖g z‖) := by
            rw [norm_smul]
            exact mul_le_mul (hθ3 z v hv) (L.le_of_opNorm_le (hL.trans (le_abs_self M)) _)
              (norm_nonneg _) ((abs_nonneg _).trans (hθ3 z v hv))
          refine (norm_add_le_of_le (h10 1 norm_one (hM z hz).1)
            (h10 I norm_I (hM z hz).2)).trans_eq (by ring)
        rw [indicator_of_mem hz, h8]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
        have h11 := pow_le_pow_left₀ (norm_nonneg _) h10 2
        rw [mul_pow] at h11
        refine (add_sq_le ..).trans ?_
        linarith
      · rw [indicator_of_notMem hz]
        exact add_nonneg (mul_nonneg zero_le_two (indicator_nonneg (fun _ _ => sq_nonneg _) z))
          (by positivity)

end Closed

/-- **The triangle inequality** for norms in mean square. -/
theorem integral_norm_add_sq_le {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] {f g : α → V} (hf : Integrable (fun z => ‖f z‖ ^ 2) μ)
    (hg : Integrable (fun z => ‖g z‖ ^ 2) μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : ∫ z, ‖f z‖ ^ 2 ∂μ ≤ a ^ 2) (hgb : ∫ z, ‖g z‖ ^ 2 ∂μ ≤ b ^ 2) :
    ∫ z, ‖f z + g z‖ ^ 2 ∂μ ≤ (a + b) ^ 2 := by
  have h1 := integral_mono_of_nonneg (.of_forall fun z => sq_nonneg ‖f z + g z‖)
    ((hf.const_mul ((a + b) / a)).add (hg.const_mul ((a + b) / b))) (.of_forall fun z => ?_)
  · rw [integral_add' (hf.const_mul _) (hg.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hfa (by positivity))
      (mul_le_mul_of_nonneg_left hgb (by positivity))).trans_eq ?_)
    field_simp
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    show _ ≤ (a + b) / a * ‖f z‖ ^ 2 + (a + b) / b * ‖g z‖ ^ 2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ ha.ne' hb.ne',
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b * ‖f z‖ - a * ‖g z‖)]

variable {U X Y : Set ℂ} {A A' C a : ℂ → ℂ →L[ℝ] ℂ} {K N c M δ ε : ℝ} {ψ : ℂ → ℝ}
  {T : Set (ℂ → ℂ)} {f : ℂ → ℂ}

/-- **Solutions on the plane**, cut off by `ψ`, up to the errors `a f` with `f` in `T`. The function
is zero off `Y`, so the values of the operator there may enter the error of the cut-off. -/
theorem exists_integral_planeOperator_cutoff_le (hK : 1 ≤ K) (hc : 0 ≤ c) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U)
    (hC : ContDiffOn ℝ ∞ C U)
    (hadj : ∀ w, IsPlaneTest U w → ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A A' C w z‖ ^ 2)
    (hX : IsClosed X) (hXU : X ⊆ U) (hAM : ∀ z ∈ X, ‖A z‖ ≤ M ∧ ‖A' z‖ ≤ M)
    (hψ : ContDiff ℝ ∞ ψ) (hψ01 : ∀ z, ψ z ∈ Icc 0 1) (hψX : tsupport ψ ⊆ X)
    (ha : ContDiff ℝ ∞ a) (haM : ∀ z, ‖a z‖ ≤ M) (hTU : ∀ f ∈ T, IsPlaneTest U f)
    (hT : ∀ g, IsPlaneTest U g → ∫ z in X, ‖g z‖ ^ 2 ≤ 1 →
      ∫ z in X, ‖planeOperator A A' C g z‖ ^ 2 ≤ 1 →
        ∃ f ∈ T, ∫ z in tsupport a, ‖g z - f z‖ ^ 2 ≤ ε ^ 2)
    (hψa : ∀ g, IsPlaneTest U g → ∫ z, ‖fderiv ℝ ψ z 1 • A z (g z) +
      fderiv ℝ ψ z I • A' z (g z) - a z (g z)‖ ^ 2 ≤
        δ ^ 2 * (∫ z in X, (‖g z‖ ^ 2 + ‖planeOperator A A' C g z‖ ^ 2)) +
          N * ∫ z in X \ Y, ‖planeOperator A A' C g z‖ ^ 2)
    (hf : IsPlaneTest U f) (hY : IsClosed Y) (hψY : ∀ z ∈ Y, ψ z = 1) (hfY : ∀ z ∉ Y, f z = 0)
    (hfK : ∫ z, ‖f z‖ ^ 2 ≤ K) :
    ∃ g, IsPlaneTest U g ∧ tsupport g ⊆ tsupport ψ ∧ ∫ z, ‖g z‖ ^ 2 ≤ K * c ∧ ∃ h ∈ T,
      ∫ z, ‖planeOperator A A' C g z - f z - (2 * K * (c + 1)) • a z (h z)‖ ^ 2 ≤
        (2 * K * (c + 1) * (M * ε + 2 * δ)) ^ 2 := by
  set τ := min (1 / 4) (δ ^ 2 / (|N| + 1))
  have hN : 0 < |N| + 1 := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτN : (|N| + 1) * τ ≤ δ ^ 2 := (mul_comm _ _).trans_le
    ((le_div_iff₀ hN).1 (min_le_right _ _))
  have hτδ : τ ≤ δ ^ 2 := (le_mul_of_one_le_left hτ0.le (by simp)).trans hτN
  obtain ⟨g, hg, hgf, hgX⟩ := exists_integral_planeOperator_sub_le_of_isClosed hU hA hA' hC hc hadj
    hf hX hXU hAM hτ0
  have hψf (z : ℂ) : ψ z • f z = f z := by
    by_cases hz : z ∈ Y
    · rw [hψY z hz, one_smul]
    · rw [hfY z hz, smul_zero]
  obtain ⟨hD, hDc⟩ := hg.continuous_planeOperator hU hA.continuousOn hA'.continuousOn
    hC.continuousOn
  have hg2 := integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport
  have hf2 := integrable_norm_sq hf.contDiff.continuous hf.hasCompactSupport
  have hD2 := integrable_norm_sq hD hDc
  have hDf : Integrable fun z => ‖planeOperator A A' C g z - f z‖ ^ 2 :=
    integrable_norm_sq (hD.sub hf.contDiff.continuous) (hDc.sub hf.hasCompactSupport)
  have hK0 : 0 < K := one_pos.trans_le hK
  set L := 2 * K * (c + 1) with hL
  have hL2 : 2 ≤ L := by nlinarith
  have hL4 : 4 * K * (c + 1) ≤ L ^ 2 := by
    rw [hL]
    nlinarith [mul_nonneg hK0.le hc]
  clear_value L
  have hgK : ∫ z, ‖g z‖ ^ 2 ≤ K * c := hgf.trans ((mul_le_mul_of_nonneg_left hfK hc).trans_eq
    (mul_comm c K))
  have hgX₁ : ∫ z in X, ‖g z‖ ^ 2 ≤ K * c :=
    (setIntegral_le_integral hg2 (.of_forall fun z => sq_nonneg _)).trans hgK
  have hDK : ∫ z in X, ‖planeOperator A A' C g z‖ ^ 2 ≤ 3 * K := by
    have h1 := integral_norm_add_sq_le hDf.integrableOn hf2.integrableOn one_half_pos
      (Real.sqrt_pos.2 hK0) (hgX.trans ((min_le_left _ _).trans_eq (by norm_num)))
      ((setIntegral_le_integral hf2 (.of_forall fun z => sq_nonneg _)).trans
        (hfK.trans_eq (Real.sq_sqrt hK0.le).symm))
    simp only [sub_add_cancel] at h1
    nlinarith [Real.sq_sqrt hK0.le, Real.sqrt_nonneg K, sq_nonneg (√K - 1)]
  have hDY : N * ∫ z in X \ Y, ‖planeOperator A A' C g z‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ∫ z in X \ Y, ‖planeOperator A A' C g z‖ ^ 2 ≤ τ := by
      rw [setIntegral_congr_fun (g := fun z => ‖planeOperator A A' C g z - f z‖ ^ 2)
        (hX.measurableSet.diff hY.measurableSet) fun z hz => by simp only [hfY z hz.2, sub_zero]]
      exact (setIntegral_mono_set hDf.integrableOn (.of_forall fun z => sq_nonneg _)
        sdiff_subset.eventuallyLE).trans hgX
    have h2 : 0 ≤ ∫ z in X \ Y, ‖planeOperator A A' C g z‖ ^ 2 :=
      integral_nonneg fun z => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self N) h2, mul_le_mul_of_nonneg_left h1 hN.le]
  have hLi {I : ℝ} (h : I ≤ 4 * K * (c + 1)) : L⁻¹ ^ 2 * I ≤ 1 := by
    rw [inv_pow]
    exact inv_mul_le_one_of_le₀ (h.trans hL4) (sq_nonneg L)
  have hDL (z : ℂ) :
      planeOperator A A' C (fun z => L⁻¹ • g z) z = L⁻¹ • planeOperator A A' C g z := by
    rw [planeOperator_smul (differentiableAt_const _) (hg.contDiff.differentiable (by simp) z)]
    simp
  have hgL := hg.smul (ψ := fun _ => L⁻¹) contDiff_const
  obtain ⟨h, hhT, hh⟩ := hT _ hgL
    (by
      simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
      exact hLi (by nlinarith))
    (by
      simp only [hDL, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
      exact hLi (by nlinarith))
  refine ⟨_, hg.smul hψ, tsupport_smul_subset_left _ _, ?_, h, hhT, ?_⟩
  · refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hg2
      (.of_forall fun z => ?_)).trans hgK
    show ‖ψ z • g z‖ ^ 2 ≤ ‖g z‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hψ01 z).1]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hψ01 z).1 (hψ01 z).2)
  · obtain ⟨hP, hPc⟩ := (hg.smul hψ).continuous_planeOperator hU hA.continuousOn hA'.continuousOn
      hC.continuousOn
    have hh' := hTU h hhT
    let x (z : ℂ) : ℂ := ψ z • (planeOperator A A' C g z - f z)
    let y (z : ℂ) : ℂ := a z (g z - L • h z)
    let w (z : ℂ) : ℂ := planeOperator A A' C (fun z => ψ z • g z) z -
      ψ z • planeOperator A A' C g z - a z (g z)
    have hx : Continuous x := hψ.continuous.smul (hD.sub hf.contDiff.continuous)
    have hxc : HasCompactSupport x := HasCompactSupport.smul_left (f := ψ)
      (f' := fun z => planeOperator A A' C g z - f z) (hDc.sub hf.hasCompactSupport)
    have hy : Continuous y := ha.continuous.clm_apply
      (hg.contDiff.continuous.sub (hh'.contDiff.continuous.const_smul L))
    have hyc : HasCompactSupport y := by
      have h1 : HasCompactSupport fun z => g z - L • h z := hg.hasCompactSupport.sub
        (HasCompactSupport.smul_left (f := fun _ => L) hh'.hasCompactSupport)
      exact h1.mono' fun z hz => subset_tsupport _ fun h =>
        hz ((congrArg (a z) h).trans (map_zero _))
    have hw : Continuous w := (hP.sub (hψ.continuous.smul hD)).sub
      (ha.continuous.clm_apply hg.contDiff.continuous)
    have hwc : HasCompactSupport w := by
      have h1 : HasCompactSupport fun z => ψ z • planeOperator A A' C g z :=
        HasCompactSupport.smul_left (f := ψ) hDc
      have h2 : HasCompactSupport fun z => a z (g z) := hg.hasCompactSupport.mono' fun z hz =>
        subset_tsupport _ fun h => hz ((congrArg (a z) h).trans (map_zero _))
      exact (hPc.sub h1).sub h2
    have h1 : ∫ z, ‖x z‖ ^ 2 ≤ (L * δ / 2) ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X) fun z hz => by
        simp [x, image_eq_zero_of_notMem_tsupport fun h => hz (hψX h)]]
      refine (setIntegral_mono (integrable_norm_sq hx hxc).integrableOn hDf.integrableOn
        fun z => ?_).trans (hgX.trans (hτδ.trans (by nlinarith)))
      show ‖ψ z • _‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (hψ01 z).1]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hψ01 z).1 (hψ01 z).2)
    have h2 : ∫ z, ‖y z‖ ^ 2 ≤ (L * M * ε + L * δ / 2) ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport a) fun z hz => by
        simp [y, image_eq_zero_of_notMem_tsupport hz]]
      have h2 : Integrable fun z => ‖L⁻¹ • g z - h z‖ ^ 2 :=
        integrable_norm_sq (hgL.contDiff.continuous.sub hh'.contDiff.continuous)
          (hgL.hasCompactSupport.sub hh'.hasCompactSupport)
      refine (setIntegral_mono (integrable_norm_sq hy hyc).integrableOn
        (h2.const_mul ((L * M) ^ 2)).integrableOn fun z => ?_).trans ?_
      · have h3 : y z = L • a z (L⁻¹ • g z - h z) := by
          rw [← map_smul, smul_sub, smul_inv_smul₀ (by positivity)]
        show ‖y z‖ ^ 2 ≤ (L * M) ^ 2 * ‖L⁻¹ • g z - h z‖ ^ 2
        rw [h3, ← mul_pow, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
        gcongr
        exact (a z).le_of_opNorm_le (haM z) _
      · rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
        rw [← mul_pow]
        gcongr
        linarith [mul_nonneg (zero_le_two.trans hL2) hδ.le]
    have h3 : ∫ z, ‖w z‖ ^ 2 ≤ (L * δ) ^ 2 := by
      have h3 (z : ℂ) : w z = fderiv ℝ ψ z 1 • A z (g z) + fderiv ℝ ψ z I • A' z (g z) -
          a z (g z) := by
        simp only [w]
        rw [planeOperator_smul (hψ.differentiable (by simp) z)
          (hg.contDiff.differentiable (by simp) z), add_sub_cancel_left]
      simp only [h3]
      refine (hψa g hg).trans ?_
      rw [integral_add hg2.integrableOn hD2.integrableOn, mul_pow]
      have h4 := mul_le_mul_of_nonneg_left (add_le_add hgX₁ hDK) (sq_nonneg δ)
      have h5 : K * c + 3 * K + 1 ≤ L ^ 2 := by linarith [mul_nonneg hK0.le hc]
      linarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg δ)]
    have h4 := integral_norm_add_sq_le (integrable_norm_sq hx hxc) (integrable_norm_sq hy hyc)
      (by positivity) (by positivity) h1 h2
    have h5 := integral_norm_add_sq_le (f := fun z => x z + y z)
      (integrable_norm_sq (hx.add hy) (hxc.add hyc)) (integrable_norm_sq hw hwc)
      (by positivity) (by positivity) h4 h3
    refine (le_of_eq (integral_congr_ae (.of_forall fun z => ?_))).trans (h5.trans_eq (by ring))
    have h6 : planeOperator A A' C (fun z => ψ z • g z) z - f z - L • a z (h z) =
        x z + y z + w z := by
      simp only [x, y, w, smul_sub, hψf, map_sub, map_smul]
      abel
    simp only [h6]

end SeibergWitten.DiscSurface
