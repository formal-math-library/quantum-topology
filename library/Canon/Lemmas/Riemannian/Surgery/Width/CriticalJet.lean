/-
Two derivatives of a critical map of the perturbed energy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalMap
import Canon.Lemmas.Riemannian.Surgery.Width.EulerLagrange
import Canon.Lemmas.Riemannian.Surgery.Width.JetGlue
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Gain

/-!
# Two derivatives of a critical map

A critical map of the perturbed energy is, on every disc of each chart, a limit of smooth maps
with two derivatives, and there its tension is small against its defects: cut off, it solves the
quasilinear Euler-Lagrange system weakly, so the regularity theorem applies near every point.

## Main results

* `Riemannian.Width.IsCriticalMap.exists_jetLimit`, `IsCriticalMap.exists_jetLimit_inv`.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} {ε : ℝ}

/-- A strong limit, cut off, is approximable in the exponent `2 + 2 ε`. -/
theorem IsStrongLimit.isApproximable_smul {u : ℕ → ℂ → E} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
    (h : IsStrongLimit ε u f P) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hu : ∀ k, ContDiff ℝ ∞ (u k)) {B : ℝ}
    (hB : ∀ k z, ‖u k z‖ ≤ B) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    IsApproximable (2 + 2 * ε) (fun z => χ z • f z)
      (fun z => χ z • P z + (fderiv ℝ χ z).smulRight (f z))
      (cthickening 1 (tsupport fun z => χ z • f z)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp : 0 ≤ 2 + 2 * ε := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal (2 + 2 * ε) := ENNReal.one_le_ofReal.2 (by linarith)
  have hfc : Continuous f :=
    h.tendstoUniformly.continuous (Frequently.of_forall fun k => (hu k).continuous)
  have hfB : ∀ z, ‖f z‖ ≤ B := fun z =>
    le_of_tendsto' ((h.tendstoUniformly.tendsto_at z).norm) fun k => hB k z
  have hmem : MemLp P (ENNReal.ofReal (2 + 2 * ε)) volume := by
    simpa using (h.hasApproxDeriv hε hε1 hu univ).memLp
  have hloc := hmem.locallyIntegrable hp1
  have hχd := hχ.continuous_fderiv (by simp)
  have hm : AEStronglyMeasurable (fun z => χ z • P z + (fderiv ℝ χ z).smulRight (f z)) volume :=
    (hχ.continuous.aestronglyMeasurable.smul h.aestronglyMeasurable).add
      ((ContinuousLinearMap.smulRightL ℝ ℂ E).aestronglyMeasurable_comp₂
        hχd.aestronglyMeasurable hfc.aestronglyMeasurable)
  obtain ⟨M, hM⟩ := hχc.exists_bound_of_continuous hχ.continuous
  refine isApproximable_of_weak (by linarith) (hχ.continuous.smul hfc) hχc.smul_right hm ?_
    fun φ hφ hφc v => ?_
  · refine integrable_rpow_of_norm_le hp hm
      (a := fun z => |M| * ‖P z‖) (b := fun z => ‖fderiv ℝ χ z‖ * |B|) (fun z => by positivity)
      (fun z => by positivity) (fun z => (norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_ ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left ((hfB z).trans (le_abs_self B)) (norm_nonneg _)
    · simp only [Real.mul_rpow (abs_nonneg M) (norm_nonneg _)]
      refine Integrable.const_mul ?_ _
      have := (integrable_norm_rpow_iff hmem.aestronglyMeasurable
        (zero_lt_one.trans_le hp1).ne' ENNReal.ofReal_ne_top).2 hmem
      rwa [ENNReal.toReal_ofReal hp] at this
    · simp only [Real.mul_rpow (norm_nonneg _) (abs_nonneg B)]
      exact (integrable_norm_fderiv_rpow (by linarith) hχ hχc).mul_const _
  · have hψ : ContDiff ℝ ∞ fun z => φ z * χ z := hφ.mul hχ
    have hψc : HasCompactSupport fun z => φ z * χ z := hφc.mul_right
    have hw := h.integral_smul_apply_eq_neg hε (fun k => (hu k).of_le (by simp)) hB
      (hψ.of_le (by simp) : ContDiff ℝ 1 _) hψc v
    have hPv : Integrable fun z => (φ z * χ z) • P z v :=
      (ContinuousLinearMap.apply ℝ E v).integrable_comp
        (hloc.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc)
    have hc1 : Integrable fun z => (φ z * fderiv ℝ χ z v) • f z :=
      ((hφ.continuous.mul (hχd.clm_apply continuous_const)).smul hfc).integrable_of_hasCompactSupport
        hφc.mul_right.smul_right
    have hc2 : Integrable fun z => (fderiv ℝ φ z v * χ z) • f z :=
      ((((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hχ.continuous).smul
        hfc).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ v).mul_right.smul_right
    calc ∫ z, φ z • (χ z • P z + (fderiv ℝ χ z).smulRight (f z)) v
        = (∫ z, (φ z * χ z) • P z v) + ∫ z, (φ z * fderiv ℝ χ z v) • f z := by
          rw [← integral_add hPv hc1]
          exact integral_congr_ae (Eventually.of_forall fun z => by simp [smul_smul])
      _ = (-∫ z, ((φ z * fderiv ℝ χ z v) • f z + (fderiv ℝ φ z v * χ z) • f z)) +
            ∫ z, (φ z * fderiv ℝ χ z v) • f z := by
          rw [hw]
          congr 2
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          beta_reduce
          rw [fderiv_fun_mul (hφ.differentiable (by simp) z) (hχ.differentiable (by simp) z),
            ← add_smul]
          simp [mul_comm]
      _ = -∫ z, fderiv ℝ φ z v • χ z • f z := by
          rw [integral_add hc1 hc2]
          simp only [smul_smul]
          abel

/-- In a chart a critical limit is a limit with two derivatives on every disc, and its tension is
small against its defects. -/
theorem IsStrongLimit.exists_jetLimit {u : ℕ → ℂ → E} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
    (hS : IsStrongLimit ε u f P) (hG : IsMetricOn G univ) (hK : IsCompact K) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (hu : ∀ k, ContDiff ℝ ∞ (u k)) (huK : ∀ k z, u k z ∈ K)
    (hfK : ∀ z, f z ∈ K)
    (hcrit : ∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z)
      (derivPair (P z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0) (R : ℝ) :
    ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), IsJetLimit R v f P H ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), (∀ a b, H z a b = H z b a) ∧
        tensionSq G (f z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (f z) (P z) (H z) := by
  have hGs := IsMetricOn.contDiff hG
  have hpos : ∀ x v, v ≠ 0 → 0 < G x v v := fun x v hv => hG.pos x (mem_univ x) v hv
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  set S := |R| + 2
  have hS0 : 0 < S := by positivity
  let χ : ContDiffBump (0 : ℂ) := ⟨S + 1, S + 2, by linarith, by linarith⟩
  obtain ⟨c, C, hq⟩ := exists_isQuasilinear hGs hG.symm hpos hK hε hε1 S
  have hone : ∀ z ∈ ball (0 : ℂ) S, (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := fun z hz =>
    χ.eventuallyEq_one_of_mem_ball (ball_subset_ball (by simp [χ]) hz)
  set fc : ℂ → E := fun z => χ z • f z
  set Pc : ℂ → ℂ →L[ℝ] E := fun z => χ z • P z + (fderiv ℝ χ z).smulRight (f z)
  have hfeq : ∀ z ∈ ball (0 : ℂ) S, fc z = f z ∧ Pc z = P z := fun z hz => by
    have h1 : χ z = (1 : ℝ) := (hone z hz).eq_of_nhds
    have h2 : fderiv ℝ χ z = 0 := by rw [(hone z hz).fderiv_eq, fderiv_fun_const]; rfl
    simp [fc, Pc, h1, h2]
  have happ := hS.isApproximable_smul hε (by linarith) hu (fun k z => hB _ (huK k z))
    χ.contDiff χ.hasCompactSupport
  have hsys : IsCriticalOn (ball 0 S) (principalPart G ε) (lowerPart G ε) fc Pc := by
    intro ξ hξ hξc hξs
    rw [← hcrit ξ (IsSphereMap.of_hasCompactSupport hξ hξc)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← principalPart_add_lowerPart]
    by_cases hz : z ∈ ball (0 : ℂ) S
    · rw [(hfeq z hz).1, (hfeq z hz).2]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hξs h),
        fderiv_of_notMem_tsupport ℝ fun h => hz (hξs h)]
      simp
  have hfc : Continuous f :=
    hS.tendstoUniformly.continuous (Frequently.of_forall fun k => (hu k).continuous)
  obtain ⟨v, H, hv⟩ := exists_isJetLimit_of_local (f := fc) (P := Pc) happ.continuous
    happ.measurable (R := R) fun z₀ hz₀ => by
      obtain ⟨r, hr, -, h4, hrest⟩ := exists_smooth_approximation_nhds (m := 2 * ε) hq isOpen_ball
        happ hsys (K := K) (fun z hz => show fc z ∈ K by rw [(hfeq z hz).1]; exact hfK z) (z₀ := z₀) (by
          rw [mem_closedBall_zero_iff] at hz₀
          rw [mem_ball_zero_iff]
          linarith [le_abs_self R])
      exact ⟨r, hr, h4, hrest⟩
  have hsub : ball (0 : ℂ) R ⊆ ball (0 : ℂ) S := ball_subset_ball (by linarith [le_abs_self R])
  have hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), fc z = f z ∧ Pc z = P z :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz => hfeq z (hsub hz)
  have hvf : IsJetLimit R v f P H :=
    { contDiff := hv.contDiff
      exists_isCompact := hv.exists_isCompact
      ae_tendsto := by
        filter_upwards [hv.ae_tendsto, hae] with z hz he
        rwa [← he.1]
      memLp_fst := hv.memLp_fst.ae_eq (hae.mono fun z he => he.2)
      memLp_snd := hv.memLp_snd
      tendsto_fst := hv.tendsto_fst.congr fun n => eLpNorm_congr_ae (hae.mono fun z he => by
        simp [he.2])
      tendsto_snd := hv.tendsto_snd }
  exact ⟨v, H, hvf, hvf.ae_tensionSq_le hG hε hε1 fun ξ hξ hξc _ =>
    hcrit ξ (IsSphereMap.of_hasCompactSupport hξ hξc)⟩

variable {f g : ℂ → E} {P Q : ℂ → ℂ →L[ℝ] E}

/-- **Two derivatives of a critical map.** -/
theorem IsCriticalMap.exists_jetLimit (h : IsCriticalMap G K ε f g P Q) (hG : IsMetricOn G univ)
    (hK : IsCompact K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (R : ℝ) :
    ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), IsJetLimit R v f P H ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), (∀ a b, H z a b = H z b a) ∧
        tensionSq G (f z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (f z) (P z) (H z) := by
  obtain ⟨u, v, huv, hSP, -⟩ := h.exists_approx
  exact hSP.exists_jetLimit hG hK hε hε1 (fun k => (huv k).1) (fun k => (huv k).2.2.1)
    (fun z => (h.mem z).1) h.critical R

/-- **Two derivatives of a critical map** in the chart at infinity. -/
theorem IsCriticalMap.exists_jetLimit_inv (h : IsCriticalMap G K ε f g P Q)
    (hG : IsMetricOn G univ) (hK : IsCompact K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (R : ℝ) :
    ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), IsJetLimit R v g Q H ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), (∀ a b, H z a b = H z b a) ∧
        tensionSq G (g z) (Q z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (g z) (Q z) (H z) := by
  obtain ⟨u, v, huv, -, hSQ⟩ := h.exists_approx
  exact hSQ.exists_jetLimit hG hK hε hε1 (fun k => (huv k).2.1) (fun k => (huv k).2.2.2.1)
    (fun z => (h.mem z).2) h.critical_inv R

end Riemannian.Width
