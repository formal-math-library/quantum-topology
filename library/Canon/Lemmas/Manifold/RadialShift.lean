/-
A diffeomorphism along the rays which carries one radial graph to another.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Port.Analysis.FibreDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shifts along the rays

Two positive smooth functions of the direction are the radial functions of two star-shaped
hypersurfaces.  In logarithmic radius a shift by the difference of their logarithms, faded out
slowly outside the range of the first, is a diffeomorphism which keeps every ray, carries the
first hypersurface to the second and fixes the rays on which they agree.

## Main results

* `Manifold.exists_radialShift`.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bound of the logarithm of a positive function of the direction. -/
private theorem exists_abs_log_le {τ : E → ℝ} (hτ : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ τ y)
    (hhom : ∀ (y : E) (c : ℝ), 0 < c → τ (c • y) = τ y) (hpos : ∀ y : E, y ≠ 0 → 0 < τ y) :
    ∃ M, 0 ≤ M ∧ ∀ y : E, y ≠ 0 → |Real.log (τ y)| ≤ M := by
  have hne : ∀ y ∈ sphere (0 : E) 1, y ≠ 0 := fun y hy e => by simp [e] at hy
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (f := fun y => Real.log (τ y)) fun y hy =>
      ((hτ y (hne y hy)).continuousAt.log (hpos y (hne y hy)).ne').continuousWithinAt
  refine ⟨|M|, abs_nonneg _, fun y hy => ?_⟩
  rw [← hhom y ‖y‖⁻¹ (by positivity)]
  exact (hM _ (show ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 by simp [norm_smul, hy])).trans (le_abs_self M)

/-- A plateau on `[-M, M]` with edges of length `W`. -/
private def plateau (M W t : ℝ) : ℝ :=
  Real.smoothTransition ((M + W + t) / W) * Real.smoothTransition ((M + W - t) / W)

private theorem contDiff_plateau (M W : ℝ) : ContDiff ℝ ∞ (plateau M W) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The slope of the plateau is at most `4 / W`. -/
private theorem abs_deriv_plateau_le {M W : ℝ} (hW : 0 < W) (t : ℝ) :
    |deriv (plateau M W) t| ≤ 4 / W := by
  have h1 : HasDerivAt (fun s => Real.smoothTransition ((M + W + s) / W))
      (deriv Real.smoothTransition ((M + W + t) / W) * (1 / W)) t :=
    (Real.hasDerivAt_smoothTransition _).comp t (((hasDerivAt_id t).const_add _).div_const W)
  have h2 : HasDerivAt (fun s => Real.smoothTransition ((M + W - s) / W))
      (deriv Real.smoothTransition ((M + W - t) / W) * (-1 / W)) t :=
    (Real.hasDerivAt_smoothTransition _).comp t (((hasDerivAt_id t).const_sub _).div_const W)
  have hd : deriv (plateau M W) t = _ := (h1.mul h2).deriv
  rw [hd]
  have b : ∀ u v : ℝ, 0 ≤ deriv Real.smoothTransition u * Real.smoothTransition v ∧
      deriv Real.smoothTransition u * Real.smoothTransition v ≤ 2 := fun u v => by
    have h := Port.deriv_smoothTransition_le_two u
    have h' := Real.deriv_smoothTransition_nonneg u
    refine ⟨mul_nonneg h' (Real.smoothTransition.nonneg _), ?_⟩
    nlinarith [Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v]
  obtain ⟨a1, a2⟩ := b ((M + W + t) / W) ((M + W - t) / W)
  obtain ⟨c1, c2⟩ := b ((M + W - t) / W) ((M + W + t) / W)
  generalize deriv Real.smoothTransition ((M + W + t) / W) = p at *
  generalize deriv Real.smoothTransition ((M + W - t) / W) = p' at *
  generalize Real.smoothTransition ((M + W + t) / W) = q at *
  generalize Real.smoothTransition ((M + W - t) / W) = q' at *
  rw [show p * (1 / W) * q' + q * (p' * (-1 / W)) = (p * q' - p' * q) / W by ring, abs_div,
    abs_of_pos hW]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- **A shift along the rays between two radial graphs.** -/
theorem exists_radialShift {τ₀ τ₁ : E → ℝ} (h₀ : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ τ₀ y)
    (h₁ : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ τ₁ y)
    (hhom₀ : ∀ (y : E) (c : ℝ), 0 < c → τ₀ (c • y) = τ₀ y)
    (hhom₁ : ∀ (y : E) (c : ℝ), 0 < c → τ₁ (c • y) = τ₁ y)
    (hpos₀ : ∀ y : E, y ≠ 0 → 0 < τ₀ y) (hpos₁ : ∀ y : E, y ≠ 0 → 0 < τ₁ y) :
    ∃ f : E ≃ₘ[ℝ] E, (∀ y, ∃ c : ℝ, 0 < c ∧ f y = c • y) ∧
      (∀ y : E, y ≠ 0 → (‖f y‖ = τ₁ y ↔ ‖y‖ = τ₀ y)) ∧ (∀ y, τ₀ y = τ₁ y → f y = y) ∧
      ∃ δ R : ℝ, 0 < δ ∧ ∀ y, ‖y‖ ≤ δ ∨ R ≤ ‖y‖ → f y = y := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_log_le h₀ hhom₀ hpos₀
  obtain ⟨M', hM'0, hM'⟩ := exists_abs_log_le h₁ hhom₁ hpos₁
  set W : ℝ := 5 * (M + M') + 1 with hW
  have hW0 : 0 < W := by positivity
  let L : E → ℝ := fun y => Real.log (τ₁ y) - Real.log (τ₀ y)
  have hLb : ∀ y : E, y ≠ 0 → |L y| ≤ M + M' := fun y hy =>
    (abs_sub _ _).trans
        (sub_le_iff_le_add.1 (sub_le_iff_le_add'.2 (add_le_add (hM' y hy) (hM y hy))))
  have hLs : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ L y := fun y hy =>
    ((h₁ y hy).log (hpos₁ y hy).ne').sub ((h₀ y hy).log (hpos₀ y hy).ne')
  have hLh : ∀ (y : E) (c : ℝ), 0 < c → L (c • y) = L y := fun y c hc => by
    simp only [L, hhom₀ y c hc, hhom₁ y c hc]
  let β := plateau M W
  have hβ : ContDiff ℝ ∞ β := contDiff_plateau M W
  have hβd : ∀ (y : E) t, y ≠ 0 → 0 < 1 + L y * deriv β t := fun y t hy => by
    have h : |L y * deriv β t| ≤ (M + M') * (4 / W) := by
      rw [abs_mul]
      exact mul_le_mul (hLb y hy) (abs_deriv_plateau_le hW0 t) (abs_nonneg _) (add_nonneg hM0 hM'0)
    have h' : (M + M') * (4 / W) < 1 := by
      rw [← mul_div_assoc, div_lt_one hW0]
      linarith
    exact neg_lt_iff_pos_add.1 ((neg_le.2 (abs_le.1 h).1).trans_lt h')
  have hmono : ∀ y : E, y ≠ 0 → StrictMono fun t => t + L y * β t := fun y hy =>
    strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id t).add
      (((hβ.differentiable (by simp)) t).hasDerivAt.const_mul (L y))) fun t => hβd y t hy
  let φ : E → ℝ := fun y => L y * β (Real.log ‖y‖)
  let f : E → E := fun y => Real.exp (φ y) • y
  have hnorm : ∀ y : E, y ≠ 0 →
      Real.log ‖f y‖ = Real.log ‖y‖ + L y * β (Real.log ‖y‖) := fun y hy => by
    simp only [f]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hy), Real.log_exp, add_comm]
  have hout : ∀ y : E, ‖y‖ ≤ Real.exp (-(M + W)) ∨ Real.exp (M + W) ≤ ‖y‖ → f y = y :=
    fun y h => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [f]
    · have hn := norm_pos_iff.2 hy
      have hz : β (Real.log ‖y‖) = 0 := by
        rcases h with h | h
        · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg ?_ hW0.le)) _
          linarith [(Real.log_le_iff_le_exp hn).2 h]
        · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg ?_ hW0.le))
          exact sub_nonpos.2 ((Real.le_log_iff_exp_le hn).2 h)
      simp [f, φ, hz]
  have hf0 : f =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : E) (Real.exp_pos (-(M + W)))] with y hy
      using hout y (Or.inl (mem_closedBall_zero_iff.1 hy))
  have hφs : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ φ y := fun y hy =>
    (hLs y hy).mul (hβ.contDiffAt.comp y ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)))
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact contDiffAt_id.congr_of_eventuallyEq hf0
    · exact (hφs y hy).exp.smul contDiffAt_id
  -- along a ray
  have hfsmul : ∀ (y : E) (c : ℝ), y ≠ 0 → 0 < c →
      φ (c • y) = L y * β (Real.log c + Real.log ‖y‖) := fun y c hy hc => by
    simp only [φ]
    rw [hLh y c hc, norm_smul, Real.norm_of_nonneg hc.le,
      Real.log_mul hc.ne' (norm_ne_zero_iff.2 hy)]
  have hinj : Injective f := by
    intro y y' h
    rcases eq_or_ne y 0 with rfl | hy
    · exact ((smul_eq_zero_iff_right (Real.exp_pos _).ne').1 (h.symm.trans (smul_zero _))).symm
    obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ y' = c • y := by
      refine ⟨(Real.exp (φ y'))⁻¹ * Real.exp (φ y), by positivity, ?_⟩
      rw [mul_smul, show Real.exp (φ y) • y = Real.exp (φ y') • y' from h,
        inv_smul_smul₀ (Real.exp_pos _).ne']
    have he := congrArg (fun z => Real.log ‖z‖) h
    rw [hnorm y hy, hnorm _ (smul_ne_zero hc.ne' hy), hLh y c hc] at he
    have e := congrArg Real.exp ((hmono y hy).injective he)
    rw [Real.exp_log (norm_pos_iff.2 hy), Real.exp_log (norm_pos_iff.2 (smul_ne_zero hc.ne' hy)),
      norm_smul, Real.norm_of_nonneg hc.le] at e
    rw [(mul_eq_right₀ (norm_ne_zero_iff.2 hy)).1 e.symm, one_smul]
  have hsurj : Surjective f := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, smul_zero _⟩
    obtain ⟨t, -, ht⟩ : Real.log ‖w‖ ∈ (fun t => t + L w * β t) ''
        Icc (Real.log ‖w‖ - (M + M')) (Real.log ‖w‖ + (M + M')) := by
      have hb : ∀ t, |L w * β t| ≤ M + M' := fun t => by
        have h0 : 0 ≤ β t :=
          mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        have h1 : β t ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        rw [abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hLb w hw)
      have hc : Continuous fun t => t + L w * β t :=
        continuous_id.add (continuous_const.mul hβ.continuous)
      exact intermediate_value_Icc (by linarith) hc.continuousOn
        ⟨by linarith [(abs_le.1 (hb (Real.log ‖w‖ - (M + M')))).2],
          by linarith [(abs_le.1 (hb (Real.log ‖w‖ + (M + M')))).1]⟩
    have hn := norm_pos_iff.2 hw
    refine ⟨(Real.exp t / ‖w‖) • w, ?_⟩
    simp only [f]
    rw [hfsmul w _ hw (by positivity), Real.log_div (Real.exp_pos _).ne' hn.ne', Real.log_exp,
      sub_add_cancel, smul_smul, show L w * β t = Real.log ‖w‖ - t from eq_sub_iff_add_eq'.2 ht,
      Real.exp_sub, Real.exp_log hn]
    rw [show ‖w‖ / Real.exp t * (Real.exp t / ‖w‖) = 1 by field_simp, one_smul]
  have hd : ∀ y, Injective (fderiv ℝ f y) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hf0.fderiv_eq, fderiv_id]
      exact fun _ _ h => h
    have hdφ := ((hφs y hy).differentiableAt (by simp)).hasFDerivAt
    have hrad : fderiv ℝ φ y y = L y * deriv β (Real.log ‖y‖) := by
      have h1 : HasDerivAt (fun s : ℝ => φ (s • y)) (fderiv ℝ φ y y) 1 := by
        refine HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • y) 1 (by simpa using hdφ) ?_
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
      have h2 : HasDerivAt (fun s : ℝ => L y * β (Real.log s + Real.log ‖y‖))
          (L y * deriv β (Real.log ‖y‖)) 1 := by
        have hl : HasDerivAt (fun s : ℝ => Real.log s + Real.log ‖y‖) (1⁻¹) 1 :=
          (Real.hasDerivAt_log one_ne_zero).add_const _
        have hb := ((hβ.differentiable (by simp)) (Real.log 1 + Real.log ‖y‖)).hasDerivAt
        simpa using ((hb.comp (1 : ℝ) hl).const_mul (L y))
      exact h1.unique (h2.congr_of_eventuallyEq
        (by filter_upwards [lt_mem_nhds one_pos] with s hs using hfsmul y s hy hs))
    have hdf : HasFDerivAt f (Real.exp (φ y) • ContinuousLinearMap.id ℝ E +
        (Real.exp (φ y) • fderiv ℝ φ y).smulRight y) y := hdφ.exp.smul (hasFDerivAt_id y)
    rw [hdf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hv
    rw [mul_smul, ← smul_add, smul_eq_zero_iff_right (Real.exp_pos _).ne'] at hv
    have hv' : v = -(fderiv ℝ φ y v • y) := eq_neg_of_add_eq_zero_left hv
    have hc : fderiv ℝ φ y v * (1 + fderiv ℝ φ y y) = 0 := by
      have h := congrArg (fderiv ℝ φ y) hv'
      rw [map_neg, map_smul, smul_eq_mul] at h
      linarith
    rw [hrad] at hc
    rw [hv', (mul_eq_zero.1 hc).resolve_right (hβd y _ hy).ne', zero_smul, neg_zero]
  obtain ⟨Φ, hΦ⟩ := Port.exists_diffeomorph_of_bijective hfs ⟨hinj, hsurj⟩ hd
  refine ⟨Φ, fun y => ⟨_, Real.exp_pos (φ y), by rw [hΦ]⟩, fun y hy => ?_, fun y h => ?_,
    Real.exp (-(M + W)), Real.exp (M + W), Real.exp_pos _, fun y h => by rw [hΦ]; exact hout y h⟩
  swap
  · simp [hΦ, f, φ, L, h]
  have hβ1 : β (Real.log (τ₀ y)) = 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hM y hy)
    simp only [β, plateau]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hW0).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hW0).2
          (le_sub_iff_add_le'.2 (add_le_add h2 le_rfl))), one_mul]
  have hfy : f y ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hy
  have hn := norm_pos_iff.2 hy
  rw [hΦ]
  have key : ‖y‖ = τ₀ y ↔ Real.log ‖y‖ + L y * β (Real.log ‖y‖) = Real.log (τ₁ y) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, hβ1]
      simp [L]
    · exact Real.log_injOn_pos hn (hpos₀ y hy) ((hmono y hy).injective
        (show _ + L y * β _ = _ + L y * β _ by rw [h, hβ1]; simp [L]))
  rw [key, ← hnorm y hy]
  exact ⟨fun h => by rw [h], fun h => Real.log_injOn_pos (norm_pos_iff.2 hfy) (hpos₁ y hy) h⟩

end Manifold

end
