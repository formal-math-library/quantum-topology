/-
Bounds for the second section which removes the zeros of a spinor near vortices.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.ProfileCore
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.RealPart
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The size of the core of a vortex along a closed orbit

The core of a vortex is the section which removes the zeros of the spinor near the orbit. It is at
most as large as the spinor, and off small tubes its derivatives are small against the square of the
scale.

## Main results

* `SeibergWitten.VortexLine.LinearTube.contMDiff_extend_core`: the core is smooth.
* `SeibergWitten.VortexLine.LinearTube.exists_norm_extend_core_le`: its size.
* `SeibergWitten.VortexLine.LinearTube.eventually_norm_frameDeriv_core_le`: its derivatives.
-/

open Complex Filter Manifold Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {g : ℂ → ℝ} {d : ℕ}

/-- The derivative of the potential is bounded by the connection. -/
private theorem norm_fderiv_le (hg : Differentiable ℝ g) (z : ℂ) :
    ‖fderiv ℝ g z‖ ≤ ‖realConnection g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h1 (w : ℂ) : fderiv ℝ (fun w => (g w : ℂ)) z w = fderiv ℝ g z w :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (ofRealCLM.hasFDerivAt.comp z (hg z).hasFDerivAt).fderiv
  have h2 : fderiv ℝ g z v = (conj (I * realConnection g z) * v).re := by
    have h3 : fderiv ℝ g z v = v.re * fderiv ℝ g z 1 + v.im * fderiv ℝ g z I := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    have h4 : I * realConnection g z = ⟨fderiv ℝ g z 1, fderiv ℝ g z I⟩ := by
      rw [realConnection, wirtingerBar, h1, h1, mk_eq_add_mul_I]
      linear_combination -(fderiv ℝ g z 1 + I * fderiv ℝ g z I : ℂ) * I_sq
    rw [h3, h4]
    simp [mul_comm]
  rw [h2, Real.norm_eq_abs]
  refine (abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, RCLike.norm_conj, norm_mul, norm_I, one_mul]

/-- The connection of a vortex with its zero at the origin tends to zero. -/
theorem _root_.SeibergWitten.PlaneVortex.IsVortex.tendsto_realConnection (hκ : 0 < κ)
    (hg : ContDiff ℝ ∞ g) (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    Tendsto (realConnection g) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨a, c, ha, -, hac⟩ := exists_vacuum_eq_pow hκ hg h
  have h1 : Tendsto (fun z : ℂ => d * I * conj z⁻¹ - a z) (cocompact ℂ) (𝓝 (d * I * conj 0 - 0)) :=
    (((continuous_conj.tendsto _).comp tendsto_inv₀_cobounded).const_mul _ |>.mono_left
      (Metric.cobounded_eq_cocompact (α := ℂ)).ge).sub (ha.tendsto_cocompact 0)
  simp only [map_zero, mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  rw [map_inv₀, ← div_eq_mul_inv, ← (hac z hz).1]
  exact add_sub_cancel_right _ _

namespace LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

variable {T} in
/-- The derivative of the core in a tube. -/
private theorem exists_norm_fderiv_core_le (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (p v : ℝ × ℂ), 0 ≤ ρ → ‖p.2‖ < T.radius →
      ‖fderiv ℝ (T.core κ g ρ) p v‖ ≤ C * ρ * (1 + ρ * ‖realConnection g (ρ * p.2)‖) * ‖v.2‖ := by
  obtain ⟨E, hE, hE'⟩ := h.exists_exp_le hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) T.radius).exists_bound_of_continuousOn
    (T.contDiff_cutoff.continuous_fderiv (by simp)).continuousOn
  refine ⟨√(2 * κ) * E * max B 1, by positivity, fun ρ p v hρ hp => ?_⟩
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) p.2).const_mul (ρ : ℂ)
  have h2 := ((hg.differentiable (by simp) (ρ * p.2)).hasFDerivAt.comp p.2 h1).exp
  have h3 := ((T.contDiff_cutoff.differentiable (by simp) p.2).hasFDerivAt.const_mul
    (ρ * √(2 * κ))).mul h2
  have h4 := (algebraMapCLM ℝ ℍ[ℝ]).hasFDerivAt.comp p (h3.comp p hasFDerivAt_snd)
  have h5 : fderiv ℝ (T.core κ g ρ) p v = algebraMap ℝ ℍ[ℝ]
      (ρ * (√(2 * κ) * Real.exp (g (ρ * p.2)) *
        (fderiv ℝ T.cutoff p.2 v.2 + T.cutoff p.2 * fderiv ℝ g (ρ * p.2) (ρ * v.2)))) := by
    have h6 : fderiv ℝ (T.core κ g ρ) p = _ := HasFDerivAt.fderiv h4
    rw [h6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    refine congrArg (algebraMap ℝ ℍ[ℝ]) ?_
    simp only [ContinuousLinearMap.coe_snd', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Function.comp_apply]
    ring
  have h7 := (hE' (ρ * p.2)).1
  have h8 : |fderiv ℝ T.cutoff p.2 v.2| ≤ B * ‖v.2‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hB _ (by simpa using hp.le)) _
  have h9 : |fderiv ℝ g (ρ * p.2) (ρ * v.2)| ≤ ‖realConnection g (ρ * p.2)‖ * (ρ * ‖v.2‖) := by
    refine (ContinuousLinearMap.le_of_opNorm_le _
      (norm_fderiv_le (hg.differentiable (by simp)) _) _).trans_eq ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ]
  rw [h5, norm_algebraMap', norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hρ,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  have h10 := T.cutoff_mem_Icc p.2
  have h11 : ‖fderiv ℝ T.cutoff p.2 v.2 + T.cutoff p.2 * fderiv ℝ g (ρ * p.2) (ρ * v.2)‖ ≤
      max B 1 * (1 + ρ * ‖realConnection g (ρ * p.2)‖) * ‖v.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg h10.1]
    have h12 := mul_le_mul h10.2 h9 (abs_nonneg _) zero_le_one
    have h13 := le_max_left B 1
    have h14 := le_max_right B 1
    have h15 : 0 ≤ ρ * ‖realConnection g (ρ * p.2)‖ * ‖v.2‖ := by positivity
    have h16 := norm_nonneg v.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _))
    h11 (norm_nonneg _) (by positivity)) hρ).trans_eq ?_
  ring

/-- **The core is bounded** by the scale. -/
theorem exists_norm_extend_core_le (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    ∃ C, 0 ≤ C ∧ ∀ ρ y, 0 ≤ ρ → ‖T.extend (T.core κ g ρ) y‖ ≤ C * (ρ * √(2 * κ)) := by
  obtain ⟨E, hE, hE'⟩ := h.exists_exp_le hg
  refine ⟨E, zero_le_one.trans hE, fun ρ y hρ => ?_⟩
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    have h1 := T.cutoff_mem_Icc p.2
    rw [T.extend_apply (fun _ _ => rfl) hp, core, Quaternion.norm_coe, Real.norm_of_nonneg (by
      have := h1.1; positivity), mul_comm]
    exact mul_le_mul (hE' _).1 (mul_le_of_le_one_right (by positivity) h1.2) (by
      have := h1.1; positivity) (by positivity)
  · rw [T.extend_eq_zero hy, norm_zero]
    positivity

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The core is smooth. -/
theorem contMDiff_extend_core (hg : ContDiff ℝ ∞ g) (ρ : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T.extend (T.core κ g ρ)) := by
  refine T.contMDiff_extend he (f := T.core κ g ρ) ((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp
    ((contDiff_const.mul (T.contDiff_cutoff.comp contDiff_snd)).mul (Real.contDiff_exp.comp
      (hg.comp (contDiff_const.mul contDiff_snd))))) (fun _ _ => rfl)
        (d := 2 * T.radius / 3) (by linarith [T.radius_pos]) fun p hp => ?_
  simp [core, T.cutoff_eq_zero hp]

/-- **The derivatives of the core** off small tubes. -/
theorem eventually_norm_frameDeriv_core_le (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ ρ in atTop, ∀ y ∉ T.image (R / ρ), ∀ k,
      ‖frameDeriv e k (T.extend (T.core κ g ρ)) y‖ ≤ δ * ρ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_norm_fderiv_core_le (T := T) hκ hg h
  obtain ⟨B, hB⟩ := T.exists_norm_le
  have hB0 := (norm_nonneg _).trans (hB 0).2
  have hr := T.radius_pos
  set A := C * (2 * B * T.radius + 1)
  have hA : 0 ≤ A := by positivity
  have h2 : ∀ᶠ z in cocompact ℂ, ‖realConnection g z‖ ≤ δ / (2 * (A + 1)) :=
    (h.tendsto_realConnection hκ hg).norm.eventually_le_const (by rw [norm_zero]; positivity)
  obtain ⟨R₀, -, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (Metric.cobounded_eq_cocompact (α := ℂ) ▸ h2)
  filter_upwards [eventually_gt_atTop R₀] with R hR
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * A / δ)] with ρ hρ0 h3 y hy k
  rw [div_le_iff₀ hδ] at h3
  by_cases hy' : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy'
    have h4 : (fun p => T.extend (T.core κ g ρ) (T p)) =ᶠ[𝓝 p] T.core κ g ρ := by
      filter_upwards [eventually_lt hp] with p' hp' using T.extend_apply (fun _ _ => rfl) hp'
    rw [frameDeriv_apply ((T.contMDiff_extend_core he hg ρ).mdifferentiableAt (by simp)) hp,
      h4.fderiv_eq]
    have h5 : ‖(T.field k p).2‖ ≤ 2 * B * T.radius + 1 := by
      have h6 := norm_flow_le (hB p.1).1 (hB p.1).2 (le_of_lt hp)
      fin_cases k
      · exact h6.trans (le_add_of_nonneg_right zero_le_one)
      · simp [field]
        positivity
      · simp [field]
        positivity
    have h7 : ‖realConnection g (ρ * p.2)‖ ≤ δ / (2 * (A + 1)) := by
      refine hR₀ fun h8 => hy ⟨p, (lt_div_iff₀' hρ0).2 (lt_of_le_of_lt ?_ hR), rfl⟩
      rwa [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le] at h8
    refine (h1 ρ p _ hρ0.le hp).trans ?_
    have h9 : C * ρ * (1 + ρ * ‖realConnection g (ρ * p.2)‖) * ‖(T.field k p).2‖ ≤
        C * ρ * (1 + ρ * (δ / (2 * (A + 1)))) * (2 * B * T.radius + 1) := by gcongr
    refine h9.trans ?_
    have h10 : C * ρ * (1 + ρ * (δ / (2 * (A + 1)))) * (2 * B * T.radius + 1) =
        A * ρ + ρ ^ 2 * δ / 2 * (A / (A + 1)) := by
      simp only [A]
      field_simp
    have h11 : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).2
        (le_add_of_nonneg_right zero_le_one)
    have h12 : ρ ^ 2 * δ / 2 * (A / (A + 1)) ≤ ρ ^ 2 * δ / 2 :=
      mul_le_of_le_one_right (by positivity) h11
    nlinarith
  · obtain ⟨K, hK, hKr, hK'⟩ := T.exists_isCompact (d := 2 * T.radius / 3) (by linarith)
    have h4 : T.extend (T.core κ g ρ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hy' (hKr h)] with z hz
      by_cases hz' : z ∈ T.image T.radius
      · obtain ⟨p, hp, rfl⟩ := hz'
        rw [T.extend_apply (fun _ _ => rfl) hp, core,
          T.cutoff_eq_zero (le_of_not_ge fun h => hz (hK' p h))]
        simp
      · exact T.extend_eq_zero hz'
    have h5 : frameDeriv e k (T.extend (T.core κ g ρ)) y = 0 := by
      rw [frameDeriv, h4.mfderiv_eq]
      exact frameDeriv_fun_const e k 0 y
    rw [h5, norm_zero]
    positivity

end LinearTube

end SeibergWitten.VortexLine
