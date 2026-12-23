/-
The gauge of a solution in a tube away from the vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.VortexLine.Along
import Canon.Lemmas.SeibergWitten.VortexLine.VortexGauge

/-!
# The gauge away from the vortex

Away from the origin of the discs a solution in a tube has a gauge in which the section has the
phase of `z ^ k`. If the norm of the section is near that of the radial vortex of degree `k`, then
so is the connection in this gauge, and the connection along the line is bounded.

## Main definition

* `SeibergWitten.VortexLine.outerGauge`: the change of gauge.

## Main result

* `SeibergWitten.VortexLine.exists_forall_outerGauge`
-/

open Complex Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d t : ℝ} {k : ℕ} {g : ℂ → ℝ} {P : ℂ → ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ}
  {q α b : ℝ → ℂ → ℂ} {z : ℂ}

/-- The gauge in which the section has the phase of `z ^ k`. -/
def outerGauge (k : ℕ) (α : ℝ → ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  conj (α p.1 p.2) * p.2 ^ k / ‖conj (α p.1 p.2) * p.2 ^ k‖

private theorem outerGauge_eq (hP : ∀ z, P z = z ^ k * Real.exp (g z)) (α : ℝ → ℂ → ℂ) :
    outerGauge k α = fun p => conj (α p.1 p.2) * P p.2 / ‖conj (α p.1 p.2) * P p.2‖ := by
  funext p
  have h : ‖(Real.exp (g p.2) : ℂ)‖ = Real.exp (g p.2) := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [outerGauge, hP, ← mul_assoc, norm_mul _ (Real.exp (g p.2) : ℂ), h, ofReal_mul,
    mul_div_mul_right _ _ (ofReal_ne_zero.2 (Real.exp_ne_zero _))]

/-- The outer gauge changes the connection to nearly that of the radial vortex. -/
private theorem norm_fderiv_outerGauge_plane_le (h : IsVortex κ (realConnection g) P)
    (hP : ∀ z, P z = z ^ k * Real.exp (g z))
    (hα : DifferentiableAt ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, z)) (h0 : α t z ≠ 0) (hz : z ≠ 0)
    (q : ℂ → ℂ) (w : ℂ) :
    ‖fderiv ℝ (outerGauge k α) (t, z) (0, w) +
      I * (conj w * (q z - realConnection g z)).re * outerGauge k α (t, z)‖ ≤
        ‖along q (α t) w z‖ / ‖α t z‖ + ‖along (realConnection g) P w z‖ / ‖P z‖ := by
  have hP0 : P z ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (pow_ne_zero k hz) (ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => conj (α p.1 p.2)) _ (t, z) :=
    conjCLE.hasFDerivAt.comp (t, z) hα.hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => P p.2) _ (t, z) := HasFDerivAt.comp (f := Prod.snd) (t, z)
    (h.contDiff_section.differentiable (by simp) z).hasFDerivAt hasFDerivAt_snd
  rw [outerGauge_eq hP]
  refine (norm_fderiv_phase_le (h1.mul h2).differentiableAt (mul_ne_zero (by simpa using h0) hP0)
    _ _).trans ?_
  have h3 : fderiv ℝ ((fun p : ℝ × ℂ => conj (α p.1 p.2)) * fun p => P p.2) (t, z) (0, w) +
        I * (conj w * (q z - realConnection g z)).re * (conj (α t z) * P z) =
      conj (along q (α t) w z) * P z + conj (α t z) * along (realConnection g) P w z := by
    rw [(h1.mul h2).fderiv, along_eq, along_eq, mul_sub, sub_re]
    simp [(fderiv_apply_pair hα w).1]
    ring
  refine (congrArg (‖·‖ / ‖conj (α t z) * P z‖) h3).trans_le ?_
  have h4 : 0 < ‖α t z‖ := norm_pos_iff.2 h0
  have h5 : 0 < ‖P z‖ := norm_pos_iff.2 hP0
  rw [norm_mul, norm_conj, div_add_div _ _ h4.ne' h5.ne']
  gcongr
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_conj, norm_conj]

/-- The outer gauge makes the connection along the line bounded. -/
private theorem IsTubeSolution.norm_fderiv_outerGauge_line_le
    (h : IsTubeSolution κ K ρ d ν μ s q α b) (hzd : ‖z‖ < d) (h0 : α t z ≠ 0) (hz : z ≠ 0) :
    ‖fderiv ℝ (outerGauge k α) (t, z) (1, flow (ν t) (μ t) z) +
      I * s t z * outerGauge k α (t, z)‖ ≤ K / ‖α t z‖ + k * (‖ν t‖ + ‖μ t‖) := by
  have hα : DifferentiableAt ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, z) :=
    (h.contDiffOn_first.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      hzd)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => conj (α p.1 p.2)) _ (t, z) :=
    conjCLE.hasFDerivAt.comp (t, z) hα.hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => p.2 ^ k) _ (t, z) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z))).pow k
  refine (norm_fderiv_phase_le (h1.mul h2).differentiableAt (mul_ne_zero (by simpa using h0)
    (pow_ne_zero k hz)) _ _).trans ?_
  have h3 : fderiv ℝ ((fun p : ℝ × ℂ => conj (α p.1 p.2)) * fun p => p.2 ^ k)
        (t, z) (1, flow (ν t) (μ t) z) + I * s t z * (conj (α t z) * z ^ k) =
      I * conj (del (q t) (b t) z) * z ^ k +
        conj (α t z) * (k * z ^ (k - 1) * flow (ν t) (μ t) z) := by
    have h4 := h.deriv_first t z hzd
    rw [← (fderiv_apply_pair hα _).2] at h4
    have h5 : fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, z) (1, flow (ν t) (μ t) z) =
        I * s t z * α t z - I * del (q t) (b t) z := by
      linear_combination (-I) * h4 + (fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, z)
        (1, flow (ν t) (μ t) z) - I * s t z * α t z) * I_mul_I
    rw [(h1.mul h2).fderiv]
    simp [h5]
    ring
  refine (congrArg (‖·‖ / ‖conj (α t z) * z ^ k‖) h3).trans_le ?_
  have h4 : 0 < ‖α t z‖ := norm_pos_iff.2 h0
  have h5 : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.2 hz) k
  have h6 : ‖(k * z ^ (k - 1) * flow (ν t) (μ t) z : ℂ)‖ ≤ k * (‖ν t‖ + ‖μ t‖) * ‖z‖ ^ k := by
    rw [norm_mul, norm_mul, norm_natCast, norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_flow_le_mul_norm _ _ _) (by positivity)).trans_eq ?_
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      ring
  rw [norm_mul, norm_conj, norm_pow, div_add' _ _ _ h4.ne', div_le_div_iff₀ (by positivity) h4]
  have h7 : ‖I * conj (del (q t) (b t) z) * z ^ k +
      conj (α t z) * (k * z ^ (k - 1) * flow (ν t) (μ t) z)‖ ≤
        K * ‖z‖ ^ k + ‖α t z‖ * (k * (‖ν t‖ + ‖μ t‖) * ‖z‖ ^ k) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj, norm_pow]
      exact mul_le_mul_of_nonneg_right (h.norm_second_deriv_le t z hzd).1 h5.le
    · rw [norm_mul, norm_conj]
      exact mul_le_mul_of_nonneg_left h6 h4.le
  refine (mul_le_mul_of_nonneg_right h7 h4.le).trans_eq ?_
  ring

/-- The norm of the outer gauge, and the phase of the section in it. -/
theorem norm_outerGauge (h0 : α t z ≠ 0) (hz : z ≠ 0) :
    ‖outerGauge k α (t, z)‖ = 1 ∧ outerGauge k α (t, z) * α t z = ‖α t z‖ * (z / ‖z‖) ^ k := by
  have h1 : (‖α t z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  refine ⟨?_, ?_⟩
  · rw [outerGauge, norm_div, norm_real, norm_norm, div_self]
    exact norm_ne_zero_iff.2 (mul_ne_zero (by simpa using h0) (pow_ne_zero k hz))
  · have h2 : conj (α t z) * α t z = ‖α t z‖ * ‖α t z‖ := by rw [conj_mul', sq]
    have h3 : (‖z‖ : ℂ) ^ k ≠ 0 := pow_ne_zero k (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
    simp only [outerGauge, norm_mul, norm_conj, norm_pow, ofReal_mul, ofReal_pow, div_pow]
    field_simp
    linear_combination h2

private theorem contDiffAt_outerGauge (hα : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => α p.1 p.2) (t, z))
    (h0 : α t z ≠ 0) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (outerGauge k α) (t, z) :=
  contDiffAt_phase ((conjCLE.contDiff.contDiffAt.comp (t, z) hα).mul (contDiffAt_snd.pow k))
    (mul_ne_zero (by simpa using h0) (pow_ne_zero k hz))

/-- **The outer gauge** of a solution with nearly the norm of the radial vortex. -/
theorem exists_forall_outerGauge (hκ : 0 < κ) (hv : IsVortex κ (realConnection g) P)
    (hP : ∀ z, P z = z ^ k * Real.exp (g z)) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ε ρ₀ : ℝ, 1 ≤ R ∧ 0 < ε ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ d ν μ s q α b,
      IsTubeSolution κ K ρ d ν μ s q α b → (∀ t z, ‖z‖ < d → |‖α t z‖ - ‖P z‖| ≤ ε) →
        ∀ t z, R ≤ ‖z‖ → ‖z‖ < d → 1 / 2 ≤ ‖α t z‖ ∧
          IsVortexGauge g ν μ s q δ (2 * K + k * (‖ν t‖ + ‖μ t‖)) (outerGauge k α) t z := by
  set τ : ℝ := (δ / 8) ^ 2 / 3 with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → 3 / 4 ≤ ‖P z‖ ∧ K * (1 - ‖P z‖ ^ 2) ≤ τ ∧
      ‖del (realConnection g) P z‖ ≤ δ / 8 := by
    have h1 := hv.tendsto_norm hκ
    have h2 : Filter.Tendsto (fun z => K * (1 - ‖P z‖ ^ 2)) (Filter.cocompact ℂ) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow 2)).const_mul K
    obtain ⟨c, hc, ⟨C, hC⟩, -⟩ := hv.exists_decay hκ
    have h3 : Filter.Tendsto (fun z : ℂ => C * Real.exp (-c * ‖z‖)) (Filter.cocompact ℂ) (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_neg_of_pos hc) tendsto_norm_cocompact_atTop)).const_mul C
    have h4 := (h1.eventually_const_le (by norm_num : (3 / 4 : ℝ) < 1)).and
      ((h2.eventually_le_const hτ0).and (h3.eventually_le_const (show 0 < δ / 8 by positivity)))
    rw [← cobounded_eq_cocompact] at h4
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h4
    refine ⟨R + 1, fun z hz => ?_⟩
    obtain ⟨h5, h6, h7⟩ := hR (x := z) (by simpa using by linarith)
    exact ⟨h5, h6, (hC z).trans h7⟩
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → K / ρ ≤ δ / 8 ∧ K ^ 2 / ρ ^ 2 ≤ τ := by
    refine Filter.eventually_atTop.1 (.and ?_ ?_)
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).eventually_le_const (by positivity)
    · exact (tendsto_const_nhds.div_atTop
        (Filter.tendsto_pow_atTop two_ne_zero)).eventually_le_const hτ0
  refine ⟨max R 1, min (1 / 4) (τ / (2 * K + 1)), ρ₀, le_max_right _ _, by positivity,
    fun ρ hρ d ν μ s q α b h hα t z hz hzd => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := hρ₀ ρ hρ
  obtain ⟨h1, h2, h3⟩ := hR z ((le_max_left _ _).trans hz)
  set ε : ℝ := min (1 / 4) (τ / (2 * K + 1)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h4 := (abs_le.1 (hα t z hzd)).1
  have h5 : 1 / 2 ≤ ‖α t z‖ := by linarith [min_le_left (1 / 4 : ℝ) (τ / (2 * K + 1))]
  have h0 : α t z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le ((le_max_right _ _).trans hz))
  have h6 : ‖del (q t) (α t) z‖ ≤ δ / 8 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h7 : ε ≤ 1 / 4 := min_le_left _ _
    have h8 : 1 - ‖α t z‖ ^ 2 ≤ 1 - ‖P z‖ ^ 2 + 2 * ε := by
      linarith [mul_nonneg (show 0 ≤ ‖α t z‖ - ‖P z‖ + ε by linarith)
        (show 0 ≤ ‖α t z‖ + ‖P z‖ - ε by linarith), sq_nonneg ε,
          mul_nonneg hε0 (sub_nonneg.2 (hv.norm_le_one z))]
    have h9 : 2 * K * ε ≤ τ := by
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hε0
        (by positivity)).trans_eq ?_
      field_simp
    have h10 := h.norm_del_first_sq_le t z hzd
    rw [mul_add, mul_div_assoc', ← sq] at h10
    linarith [mul_le_mul_of_nonneg_left h8 hK]
  have h7 := (h.norm_dbar_first_le t z hzd).trans hρ1
  have hαs : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => α p.1 p.2) (t, z) :=
    h.contDiffOn_first.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hzd)
  refine ⟨h5, contDiffAt_outerGauge hαs h0 hz0, (norm_outerGauge h0 hz0).1, fun w hw => ?_,
    (h.norm_fderiv_outerGauge_line_le hzd h0 hz0).trans (add_le_add_left ?_ _)⟩
  · refine (norm_fderiv_outerGauge_plane_le hv hP (hαs.differentiableAt (by simp)) h0 hz0
      (q t) w).trans ?_
    have h8 := norm_along_le (q t) (α t) w z
    have h9 := norm_along_le (realConnection g) P w z
    rw [hw, one_mul] at h8 h9
    rw [hv.dbar_eq_zero, norm_zero, add_zero] at h9
    have h10 : ‖along (q t) (α t) w z‖ / ‖α t z‖ ≤ δ / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h5 hδ.le]
    have h11 : ‖along (realConnection g) P w z‖ / ‖P z‖ ≤ δ / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h1 hδ.le]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h5 hK]

end SeibergWitten.VortexLine
