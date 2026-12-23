/-
The logarithm of the second part of the spinor near a line of zeros.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.ZeroLine.MixedFlux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The logarithm of the second part of the spinor near a line of zeros

Consider a solution of the Seiberg-Witten equations near a line of zeros, over a ball on which the
second part of the spinor has no zeros. Compare it with the solutions that do not change along the
line: the logarithm of the quotient of the two second parts has a gradient which is, up to the mixed
part of the solution, a field whose divergence has the sign of the logarithm. So the integral of the
square of the logarithm over a ball is small compared with that over a larger ball.

## Main definition

* `SeibergWitten.ZeroLine.logRatio`: the logarithm of the quotient.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_logRatio_sq_le`: the energy inequality.
-/

open Complex EmbeddedContact InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Laplacian Topology

noncomputable section

namespace SeibergWitten.ZeroLine

section Energy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]

/-- An energy inequality for a function whose gradient is nearly a field with a large divergence. -/
private theorem integral_sq_le (v : ι → V) {χ ν : V → ℝ} {X : ι → V → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (hν : ∀ p ∈ tsupport χ, ContDiffAt ℝ 1 ν p)
    (hX : ∀ p ∈ tsupport χ, ∀ i, ContDiffAt ℝ 1 (X i) p)
    (h : ∀ p ∈ tsupport χ, a * ν p ^ 2 ≤ ν p * ∑ i, fderiv ℝ (X i) p (v i) + b) {S : Set V}
    (hS : MeasurableSet S) (hS1 : ∀ p ∈ S, χ p = 1) :
    a * ∫ p in S, ν p ^ 2 ∂μ ≤ ∫ p, (∑ i, (3 * (fderiv ℝ χ p (v i) * ν p) ^ 2 +
      2 * (χ p * (fderiv ℝ ν p (v i) - X i p)) ^ 2) + χ p ^ 2 * b) ∂μ := by
  let f (i : ι) (p : V) : ℝ := χ p ^ 2 * ν p * X i p
  have h0 {p : V} (hp : p ∉ tsupport χ) : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
  have h1 {p : V} (hp : p ∉ tsupport χ) : fderiv ℝ χ p = 0 := by
    by_contra h2
    exact hp (support_fderiv_subset ℝ h2)
  have h2 {F : V → ℝ} (hF : ∀ p ∉ tsupport χ, F p = 0) : tsupport F ⊆ tsupport χ :=
    closure_minimal (fun p hp => by_contra fun h3 => hp (hF p h3)) (isClosed_tsupport χ)
  have h3 (i : ι) : tsupport (f i) ⊆ tsupport χ := h2 fun p hp => by simp [f, h0 hp]
  have h4 (i : ι) : ContDiff ℝ 1 (f i) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport (f i)
    · exact ((hχ.contDiffAt.pow 2).mul (hν p (h3 i hp))).mul (hX p (h3 i hp) i)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hp)
  have h5 (i : ι) : HasCompactSupport (f i) := hs.of_isClosed_subset (isClosed_tsupport _) (h3 i)
  have h6 (i : ι) : Integrable (fun p => fderiv ℝ (f i) p (v i)) μ :=
    (((h4 i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((h5 i).fderiv_apply ℝ (v i))
  have h7 : Integrable (fun p => ∑ i, (3 * (fderiv ℝ χ p (v i) * ν p) ^ 2 +
      2 * (χ p * (fderiv ℝ ν p (v i) - X i p)) ^ 2) + χ p ^ 2 * b) μ := by
    have h8 : tsupport (fun p => ∑ i, (3 * (fderiv ℝ χ p (v i) * ν p) ^ 2 +
      2 * (χ p * (fderiv ℝ ν p (v i) - X i p)) ^ 2) + χ p ^ 2 * b) ⊆ tsupport χ :=
      h2 fun p hp => by simp [h0 hp, h1 hp]
    refine (continuous_of_tsupport fun p hp => ?_).integrable_of_hasCompactSupport
      (hs.of_isClosed_subset (isClosed_tsupport _) h8)
    have h9 := (hν p (h8 hp)).continuousAt
    have h10 := (hν p (h8 hp)).fderiv_right (m := 0) (by simp) |>.continuousAt
    have h11 (i : ι) := (hX p (h8 hp) i).continuousAt
    have h12 := (hχ.continuous_fderiv one_ne_zero).continuousAt (x := p)
    have h13 := hχ.continuous.continuousAt (x := p)
    fun_prop
  have h8 : ∫ p, ∑ i, fderiv ℝ (f i) p (v i) ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => h6 i]
    exact Finset.sum_eq_zero fun i _ =>
      AngularForm.integral_fderiv_apply_eq_zero (h4 i) (h5 i) (v i)
  have h9 := integral_add h7 (integrable_finsetSum Finset.univ fun i _ => h6 i)
  rw [h8, add_zero] at h9
  rw [← integral_const_mul, ← integral_indicator hS, ← h9]
  refine integral_mono_of_nonneg (.of_forall (indicator_nonneg fun p _ => by positivity))
    (h7.add (integrable_finsetSum _ fun i _ => h6 i)) (.of_forall fun p => ?_)
  refine (indicator_le' (g := fun p => a * (χ p * ν p) ^ 2) (fun p hp => by rw [hS1 p hp, one_mul])
    (fun p _ => by positivity) p).trans ?_
  beta_reduce
  by_cases hp : p ∈ tsupport χ
  · have h9 (i : ι) : fderiv ℝ (f i) p (v i) = (2 * χ p * fderiv ℝ χ p (v i) * ν p +
        χ p ^ 2 * fderiv ℝ ν p (v i)) * X i p + χ p ^ 2 * (ν p * fderiv ℝ (X i) p (v i)) := by
      have h10 := ((((hχ.differentiable one_ne_zero) p).hasFDerivAt.pow 2).mul
        ((hν p hp).differentiableAt one_ne_zero).hasFDerivAt).mul
          ((hX p hp i).differentiableAt one_ne_zero).hasFDerivAt
      refine (congrArg (· (v i)) h10.fderiv).trans ?_
      simp
      ring
    have h10 := mul_le_mul_of_nonneg_left (h p hp) (sq_nonneg (χ p))
    have h11 : 0 ≤ ∑ i, ((3 * (fderiv ℝ χ p (v i) * ν p) ^ 2 +
        2 * (χ p * (fderiv ℝ ν p (v i) - X i p)) ^ 2) + (2 * χ p * fderiv ℝ χ p (v i) * ν p +
        χ p ^ 2 * fderiv ℝ ν p (v i)) * X i p) := by
      refine Finset.sum_nonneg fun i _ => ?_
      nlinarith [sq_nonneg (χ p * fderiv ℝ ν p (v i) + fderiv ℝ χ p (v i) * ν p -
        χ p * (fderiv ℝ ν p (v i) - X i p) / 2), sq_nonneg (fderiv ℝ χ p (v i) * ν p -
        χ p * (fderiv ℝ ν p (v i) - X i p) / 2), sq_nonneg (fderiv ℝ χ p (v i) * ν p),
        sq_nonneg (χ p * (fderiv ℝ ν p (v i) - X i p))]
    simp_rw [h9]
    rw [Finset.sum_add_distrib (g := fun i => χ p ^ 2 * (ν p * fderiv ℝ (X i) p (v i))),
      ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib] at h11
    linarith
  · have h9 (i : ι) : fderiv ℝ (f i) p = 0 := by
      by_contra h10
      exact hp (h3 i (support_fderiv_subset ℝ h10))
    simp [h0 hp, h1 hp, h9]

omit [MeasurableSpace V] [BorelSpace V] in
variable (V) in
/-- Cut-off functions for balls. -/
private theorem exists_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∃ χ : V → ℝ, ContDiff ℝ 1 χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 (2 * L) ∧ (∀ p ∈ ball 0 L, χ p = 1) ∧
      ∀ p, χ p ^ 2 ≤ 1 ∧ ∀ v, fderiv ℝ χ p v ^ 2 ≤ C / L ^ 2 * ‖v‖ ^ 2 := by
  let f : ContDiffBump (0 : V) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  obtain ⟨M, hM⟩ := (f.contDiff.continuous_fderiv
    (n := 1) one_ne_zero).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  refine ⟨M ^ 2 + 1, by positivity, fun L hL => ⟨fun p => f (L⁻¹ • p),
    f.contDiff.comp (contDiff_const_smul _), ?_⟩⟩
  have h0 (p : V) : ‖L⁻¹ • p‖ = L⁻¹ * ‖p‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le]
  have h1 : tsupport (fun p => f (L⁻¹ • p)) ⊆ closedBall 0 (3 / 2 * L) := by
    refine closure_minimal (fun p hp => ?_) isClosed_closedBall
    have h2 : L⁻¹ • p ∈ Function.support f := hp
    rw [f.support_eq, mem_ball_zero_iff, h0, inv_mul_lt_iff₀ hL] at h2
    rw [mem_closedBall_zero_iff, mul_comm]
    exact h2.le
  refine ⟨(isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _) h1,
    h1.trans (closedBall_subset_ball (by linarith)), fun p hp => f.one_of_mem_closedBall ?_,
    fun p => ⟨pow_le_one₀ f.nonneg f.le_one, fun v => ?_⟩⟩
  · rw [mem_closedBall_zero_iff, h0, inv_mul_le_iff₀ hL]
    simpa [f] using (mem_ball_zero_iff.1 hp).le
  · have h2 : HasFDerivAt (fun p => f (L⁻¹ • p)) _ p := ((f.contDiff (n := 1)).differentiable
      one_ne_zero (L⁻¹ • p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul L⁻¹)
    have h3 : ‖fderiv ℝ f (L⁻¹ • p) (L⁻¹ • v)‖ ≤ M * (L⁻¹ * ‖v‖) :=
      h0 v ▸ (fderiv ℝ f (L⁻¹ • p)).le_of_opNorm_le (hM _) _
    rw [h2.fderiv]
    calc fderiv ℝ f (L⁻¹ • p) (L⁻¹ • v) ^ 2 ≤ (M * (L⁻¹ * ‖v‖)) ^ 2 :=
        sq_le_sq.2 (h3.trans (le_abs_self _))
      _ = M ^ 2 / L ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

end Energy

/-- The terms of order zero in the equation for the logarithm have a sign. -/
private theorem sq_le_log_mul {a b a₀ b₀ δ t s : ℝ} (hδ : 0 < δ) (hb : δ ≤ b) (hb₀ : δ ≤ b₀)
    (h : |(a * b) ^ 2 - (a₀ * b₀) ^ 2| ≤ s * δ ^ 2) (ht : |t| ≤ s) :
    δ ^ 2 * (Real.log b - Real.log b₀) ^ 2 ≤ (Real.log b - Real.log b₀) *
      (b ^ 2 - b₀ ^ 2 - (a ^ 2 - a₀ ^ 2) + t) + (s / δ) ^ 2 := by
  have hb1 : 0 < b := hδ.trans_le hb
  have hb2 : 0 < b₀ := hδ.trans_le hb₀
  set ν := Real.log b - Real.log b₀ with hν
  have h1 : b = b₀ * Real.exp ν := by
    rw [hν, Real.exp_sub, Real.exp_log hb1, Real.exp_log hb2]
    field_simp
  have h2 : 2 * δ ^ 2 * ν ^ 2 ≤ ν * (b ^ 2 - b₀ ^ 2) := by
    have h3 : b ^ 2 = b₀ ^ 2 * Real.exp (2 * ν) := by
      rw [h1, mul_pow, ← Real.exp_nat_mul]
      norm_num
    rcases le_total 0 ν with h4 | h4
    · have h5 : b₀ ^ 2 * (2 * ν) ≤ b ^ 2 - b₀ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * ν)) (sq_nonneg b₀)
        linarith
      calc 2 * δ ^ 2 * ν ^ 2 ≤ 2 * b₀ ^ 2 * ν ^ 2 := by gcongr
        _ = ν * (b₀ ^ 2 * (2 * ν)) := by ring
        _ ≤ _ := by gcongr
    · have h5 : b ^ 2 * (2 * -ν) ≤ b₀ ^ 2 - b ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * ν))) (sq_nonneg b)
        rw [show b ^ 2 * Real.exp (-(2 * ν)) = b₀ ^ 2 by
          rw [h3, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]] at h6
        linarith
      calc 2 * δ ^ 2 * ν ^ 2 ≤ 2 * b ^ 2 * ν ^ 2 := by gcongr
        _ = -ν * (b ^ 2 * (2 * -ν)) := by ring
        _ ≤ -ν * (b₀ ^ 2 - b ^ 2) := by gcongr; linarith
        _ = _ := by ring
  have h3 : -(|ν| * s) ≤ ν * (a₀ ^ 2 - a ^ 2) := by
    have h4 : a₀ ^ 2 - a ^ 2 = (a₀ * b₀) ^ 2 * (1 / b₀ ^ 2 - 1 / b ^ 2) -
        ((a * b) ^ 2 - (a₀ * b₀) ^ 2) / b ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ ν * (1 / b₀ ^ 2 - 1 / b ^ 2) := by
      rcases le_total b₀ b with h6 | h6
      · exact mul_nonneg (sub_nonneg.2 (Real.log_le_log hb2 h6)) (sub_nonneg.2 (by gcongr))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.log_le_log hb1 h6))
          (sub_nonpos.2 (by gcongr))
    have h6 : |((a * b) ^ 2 - (a₀ * b₀) ^ 2) / b ^ 2| ≤ s := by
      rw [abs_div, abs_of_nonneg (sq_nonneg b), div_le_iff₀ (by positivity)]
      exact h.trans (by gcongr; exact (abs_nonneg t).trans ht)
    have h7 : |ν * (((a * b) ^ 2 - (a₀ * b₀) ^ 2) / b ^ 2)| ≤ |ν| * s := by
      rw [abs_mul]
      gcongr
    rw [h4]
    linarith [le_abs_self (ν * (((a * b) ^ 2 - (a₀ * b₀) ^ 2) / b ^ 2)),
      mul_nonneg (sq_nonneg (a₀ * b₀)) h5]
  have h4 : -(|ν| * s) ≤ ν * t := by
    have := abs_mul ν t ▸ neg_abs_le (ν * t)
    linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg ν)]
  have h5 : 2 * (|ν| * s) ≤ δ ^ 2 * ν ^ 2 + (s / δ) ^ 2 := by
    have h6 := two_mul_le_add_sq (δ * |ν|) (s / δ)
    rw [mul_pow, sq_abs] at h6
    refine le_trans (le_of_eq ?_) h6
    field_simp
  linarith

variable {m : ℂ} {g : ℂ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {β : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- The derivative of the logarithm of a section. -/
private theorem hasFDerivAt_log_norm (hβ : DifferentiableAt ℝ β p) (h0 : β p ≠ 0) (x : ℂ × ℂ) :
    DifferentiableAt ℝ (fun q => Real.log ‖β q‖) p ∧
      fderiv ℝ (fun q => Real.log ‖β q‖) p x = (covariantDeriv A β p x / β p).re := by
  have h1 := (hβ.hasFDerivAt.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).const_mul
    (1 / 2 : ℝ)
  have h2 : (fun q => 1 / 2 * Real.log (‖β q‖ ^ 2)) = fun q => Real.log ‖β q‖ := by
    ext q
    rw [Real.log_pow]
    push_cast
    ring
  rw [h2] at h1
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, covariantDeriv, add_div, mul_div_cancel_right₀ _ h0, add_re, div_re,
    ← normSq_eq_norm_sq]
  simp [Complex.inner]
  ring

/-- The derivative of the phase of a section, which does not depend on the gauge. -/
private def phaseForm (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (β : ℂ × ℂ → ℂ) (y p : ℂ × ℂ) : ℝ :=
  (covariantDeriv A β p y / β p).im

/-- The derivative of the phase in terms of the connection. -/
private theorem phaseForm_eq (h0 : β p ≠ 0) (y : ℂ × ℂ) :
    phaseForm A β y p = (fderiv ℝ β p y / β p).im + A p y := by
  rw [phaseForm, covariantDeriv, add_div, mul_div_cancel_right₀ _ h0, add_im]
  simp

/-- The derivative of the phase is the curvature. -/
private theorem fderiv_phaseForm_sub (hA : DifferentiableAt ℝ A p) (hβ : ContDiffAt ℝ ∞ β p)
    (h0 : β p ≠ 0) (x y : ℂ × ℂ) :
    fderiv ℝ (phaseForm A β y) p x - fderiv ℝ (phaseForm A β x) p y =
      connectionCurvature A p x y := by
  have hβ2 : ContDiffAt ℝ ∞ (fderiv ℝ β) p := hβ.fderiv_right (by simp)
  have hβ1 := (hβ.differentiableAt (by simp)).hasFDerivAt
  have h1 (y : ℂ × ℂ) := imCLM.hasFDerivAt.comp p (((hβ2.differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p)).mul
      (((hasFDerivAt_inv h0).restrictScalars ℝ).comp p hβ1))
  have h2 (x y : ℂ × ℂ) : fderiv ℝ (phaseForm A β y) p x =
      (fderiv ℝ (fderiv ℝ β) p x y / β p - fderiv ℝ β p x * fderiv ℝ β p y / β p ^ 2).im +
        fderiv ℝ A p x y := by
    have h3 : phaseForm A β y =ᶠ[𝓝 p] fun q => (fderiv ℝ β q y * (β q)⁻¹).im + A q y := by
      filter_upwards [hβ.continuousAt.eventually_ne h0] with q hq
      rw [phaseForm_eq hq, div_eq_mul_inv]
    rw [h3.fderiv_eq]
    refine (congrArg (· x) ((h1 y).add (hA.hasFDerivAt.clm_apply
      (hasFDerivAt_const y p))).fderiv).trans ?_
    simp [div_eq_mul_inv]
    ring
  have h3 : fderiv ℝ (fderiv ℝ β) p x y = fderiv ℝ (fderiv ℝ β) p y x := by
    refine (hβ.isSymmSndFDerivAt ?_) _ _
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  rw [h2, h2, h3, connectionCurvature, mul_comm (fderiv ℝ β p x)]
  ring

/-- The derivatives of the logarithm and those of the phase differ by the mixed part. -/
private theorem sq_add_sq_eq (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (β : ℂ × ℂ → ℂ) (x p : ℂ × ℂ) :
    ((covariantDeriv A β p x / β p).re + phaseForm A β (I • x) p) ^ 2 +
      ((covariantDeriv A β p (I • x) / β p).re - phaseForm A β x p) ^ 2 =
        ‖delAlong A β x p‖ ^ 2 / ‖β p‖ ^ 2 := by
  rw [← div_pow, ← norm_div, delAlong, sub_div, mul_div_assoc, ← normSq_eq_norm_sq, normSq_apply,
    phaseForm, phaseForm]
  simp
  ring

/-- The frame of the product. -/
private def frame : Fin 4 → ℂ × ℂ := ![(1, 0), (I, 0), (0, 1), (0, I)]

/-- The gradient of the logarithm up to the mixed part. -/
private def field (g : ℂ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (β : ℂ × ℂ → ℂ) :
    Fin 4 → ℂ × ℂ → ℝ :=
  ![fun p => -phaseForm A β (I, 0) p, phaseForm A β (1, 0),
    fun p => fderiv ℝ g p.2 1 - phaseForm A β (0, I) p,
    fun p => fderiv ℝ g p.2 I + phaseForm A β (0, 1) p]

/-- The derivative of the phase is smooth. -/
private theorem contDiffAt_phaseForm (hA : ContDiffAt ℝ ∞ A p) (hβ : ContDiffAt ℝ ∞ β p)
    (h0 : β p ≠ 0) (y : ℂ × ℂ) : ContDiffAt ℝ ∞ (phaseForm A β y) p := by
  have h1 := (((hβ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := y))).add
    ((contDiffAt_const (c := I)).mul (ofRealCLM.contDiff.contDiffAt.comp p
      (hA.clm_apply (contDiffAt_const (c := y)))) |>.mul hβ)).mul (hβ.inv h0)
  exact imCLM.contDiff.contDiffAt.comp p h1

/-- The field is smooth. -/
private theorem contDiffAt_field (hg : ContDiff ℝ ∞ g) (hA : ContDiffAt ℝ ∞ A p)
    (hβ : ContDiffAt ℝ ∞ β p) (h0 : β p ≠ 0) (i : Fin 4) : ContDiffAt ℝ ∞ (field g A β i) p := by
  have h1 (v : ℂ) : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ g p.2 v) p :=
    (((hg.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply
      contDiff_const).contDiffAt
  have h2 := contDiffAt_phaseForm hA hβ h0
  fin_cases i
  · exact (h2 _).neg
  · exact h2 _
  · exact (h1 _).sub (h2 _)
  · exact (h1 _).add (h2 _)

/-- The divergence of the field. -/
private theorem sum_fderiv_field (hg : ContDiff ℝ ∞ g) (hA : ContDiffAt ℝ ∞ A p)
    (hβ : ContDiffAt ℝ ∞ β p) (h0 : β p ≠ 0) :
    ∑ i, fderiv ℝ (field g A β i) p (frame i) = Δ g p.2 -
      (connectionCurvature A p (1, 0) (I, 0) + connectionCurvature A p (0, 1) (0, I)) := by
  have h1 (v : ℂ) : HasFDerivAt (fun p : ℂ × ℂ => fderiv ℝ g p.2 v)
      (((fderiv ℝ (fderiv ℝ g) p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).flip v) p := by
    have h2 := (((hg.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd).clm_apply (hasFDerivAt_const v p)
    simpa using h2
  have h2 (y : ℂ × ℂ) := ((contDiffAt_phaseForm hA hβ h0 y).differentiableAt (by simp)).hasFDerivAt
  have h3 := fderiv_phaseForm_sub (hA.differentiableAt (by simp)) hβ h0
  rw [Fin.sum_univ_four, ← h3, ← h3, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (field g A β 0) p = _ from (h2 (I, 0)).neg.fderiv,
    show fderiv ℝ (field g A β 2) p = _ from ((h1 1).sub (h2 (0, I))).fderiv,
    show fderiv ℝ (field g A β 3) p = _ from ((h1 I).add (h2 (0, 1))).fderiv]
  simp [frame, field]
  ring

/-- The logarithm of the quotient of the second part of the spinor and that of a slice. -/
def logRatio (m : ℂ) (g : ℂ → ℝ) (β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  Real.log ‖β p‖ - Real.log ‖betaSection m g p.2‖

/-- The logarithm in terms of the potential. -/
private theorem logRatio_eq (hm : m ≠ 0) :
    logRatio m g β = fun q => Real.log ‖β q‖ + g q.2 - Real.log ‖m‖ := by
  ext q
  rw [logRatio, betaSection, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp,
    Real.log_mul (norm_ne_zero_iff.2 hm) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The logarithm is smooth where the second part has no zero. -/
theorem contDiffAt_logRatio (hm : m ≠ 0) (hg : ContDiff ℝ ∞ g) (hβ : ContDiffAt ℝ ∞ β p)
    (h0 : β p ≠ 0) : ContDiffAt ℝ ∞ (logRatio m g β) p := by
  rw [logRatio_eq hm]
  exact (((hβ.norm ℝ h0).log (norm_ne_zero_iff.2 h0)).add
    (hg.comp contDiff_snd).contDiffAt).sub contDiffAt_const

/-- The derivative of the logarithm. -/
theorem fderiv_logRatio (hm : m ≠ 0) (hg : DifferentiableAt ℝ g p.2) (hβ : DifferentiableAt ℝ β p)
    (h0 : β p ≠ 0) (x : ℂ × ℂ) : fderiv ℝ (logRatio m g β) p x =
      (covariantDeriv A β p x / β p).re + fderiv ℝ g p.2 x.2 := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_log_norm (A := A) hβ h0 x
  rw [logRatio_eq hm, ← h2]
  refine (congrArg (· x) ((h1.hasFDerivAt.add
    (hg.hasFDerivAt.comp p hasFDerivAt_snd)).sub_const _).fderiv).trans ?_
  simp

/-- The gradient of the logarithm is the field up to the mixed part. -/
private theorem sum_sq_sub_field (hm : m ≠ 0) (hg : DifferentiableAt ℝ g p.2)
    (hβ : DifferentiableAt ℝ β p) (h0 : β p ≠ 0) :
    ∑ i, (fderiv ℝ (logRatio m g β) p (frame i) - field g A β i p) ^ 2 =
      (‖delAlong A β (1, 0) p‖ ^ 2 + ‖delAlong A β (0, 1) p‖ ^ 2) / ‖β p‖ ^ 2 := by
  rw [add_div, ← sq_add_sq_eq, ← sq_add_sq_eq, Fin.sum_univ_four]
  simp only [fderiv_logRatio (A := A) hm hg hβ h0]
  simp [frame, field]
  ring

/-- The norm of the second part of the spinor of a slice. -/
theorem norm_betaSection_sq (m : ℂ) (g : ℂ → ℝ) (z : ℂ) :
    ‖betaSection m g z‖ ^ 2 = ‖m‖ ^ 2 * Real.exp (-(2 * g z)) := by
  rw [betaSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The mixed density is continuous. -/
theorem IsAlongZeros.continuousOn_mixedDensity {κ c K δ R : ℝ} {w : ℂ × ℂ → ℂ} {α : ℂ × ℂ → ℂ}
    (h : IsAlongZeros κ c m K δ R w A α β) : ContinuousOn (mixedDensity κ w A α β) (ball 0 R) := by
  obtain ⟨c', h', -⟩ := h.exists_isSolutionOn
  exact ZeroLine.continuousOn_mixedDensity isOpen_ball h'.contDiffOn_form h'.contDiffOn_first
    h'.contDiffOn_second h.contDiffOn_field.continuousOn

/-- **An energy inequality** for the logarithm of the second part of the spinor. -/
theorem exists_integral_logRatio_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ {κ c K ε R : ℝ} {m : ℂ} {g : ℂ → ℝ}
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, 0 < κ → m ≠ 0 →
    IsPotential κ c m g → IsAlongZeros κ c m K ε R w A α β → ∀ {δ s L : ℝ}, 0 < δ → ε ≤ s → 0 < L →
      2 * L < R → (∀ p ∈ closedBall (0 : ℂ × ℂ) (2 * L), δ ≤ ‖β p‖ ∧ δ ≤ ‖betaSection m g p.2‖ ∧
        |‖conj (α p) * β p‖ ^ 2 - ‖m * p.2‖ ^ 2| ≤ s * δ ^ 2) →
      κ * δ ^ 2 * ∫ p in ball 0 L, logRatio m g β p ^ 2 ≤ ∫ p in ball 0 (2 * L),
        (C / L ^ 2 * logRatio m g β p ^ 2 + 2 / δ ^ 2 * mixedDensity κ w A α β p +
          κ * (s / δ) ^ 2) := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff (ℂ × ℂ)
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨12 * C, by positivity, fun {κ c K ε R m g w A α β} hκ hm hg h δ s L hδ hs hL hLR hp => ?_⟩
  obtain ⟨c', h', hc'⟩ := h.exists_isSolutionOn
  obtain ⟨χ, hχ, hχs, hχL, hχ1, hχp⟩ := hcut L hL
  have hnhds {p : ℂ × ℂ} (hp : p ∈ closedBall (0 : ℂ × ℂ) (2 * L)) : ball (0 : ℂ × ℂ) R ∈ 𝓝 p :=
    isOpen_ball.mem_nhds (closedBall_subset_ball hLR hp)
  have hβ0 {p : ℂ × ℂ} (hp' : p ∈ closedBall (0 : ℂ × ℂ) (2 * L)) : β p ≠ 0 :=
    norm_pos_iff.1 (hδ.trans_le (hp p hp').1)
  have hA {p : ℂ × ℂ} (hp : p ∈ closedBall (0 : ℂ × ℂ) (2 * L)) : ContDiffAt ℝ ∞ A p :=
    h'.contDiffOn_form.contDiffAt (hnhds hp)
  have hβ {p : ℂ × ℂ} (hp : p ∈ closedBall (0 : ℂ × ℂ) (2 * L)) : ContDiffAt ℝ ∞ β p :=
    h'.contDiffOn_second.contDiffAt (hnhds hp)
  have hsub {p : ℂ × ℂ} (hp : p ∈ tsupport χ) : p ∈ closedBall (0 : ℂ × ℂ) (2 * L) :=
    ball_subset_closedBall (hχL hp)
  have hdiv (p : ℂ × ℂ) (hp' : p ∈ tsupport χ) : κ * δ ^ 2 * logRatio m g β p ^ 2 ≤
      logRatio m g β p * ∑ i, fderiv ℝ (field g A β i) p (frame i) + κ * (s / δ) ^ 2 := by
    have hpL := hsub hp'
    rw [sum_fderiv_field hg.contDiff (hA hpL) (hβ hpL) (hβ0 hpL), hg.laplacian_eq,
      h'.trace_eq p (closedBall_subset_ball hLR hpL)]
    have h1 := sq_le_log_mul (a := ‖α p‖) (a₀ := ‖p.2‖ * Real.exp (g p.2)) hδ (hp p hpL).1
      (hp p hpL).2.1 (s := s) (t := c' p - c) (by
        convert (hp p hpL).2.2 using 4
        · rw [norm_mul, norm_conj]
        · rw [betaSection, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.exp_neg]
          field_simp) ((hc' p (closedBall_subset_ball hLR hpL)).trans hs)
    have h2 : (‖p.2‖ * Real.exp (g p.2)) ^ 2 = ‖p.2‖ ^ 2 * Real.exp (2 * g p.2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      rfl
    rw [norm_betaSection_sq, h2] at h1
    change δ ^ 2 * logRatio m g β p ^ 2 ≤ logRatio m g β p * _ + _ at h1
    linarith [mul_le_mul_of_nonneg_left h1 hκ.le]
  have key := integral_sq_le (μ := volume) frame (by positivity) hχ hχs
    (fun p hp => (contDiffAt_logRatio hm hg.contDiff (hβ (hsub hp))
      (hβ0 (hsub hp))).of_le (by simp))
    (fun p hp i => (contDiffAt_field hg.contDiff (hA (hsub hp)) (hβ (hsub hp))
      (hβ0 (hsub hp)) i).of_le (by simp)) hdiv measurableSet_ball hχ1
  have h1 (p : ℂ × ℂ) (hp : p ∉ ball (0 : ℂ × ℂ) (2 * L)) : ∑ i, (3 * (fderiv ℝ χ p (frame i) *
      logRatio m g β p) ^ 2 + 2 * (χ p * (fderiv ℝ (logRatio m g β) p (frame i) -
        field g A β i p)) ^ 2) + χ p ^ 2 * (κ * (s / δ) ^ 2) = 0 := by
    have h2 : fderiv ℝ χ p = 0 := by
      by_contra h2
      exact hp (hχL (support_fderiv_subset ℝ h2))
    simp [h2, image_eq_zero_of_notMem_tsupport fun h3 => hp (hχL h3)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1] at key
  refine key.trans (integral_mono_of_nonneg (.of_forall fun p => by positivity) ?_
    (ae_restrict_of_forall_mem measurableSet_ball fun p hpL => ?_))
  · refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _)
      fun p hp => ContinuousAt.continuousWithinAt ?_).mono_set ball_subset_closedBall
    have h2 := (contDiffAt_logRatio hm hg.contDiff (hβ hp) (hβ0 hp)).continuousAt
    have h3 := h.continuousOn_mixedDensity.continuousAt (hnhds hp)
    fun_prop
  · have hp' := ball_subset_closedBall hpL
    have h2 := sum_sq_sub_field (A := A) hm (hg.contDiff.differentiable (by simp) p.2)
      ((hβ hp').differentiableAt (by simp)) (hβ0 hp')
    have h3 (i : Fin 4) : fderiv ℝ χ p (frame i) ^ 2 ≤ C / L ^ 2 := by
      refine ((hχp p).2 _).trans_eq ?_
      have : ‖frame i‖ = 1 := by fin_cases i <;> simp [frame, Prod.norm_def]
      rw [this, one_pow, mul_one]
    have h4 : (‖delAlong A β (1, 0) p‖ ^ 2 + ‖delAlong A β (0, 1) p‖ ^ 2) / ‖β p‖ ^ 2 ≤
        mixedDensity κ w A α β p / δ ^ 2 := by
      have h5 : 0 ≤ 2 * κ * ‖conj (α p) * β p - w p‖ ^ 2 := by positivity
      have h6 := pow_le_pow_left₀ hδ.le (hp p hp').1 2
      exact div_le_div₀ (by unfold mixedDensity; positivity) (le_add_of_nonneg_right h5)
        (by positivity) h6
    beta_reduce
    calc _ ≤ ∑ i, (3 * (C / L ^ 2 * logRatio m g β p ^ 2) + 2 * (fderiv ℝ (logRatio m g β) p
          (frame i) - field g A β i p) ^ 2) + 1 * (κ * (s / δ) ^ 2) := by
          simp_rw [mul_pow]
          gcongr with i
          · exact h3 i
          · exact mul_le_of_le_one_left (sq_nonneg _) (hχp p).1
          · exact (hχp p).1
      _ = 12 * C / L ^ 2 * logRatio m g β p ^ 2 + 2 * ((‖delAlong A β (1, 0) p‖ ^ 2 +
          ‖delAlong A β (0, 1) p‖ ^ 2) / ‖β p‖ ^ 2) + κ * (s / δ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ _ (2 : ℝ), h2, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ _ := by
          rw [div_mul_eq_mul_div 2, mul_div_assoc 2]
          gcongr

end SeibergWitten.ZeroLine
