/-
Taylor coefficients of analytic functions, and their circle integrals.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Taylor coefficients

`QuantumGroup.GTL.jet f p l` is the `l`-th Taylor coefficient of `f` at `p`, obtained by iterating
`dslope`.  It is multiplicative by the rule of Leibniz, and the integral of
`(z - p)^(-l-1) f z` over a small circle around `p` is `2πi` times it.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `l`-th Taylor coefficient of `f` at `p`. -/
def jet (f : ℂ → E) (p : ℂ) (l : ℕ) : E :=
  ((Function.swap dslope p)^[l] f) p

/-- The constant coefficient is the value. -/
@[simp]
theorem jet_zero (f : ℂ → E) (p : ℂ) : jet f p 0 = f p :=
  rfl

/-- The higher coefficients are those of the difference quotient. -/
theorem jet_succ (f : ℂ → E) (p : ℂ) (l : ℕ) : jet f p (l + 1) = jet (dslope f p) p l := by
  simp [jet, Function.swap]

/-- The difference quotient of an analytic function is analytic. -/
theorem analyticAt_dslope {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (dslope f p) p :=
  let ⟨_, h⟩ := hf
  ⟨_, h.has_fpower_series_dslope_fslope⟩

/-- Functions that agree near `p` have difference quotients that agree near `p`. -/
theorem dslope_congr {f g : ℂ → E} {p : ℂ} (h : f =ᶠ[𝓝 p] g) :
    dslope f p =ᶠ[𝓝 p] dslope g p := by
  filter_upwards [h] with z hz
  rcases eq_or_ne z p with rfl | hne
  · rw [dslope_same, dslope_same, h.deriv_eq]
  · simp [dslope_of_ne _ hne, slope, hz, h.eq_of_nhds]

/-- The coefficients depend only on the germ. -/
theorem jet_congr {f g : ℂ → E} {p : ℂ} (h : f =ᶠ[𝓝 p] g) (l : ℕ) : jet f p l = jet g p l := by
  induction l generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ l ih => rw [jet_succ, jet_succ, ih (dslope_congr h)]

/-- The coefficient is the iterated derivative divided by the factorial. -/
theorem jet_eq_iteratedDeriv {f : ℂ → E} {p : ℂ} [CompleteSpace E] (hf : AnalyticAt ℂ f p)
    (l : ℕ) : jet f p l = (l.factorial : ℂ)⁻¹ • iteratedDeriv l f p := by
  obtain ⟨S, r, hS⟩ := hf
  have h := hS.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope l
  have h2 := hS.factorial_smul 1 l
  rw [jet, ← h.coeff_zero 1, ← FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff_iterate_fslope, zero_add, iteratedDeriv_eq_iteratedFDeriv]
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h2
  rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 l.factorial_ne_zero)]
  exact h2

/-- A continuous linear map passes through the coefficients. -/
theorem jet_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (l : ℕ) :
    jet (fun z => L (f z)) p l = L (jet f p l) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [jet_succ, jet_succ, ← ih (analyticAt_dslope hf)]
    congr 1
    funext z
    exact L.dslope_comp f p z fun _ => hf.differentiableAt

/-- The coefficients are additive. -/
theorem jet_add {f g : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : ℕ) :
    jet (fun z => f z + g z) p l = jet f p l + jet g p l := by
  induction l generalizing f g with
  | zero => rfl
  | succ l ih =>
    rw [jet_succ, jet_succ, jet_succ, ← ih (analyticAt_dslope hf) (analyticAt_dslope hg)]
    congr 1
    funext z
    rcases eq_or_ne z p with rfl | hne
    · simp only [dslope_same]
      exact deriv_add hf.differentiableAt hg.differentiableAt
    · simp only [dslope_of_ne _ hne, slope_def_module, add_sub_add_comm, smul_add]

/-- The coefficients are homogeneous. -/
theorem jet_smul {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (c : ℂ) (l : ℕ) :
    jet (fun z => c • f z) p l = c • jet f p l :=
  jet_clm (c • ContinuousLinearMap.id ℂ E) hf l

/-- The coefficients of a difference. -/
theorem jet_sub {f g : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : ℕ) :
    jet (fun z => f z - g z) p l = jet f p l - jet g p l := by
  have h := jet_add hf (hg.fun_const_smul (c := (-1 : ℂ))) l
  rw [jet_smul hg] at h
  simpa [neg_smul, ← sub_eq_add_neg] using h

/-- The coefficients of a finite sum. -/
theorem jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E} {p : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) p) (l : ℕ) :
    jet (fun z => ∑ i ∈ s, f i z) p l = ∑ i ∈ s, jet (f i) p l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using jet_smul (f := fun _ => (0 : E)) analyticAt_const (0 : ℂ) l
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [jet_add (hf a (mem_insert_self a s))
      (Finset.analyticAt_fun_sum _ fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- The coefficients of a constant. -/
theorem jet_const (c : E) (p : ℂ) (l : ℕ) :
    jet (fun _ : ℂ => c) p l = if l = 0 then c else 0 := by
  cases l with
  | zero => simp
  | succ l =>
    rw [jet_succ, if_neg l.succ_ne_zero]
    have h : dslope (fun _ : ℂ => c) p = fun _ => (0 : E) := by
      funext z
      rcases eq_or_ne z p with rfl | hne <;> simp [dslope_of_ne, slope_def_module, *]
    rw [h]
    simpa using jet_smul (f := fun _ : ℂ => (0 : E)) analyticAt_const (0 : ℂ) l

/-- The coefficients of `(z - p) • f z` are those of `f`, moved up by one. -/
theorem jet_sub_smul_self {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (l : ℕ) :
    jet (fun z => (z - p) • f z) p (l + 1) = jet f p l := by
  rw [jet_succ]
  refine jet_congr (.of_eq (funext fun z => ?_)) l
  rcases eq_or_ne z p with rfl | hne
  · rw [dslope_same]
    have := ((hasDerivAt_id z).sub_const z).fun_smul hf.differentiableAt.hasDerivAt
    simpa using this.deriv
  · exact dslope_sub_smul_of_ne f hne

/-- The coefficients of a linear factor times a function. -/
theorem jet_sub_smul {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (c : ℂ) (l : ℕ) :
    jet (fun z => (z - c) • f z) p l =
      (p - c) • jet f p l + if l = 0 then 0 else jet f p (l - 1) := by
  have h : (fun z => (z - c) • f z) = fun z => (p - c) • f z + (z - p) • f z := by
    funext z
    rw [← add_smul]
    congr 1
    ring
  have h2 : AnalyticAt ℂ (fun z => (z - p) • f z) p :=
    (analyticAt_id.sub analyticAt_const).fun_smul hf
  rw [h, jet_add hf.fun_const_smul h2, jet_smul hf]
  cases l with
  | zero => simp
  | succ l => simp [jet_sub_smul_self hf]

section Mul

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Leibniz rule** for the coefficients. -/
theorem jet_mul {f g : ℂ → A} {p : ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : ℕ) :
    jet (fun z => f z * g z) p l = ∑ m ∈ range (l + 1), jet f p m * jet g p (l - m) := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    have h : dslope (fun z => f z * g z) p =
        fun z => dslope f p z * g z + f p * dslope g p z := by
      funext z
      rcases eq_or_ne z p with rfl | hne
      · simp only [dslope_same]
        exact deriv_mul hf.differentiableAt hg.differentiableAt
      · simp only [dslope_of_ne _ hne, slope_def_module, smul_mul_assoc, mul_smul_comm, ← smul_add]
        congr 1
        noncomm_ring
    have hd := analyticAt_dslope hf
    have hc : AnalyticAt ℂ (fun z => f p * dslope g p z) p :=
      analyticAt_const.mul (analyticAt_dslope hg)
    rw [jet_succ, h, jet_add (f := fun z => dslope f p z * g z) (hd.mul hg) hc, ih hd,
      sum_range_succ' _ (l + 1)]
    congr 1
    · exact sum_congr rfl fun m _ => by rw [jet_succ, Nat.succ_sub_succ_eq_sub]
    · rw [jet_zero, Nat.sub_zero, jet_succ]
      exact jet_clm (ContinuousLinearMap.mul ℂ A (f p)) (analyticAt_dslope hg) l

end Mul

section Circle

variable [CompleteSpace E]

/-- The integral of `(z - p)^(-l-1) f z` over a small circle around `p` is `2πi` times the `l`-th
coefficient. -/
theorem eventually_circleIntegral_eq_jet {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (l : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∮ z in C(p, ε), ((z - p) ^ (l + 1))⁻¹ • f z) = (2 * Real.pi * Complex.I) • jet f p l := by
  induction l generalizing f with
  | zero =>
    obtain ⟨r, hr, hd⟩ := hf.exists_ball_analyticOnNhd
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    have hd' : DiffContOnCl ℂ f (Metric.ball p ε) :=
      (hd.differentiableOn.mono
        ((Metric.closedBall_subset_ball hε.2))).diffContOnCl_ball le_rfl
    simp only [zero_add, pow_one, jet_zero]
    exact hd'.circleIntegral_sub_inv_smul (Metric.mem_ball_self hε.1)
  | succ l ih =>
    obtain ⟨r, hr, hd⟩ := (analyticAt_dslope hf).exists_ball_analyticOnNhd
    filter_upwards [ih (analyticAt_dslope hf), Ioo_mem_nhdsGT hr] with ε h hε
    rw [jet_succ, ← h]
    have hsplit : ∀ z ∈ Metric.sphere p ε, ((z - p) ^ (l + 2))⁻¹ • f z =
        ((z - p) ^ (l + 2))⁻¹ • f p + ((z - p) ^ (l + 1))⁻¹ • dslope f p z := by
      intro z hz
      have hz0 : z - p ≠ 0 := sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hε.1.ne')
      have hval : f z = f p + (z - p) • dslope f p z := by simp
      conv_lhs => rw [hval]
      rw [smul_add, smul_smul]
      congr 2
      rw [pow_succ _ (l + 1), mul_inv, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
    rw [circleIntegral.integral_congr hε.1.le hsplit]
    have hc : ∀ k : ℕ, ContinuousOn (fun z : ℂ => ((z - p) ^ k)⁻¹) (Metric.sphere p ε) :=
      fun k => ((continuousOn_id.sub continuousOn_const).pow k).inv₀ fun z hz =>
        pow_ne_zero _ (sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hε.1.ne'))
    rw [circleIntegral.integral_add
      (((hc _).fun_smul continuousOn_const).circleIntegrable hε.1.le)
      (((hc _).fun_smul (hd.continuousOn.mono fun z hz => by
        simpa [Metric.mem_sphere.1 hz] using hε.2)).circleIntegrable hε.1.le),
      circleIntegral.integral_smul_const]
    have h0 : (∮ z in C(p, ε), ((z - p) ^ (l + 2))⁻¹) = 0 := by
      have := circleIntegral.integral_sub_zpow_of_ne (n := -((l : ℤ) + 2)) (by omega) p p ε
      rw [show -((l : ℤ) + 2) = -(((l + 2 : ℕ)) : ℤ) by push_cast; ring] at this
      simpa only [zpow_neg, zpow_natCast] using this
    rw [h0, zero_smul, zero_add]

end Circle

end QuantumGroup.GTL
