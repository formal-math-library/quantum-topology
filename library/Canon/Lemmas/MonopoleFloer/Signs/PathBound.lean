/-
Bounds for the solutions of evolution equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndGrowth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ModeDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bounds for solutions

Let `T` be a symmetric operator and `p` a smooth path with compact support.  The square integral of
`p' - T p` bounds that of `p'`, so with the square integral of `p` it bounds `p` at each time, also
with a weight which changes slowly.  Weak solutions which grow at most quadratically are bounded
late, if the limit of the operators has no imaginary eigenvalue.

## Main results

* `MonopoleFloer.norm_sq_le_of_solvesPath`: the bound at each time.
* `MonopoleFloer.exists_mul_norm_sq_le`: the bound with a weight.
* `MonopoleFloer.mem_weightedBounded_of_isWeak`: the late bound.
-/

open Asymptotics Filter Module MeasureTheory Set UniformSpace
open FarTopology.InstantonClosed.Cylinder FurtherProofs.InstantonKnot
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K : ℝ → End ℝ S} {f p : ℝ → S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}

/-- **The bound at each time.** -/
theorem norm_sq_le_of_solvesPath (hc : HasSmoothCore hT)
    (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) (hpc : HasCompactSupport p)
    (h : SolvesPath T K f p) (t : ℝ) :
    ‖p t‖ ^ 2 ≤ ∫ s, ‖p s‖ ^ 2 + ‖f s - K s (p s)‖ ^ 2 := by
  obtain ⟨q, hq⟩ := exists_derivative_of_contDiff hc hp
  have h0 (n : ℕ) : Continuous fun s => hT.embed n (q s) := by
    have h1 := (hp n).continuous_deriv (by simp)
    rwa [funext fun s => (hq n s).deriv] at h1
  have hTe (v : S) : (T v : Completion S) = hT.embed 1 v + hT.shiftConst • hT.embed 0 v := by
    rw [hT.embed_zero, hT.embed_apply, pow_one, hT.shiftEquiv_apply, ← Completion.coe_smul,
      ← Completion.coe_add, sub_add_cancel]
  have hd (s : ℝ) : HasDerivAt (fun s => (p s : Completion S)) (q s) s := hq 0 s
  have hd' (s : ℝ) : HasDerivAt (fun s => (T (p s) : Completion S)) (T (q s)) s := by
    simp only [hTe]
    exact (hq 1 s).add ((hq 0 s).fun_const_smul _)
  have hcp : Continuous fun s => (p s : Completion S) := (hp 0).continuous
  have hcq : Continuous fun s => (q s : Completion S) := h0 0
  have hcT : Continuous fun s => (T (p s) : Completion S) :=
    continuous_iff_continuousAt.2 fun s => (hd' s).continuousAt
  have hr (s : ℝ) : f s - K s (p s) = q s - T (p s) := by
    rw [← Completion.coe_injective S ((h s).unique (hd s))]
    abel
  have hi {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ s, p s = 0 → q s = 0 → g s = 0) :
      Integrable g := by
    refine hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hpc fun s hs => h0 s
      (image_eq_zero_of_notMem_tsupport hs) (Completion.coe_injective S ((hd s).unique ?_)))
    refine (hasDerivAt_const s (0 : Completion S)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs] with r hr
    rw [hr, Pi.zero_apply, Completion.coe_zero]
  have h1 (s : ℝ) : HasDerivAt (fun s => ‖p s‖ ^ 2) (2 * ⟪p s, q s⟫) s := by
    have h2 := (hd s).norm_sq
    simpa only [Completion.norm_coe, Completion.inner_coe] using h2
  have h2 (s : ℝ) : HasDerivAt (fun s => ⟪p s, T (p s)⟫) (2 * ⟪q s, T (p s)⟫) s := by
    have h3 := (hd s).inner ℝ (hd' s)
    simp only [Completion.inner_coe] at h3
    refine h3.congr_deriv ?_
    rw [← hT.isSymmetric, real_inner_comm]
    ring
  have hcont {a b : ℝ → S} (ha : Continuous fun s => (a s : Completion S))
      (hb : Continuous fun s => (b s : Completion S)) : Continuous fun s => ⟪a s, b s⟫ := by
    simpa only [Completion.inner_coe] using ha.inner (𝕜 := ℝ) hb
  have i1 : Integrable fun s => 2 * ⟪p s, q s⟫ :=
    hi (continuous_const.mul (hcont hcp hcq)) fun s h _ => by simp [h]
  have i2 : Integrable fun s => ‖p s‖ ^ 2 + ‖q s‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact hi ((hcont hcp hcp).add (hcont hcq hcq)) fun s h h' => by simp [h, h']
  have i3 : Integrable fun s => 2 * ⟪q s, T (p s)⟫ :=
    hi (continuous_const.mul (hcont hcq hcT)) fun s h _ => by simp [h]
  have h3 : ∫ s, 2 * ⟪q s, T (p s)⟫ = 0 := integral_eq_zero_of_hasDerivAt_of_integrable h2 i3
    (hi (hcont hcp hcT) fun s h _ => by simp [h])
  have h4 : ∫ s in Iic t, 2 * ⟪p s, q s⟫ = ‖p t‖ ^ 2 := by
    refine (integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => h1 s) i1.integrableOn
      (tendsto_const_nhds.congr' ?_)).trans (sub_zero _)
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hpc
    filter_upwards [hpc.filter_mono atBot_le_cocompact] with s hs
    simp [hs]
  have h5 : ∫ s, ‖p s‖ ^ 2 + ‖q s‖ ^ 2 - 2 * ⟪q s, T (p s)⟫ = ∫ s, ‖p s‖ ^ 2 + ‖q s‖ ^ 2 := by
    rw [integral_sub i2 i3, h3, sub_zero]
  have h6 : Integrable fun s => ‖p s‖ ^ 2 + ‖f s - K s (p s)‖ ^ 2 := by
    have h7 : Continuous fun s => ((q s - T (p s) : S) : Completion S) := by
      simp only [Completion.coe_sub]
      exact hcq.sub hcT
    simp only [hr, ← real_inner_self_eq_norm_sq]
    exact hi ((hcont hcp hcp).add (hcont h7 h7)) fun s h h' => by simp [h, h']
  calc ‖p t‖ ^ 2 ≤ ∫ s in Iic t, ‖p s‖ ^ 2 + ‖q s‖ ^ 2 := by
        rw [← h4]
        refine setIntegral_mono i1.integrableOn i2.integrableOn fun s => ?_
        have := norm_sub_sq_real (p s) (q s)
        linarith [sq_nonneg ‖p s - q s‖]
    _ ≤ ∫ s, ‖p s‖ ^ 2 + ‖q s‖ ^ 2 :=
        setIntegral_le_integral i2 (ae_of_all _ fun s => by positivity)
    _ ≤ _ := by
        rw [← h5]
        refine integral_mono (i2.sub i3) h6 fun s => ?_
        rw [hr, norm_sub_sq_real]
        linarith [sq_nonneg ‖T (p s)‖]

/-- The product of a solution with a function of the time. -/
theorem solvesPath_smul (h : SolvesPath T K f p) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) :
    SolvesPath T K (fun t => ρ t • f t + deriv ρ t • p t) fun t => ρ t • p t := fun t => by
  refine ((((hρ.differentiable (by simp) t).hasDerivAt.smul (h t)).congr_deriv ?_)
    |>.congr_of_eventuallyEq (.of_forall fun s => Completion.coe_smul _ _))
  rw [← Completion.coe_smul, ← Completion.coe_smul, ← Completion.coe_add, map_smul, map_smul]
  congr 1
  module

/-- The right hand side of a smooth solution is continuous. -/
theorem continuous_coe_of_solvesPath (hK : IsOrderZero hT K B)
    (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) (h : SolvesPath T K f p) :
    Continuous fun s => (f s : Completion S) := by
  have hcp : Continuous fun s => (p s : Completion S) := by
    simpa only [hT.embed_zero] using (hp 0).continuous
  refine ((h.continuous hp).fun_add (B.continuous.clm_apply hcp)).congr fun s => ?_
  rw [hK.apply_coe, ← Completion.coe_add, sub_add_cancel]

/-- **The weighted bound at each time.** -/
theorem exists_mul_norm_sq_le (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ → ℝ}, ContDiff ℝ ∞ ρ → (∀ t, |deriv ρ t| ≤ η * ρ t) →
      ∀ {p f : ℝ → S}, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) → HasCompactSupport p →
        SolvesPath T K f p → ∀ t,
          (ρ t * ‖p t‖) ^ 2 ≤ C * ∫ s, ρ s ^ 2 * (‖p s‖ ^ 2 + ‖f s‖ ^ 2) := by
  refine ⟨1 + 3 * (1 + η ^ 2 + ‖B‖ ^ 2), by positivity, fun {ρ} hρ hρ' {p f} hp hpc h t => ?_⟩
  have h0 : ∀ s ∉ tsupport p, p s = 0 ∧ f s = 0 := fun s hs => by
    have h1 : p s = 0 := image_eq_zero_of_notMem_tsupport hs
    have h2 := (h s).unique ((hasDerivAt_const s (0 : Completion S)).congr_of_eventuallyEq (by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs] with r hr
      rw [hr, Pi.zero_apply, Completion.coe_zero]))
    have h3 := Completion.coe_injective S (h2.trans Completion.coe_zero.symm)
    rw [h1, map_zero, map_zero, add_zero, sub_zero] at h3
    exact ⟨h1, h3⟩
  have hcp : Continuous fun s => (p s : Completion S) := by
    simpa only [hT.embed_zero] using (hp 0).continuous
  have hcf := continuous_coe_of_solvesPath hK hp h
  have hn {g : ℝ → S} (hg : Continuous fun s => (g s : Completion S)) :
      Continuous fun s => ‖g s‖ := by
    simpa only [Completion.norm_coe] using hg.norm
  have hg : Integrable fun s => ρ s ^ 2 * (‖p s‖ ^ 2 + ‖f s‖ ^ 2) :=
    ((hρ.continuous.pow 2).mul (((hn hcp).pow 2).add
      ((hn hcf).pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hpc fun s hs => by simp [h0 s hs])
  have h1 := norm_sq_le_of_solvesPath hc (p := fun t => ρ t • p t) (fun n => by
    simpa only [map_smul] using hρ.fun_smul (hp n)) hpc.smul_left (solvesPath_smul h hρ) t
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow] at h1
  rw [← integral_const_mul]
  refine h1.trans (integral_mono_of_nonneg (ae_of_all _ fun s => by positivity) (hg.const_mul _)
    (ae_of_all _ fun s => ?_))
  have h2 : ‖K s (ρ s • p s)‖ ^ 2 ≤ ‖B‖ ^ 2 * (ρ s ^ 2 * ‖p s‖ ^ 2) := by
    rw [← Completion.norm_coe, ← hK.apply_coe, Completion.coe_smul, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (((B s).le_opNorm (p s : Completion S)).trans
      (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm s) (norm_nonneg _))) 2
    rw [mul_pow, Completion.norm_coe] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (ρ s))]
  have h3 : ‖deriv ρ s • p s‖ ^ 2 ≤ η ^ 2 * (ρ s ^ 2 * ‖p s‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, ← mul_assoc, ← mul_pow η]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hρ' s) 2) (sq_nonneg _)
  have h4 : ‖ρ s • f s‖ ^ 2 = ρ s ^ 2 * ‖f s‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 : ‖ρ s • p s‖ ^ 2 = ρ s ^ 2 * ‖p s‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h6 (a b c : S) : ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    have h7 := (norm_sub_le (a + b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖),
      norm_nonneg (a + b - c), pow_le_pow_left₀ (norm_nonneg _) h7 2]
  have h7 := h6 (ρ s • f s) (deriv ρ s • p s) (K s (ρ s • p s))
  have h8 : 0 ≤ ρ s ^ 2 * ‖f s‖ ^ 2 := by positivity
  have h9 : 0 ≤ ρ s ^ 2 * ‖p s‖ ^ 2 := by positivity
  simp only [h5]
  nlinarith [mul_nonneg (sq_nonneg η) h8, mul_nonneg (sq_nonneg ‖B‖) h8]

/-- Quadratic growth is slower than every exponential growth. -/
theorem one_add_sq_le_mul_exp {η : ℝ} (hη : 0 < η) (t : ℝ) :
    1 + t ^ 2 ≤ (1 + 2 / η ^ 2) * Real.exp (η * |t|) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le (abs_nonneg t))
  have h2 := Real.one_le_exp (mul_nonneg hη.le (abs_nonneg t))
  have h3 : t ^ 2 ≤ 2 / η ^ 2 * Real.exp (η * |t|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← sq_abs t]
    nlinarith [mul_nonneg hη.le (abs_nonneg t)]
  linarith

/-- **Solutions which grow at most quadratically are bounded late**, if the limit of the operators
has no imaginary eigenvalue. -/
theorem mem_weightedBounded_of_isWeak {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T Q' : End ℝ S} (hT : RegularOperator T) {B : ℝ → Completion S →L[ℝ] Completion S}
    {B₁ : Completion S →L[ℝ] Completion S}
    (hQ' : ∀ (x : Completion S) (v : S), ⟪B₁ x, (v : Completion S)⟫ = ⟪x, (Q' v : Completion S)⟫)
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + Q') 0 τ x y → x = 0 ∧ y = 0) (hB : Continuous B)
    (hB₁ : Tendsto B atTop (𝓝 B₁)) {f x : ℝ → Completion S} (hf : Continuous f) {R : ℝ}
    (hfR : ∀ t, R ≤ |t| → f t = 0) (hx : Continuous x) {A : ℝ} (hA : ∀ t, ‖x t‖ ≤ A * (1 + t ^ 2))
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x) {η : ℝ} (hη : 0 < η) :
    x ∈ weightedBounded (weightExponent η 0) := by
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  have hg {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
      ‖x t‖ ≤ A * (1 + 2 / κ ^ 2) * Real.exp (κ * |t|) :=
    (hA t).trans ((mul_le_mul_of_nonneg_left (one_add_sq_le_mul_exp hκ t) hA0).trans_eq
      (mul_assoc _ _ _).symm)
  obtain ⟨κ, hκ, h⟩ := hT.exists_isBigO_atTop hQ' hgap
  have h1 : x =O[atTop] fun t => Real.exp (-0 * t) := by
    refine h hw hB hf hx hB₁ (.of_bound (A * (1 + 2 / κ ^ 2)) ?_) κ le_rfl
      (EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)) 0 hκ
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simpa [abs_of_nonneg ht] using hg hκ t
    · filter_upwards [eventually_ge_atTop R] with t ht using hfR t (ht.trans (le_abs_self t))
  obtain ⟨C, hC⟩ := h1.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := N)).exists_bound_of_continuousOn hx.continuousOn
  refine mem_weightedBounded_weightExponent_iff.2 ⟨hx, ⟨A * (1 + 2 / η ^ 2), fun t ht => ?_⟩,
    max C D, fun t ht => ?_⟩
  · simpa [abs_of_nonpos ht] using hg hη t
  · rcases le_total N t with h2 | h2
    · exact (hN t h2).trans (by simp)
    · exact (hD t ⟨ht, h2⟩).trans (by simp)

end MonopoleFloer
