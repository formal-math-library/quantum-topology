/-
Nearly holomorphic sections of the same length differ by a phase.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.SeibergWitten.VortexPosition.ConeForm
import Canon.Lemmas.SeibergWitten.VortexPosition.DiscPhase

/-!
# Nearly holomorphic sections of the same length

Two sections of a line bundle over a ball that have nearly the same length, are nearly holomorphic
and do not nearly vanish differ by a phase, up to a small error, if the curvatures of the
connections are bounded. The same phase carries one connection nearly to the other.

The proof takes limits of sequences, in a gauge in which the connections are bounded. On discs in
complex lines the limits are products of holomorphic functions and functions without zeros, so they
differ by a phase, and its changes are the limits of the integrals of the difference of the
connections along segments. So the difference of the connections is nearly the derivative of a
function near the phase.

## Main results

* `SeibergWitten.VortexPosition.exists_phase_of_abs_norm_sub_le`: sections of the same length.
-/

open Complex EmbeddedContact Filter Metric Set StableMappingClass.Moduli
open AveragedPoincare (conePrimitive)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Bounded functions on an open set with a common Lipschitz constant have a subsequence that
converges locally uniformly. -/
private theorem exists_subseq_tendstoLocallyUniformlyOn {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] [ProperSpace F] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {C : ℝ}
    (h : ∀ n, ∀ x ∈ U, ‖f n x‖ ≤ C ∧ ∀ y ∈ U, ‖f n x - f n y‖ ≤ C * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContinuousOn g U ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  have := hU.locallyCompactSpace
  have heq : Equicontinuous fun n (x : U) => f n x :=
    Metric.equicontinuous_of_continuity_modulus (fun t => C * t)
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)) _ fun x y n => by
        rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        exact (h n x x.2).2 y y.2
  obtain ⟨φ, hφ, g, hg, hlim⟩ := heq.exists_subseq_tendstoLocallyUniformly fun x =>
    ⟨closedBall 0 C, isCompact_closedBall _ _, fun n => mem_closedBall_zero_iff.2 (h n x x.2).1⟩
  have hg' : Function.extend Subtype.val g 0 ∘ Subtype.val = g :=
    funext fun x => Subtype.val_injective.extend_apply g 0 x
  refine ⟨φ, Function.extend Subtype.val g 0, hφ, continuousOn_iff_continuous_domRestrict.2 ?_,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.2 ?_⟩
  · change Continuous (_ ∘ Subtype.val)
    rwa [hg']
  · rwa [hg']

/-- **A function with the given phases** and the given integrals along segments. -/
private theorem exists_eq_exp_mul {W : Fin 2 → ℂ × ℂ → ℂ} {Λ : (ℂ × ℂ) × ℂ × ℂ → ℝ}
    (hΛ : ContinuousOn Λ (ball 0 1 ×ˢ ball 0 1)) (hΛ0 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, Λ (p, p) = 0)
    (h : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ q ∈ ball (0 : ℂ × ℂ) 1, W 0 p ≠ 0 →
      W 1 q * W 0 p = exp (-(Λ (p, q) * I)) * (W 1 p * W 0 q) ∧ ∃ᶠ x in 𝓝 q, W 0 x ≠ 0)
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ ball (0 : ℂ × ℂ) 1) (h0 : W 0 p₀ ≠ 0) (h1 : ‖W 0 p₀‖ = ‖W 1 p₀‖) :
    ∃ θ : ℂ × ℂ → ℝ, ∀ p ∈ ball (0 : ℂ × ℂ) 1, W 1 p = exp (θ p * I) * W 0 p ∧
      ∀ q ∈ ball (0 : ℂ × ℂ) 1, Λ (p, q) = θ p - θ q := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, W 1 p₀ = exp (α * I) * W 0 p₀ := by
    have h2 := norm_mul_exp_arg_mul_I (W 1 p₀ / W 0 p₀)
    rw [norm_div, ← h1, div_self (norm_ne_zero_iff.2 h0), ofReal_one, one_mul, eq_div_iff h0] at h2
    exact ⟨_, h2.symm⟩
  let θ (q : ℂ × ℂ) : ℝ := α - Λ (p₀, q)
  have hθ (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ × ℂ) 1) : W 1 q = exp (θ q * I) * W 0 q := by
    refine mul_right_cancel₀ h0 ((h p₀ hp₀ q hq h0).1.trans ?_)
    rw [hα, ofReal_sub, sub_mul, sub_eq_neg_add, exp_add]
    ring
  have hθc : ContinuousOn θ (ball 0 1) :=
    continuousOn_const.sub (hΛ.comp (by fun_prop) fun q hq => ⟨hp₀, hq⟩)
  let N (x : (ℂ × ℂ) × ℂ × ℂ) : ℂ := (θ x.2 - θ x.1 + Λ x : ℝ) * I
  have hN : ContinuousOn N (ball 0 1 ×ˢ ball 0 1) :=
    (continuous_ofReal.comp_continuousOn (((hθc.comp continuousOn_snd fun x hx => hx.2).sub
      (hθc.comp continuousOn_fst fun x hx => hx.1)).add hΛ)).mul continuousOn_const
  have hB : IsOpen (ball (0 : ℂ × ℂ) 1 ×ˢ ball (0 : ℂ × ℂ) 1) := isOpen_ball.prod isOpen_ball
  have hfreq {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) :
      ∃ᶠ x in 𝓝 p, x ∈ ball (0 : ℂ × ℂ) 1 ∧ W 0 x ≠ 0 :=
    ((isOpen_ball.eventually_mem hp).and_frequently (h p₀ hp₀ p hp h0).2)
  have hN1 {p q : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) (hq : q ∈ ball (0 : ℂ × ℂ) 1)
      (h2 : W 0 p ≠ 0) (h3 : W 0 q ≠ 0) : exp (N (p, q)) = 1 := by
    have h4 := (h p hp q hq h2).1
    rw [hθ q hq, hθ p hp] at h4
    have h5 : exp (θ q * I) = exp (-(Λ (p, q) * I)) * exp (θ p * I) :=
      mul_right_cancel₀ (mul_ne_zero h3 h2) (by linear_combination h4)
    have h6 : N (p, q) = θ q * I + (Λ (p, q) * I + -(θ p * I)) := by
      simp only [N]
      push_cast
      ring
    rw [h6, exp_add, h5, ← exp_add, ← exp_add]
    ring_nf
    exact exp_zero
  have hN2 {p q : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) (hq : q ∈ ball (0 : ℂ × ℂ) 1)
      (h2 : W 0 p ≠ 0) : exp (N (p, q)) = 1 := by
    have h3 : ContinuousAt (fun x => exp (N (p, x))) q :=
      ((hN.continuousAt (hB.mem_nhds ⟨hp, hq⟩)).comp (f := fun x => (p, x)) (by fun_prop)).cexp
    exact isClosed_singleton.mem_of_frequently_of_tendsto
      ((hfreq hq).mono fun x hx => hN1 hp hx.1 h2 hx.2) h3
  have hN3 {p q : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) (hq : q ∈ ball (0 : ℂ × ℂ) 1) :
      exp (N (p, q)) = 1 := by
    have h3 : ContinuousAt (fun x => exp (N (x, q))) p :=
      ((hN.continuousAt (hB.mem_nhds ⟨hp, hq⟩)).comp (f := fun x => (x, q)) (by fun_prop)).cexp
    exact isClosed_singleton.mem_of_frequently_of_tendsto
      ((hfreq hp).mono fun x hx => hN2 hx.1 hq hx.2) h3
  refine ⟨θ, fun p hp => ⟨hθ p hp, fun q hq => ?_⟩⟩
  have := isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ × ℂ) 1).isPreconnected
  have h2 : Continuous fun x : ball (0 : ℂ × ℂ) 1 => N (p, x) :=
    hN.comp_continuous (by fun_prop) fun x => ⟨hp, x.2⟩
  have h3 := congrFun (eq_of_forall_exp_eq_exp h2 continuous_const (g := fun _ => 0)
    (fun x => (hN3 hp x.2).trans exp_zero.symm) (x₀ := ⟨p, hp⟩) (by simp [N, hΛ0 p hp])) ⟨q, hq⟩
  simp only [N, mul_eq_zero, I_ne_zero, or_false, ofReal_eq_zero] at h3
  linarith

section Limit

variable {w : ℕ → Fin 2 → ℂ × ℂ → ℂ} {A : ℕ → Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {K : ℝ} {δ : ℕ → ℝ}
  {W : Fin 2 → ℂ × ℂ → ℂ} {Λ : (ℂ × ℂ) × ℂ × ℂ → ℝ}

/-- **The phases of the limits** of two sequences of sections of the same length. -/
private theorem mul_eq_exp_mul_of_tendsto (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n i, ContDiffOn ℝ ∞ (w n i) (ball 0 2) ∧ ContDiffOn ℝ ∞ (A n i) (ball 0 2))
    (h : ∀ n i, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖w n i p‖ ≤ K ∧ |‖w n 0 p‖ - ‖w n 1 p‖| ≤ δ n ∧ ∀ x,
      |A n i p x| ≤ K * ‖x‖ ∧
      ‖covariantDeriv (A n i) (w n i) p (I • x) - I * covariantDeriv (A n i) (w n i) p x‖ ≤
        δ n * ‖x‖)
    (hW : ∀ i, ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => w n i p) atTop (𝓝 (W i p)))
    (hΛ : TendstoLocallyUniformlyOn (fun n (x : (ℂ × ℂ) × ℂ × ℂ) =>
      conePrimitive (fun p => A n 1 p - A n 0 p) x.1 x.2) Λ atTop (ball 0 2 ×ˢ ball 0 2))
    {p q : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) (hq : q ∈ ball (0 : ℂ × ℂ) 1) (h0 : W 0 p ≠ 0) :
    W 1 q * W 0 p = exp (-(Λ (p, q) * I)) * (W 1 p * W 0 q) ∧ ∃ᶠ x in 𝓝 q, W 0 x ≠ 0 := by
  rw [mem_ball_zero_iff] at hp hq
  -- a disc in the complex line through the two points
  set d := ‖p‖ + ‖q‖ with hd
  have hd0 : 0 ≤ d := by positivity
  have hd2 : d < 2 := by linarith
  set r := 4 / (6 - d) with hr
  set R := (8 - 2 * d) / (6 - d) with hR
  have hr0 : 0 < r := div_pos (by norm_num) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hR1 : 1 < R := (one_lt_div (by linarith)).2 (by linarith)
  let Y : ℂ × ℂ := (2 * r)⁻¹ • (q - p)
  let z (ζ : ℂ) : ℂ × ℂ := (2 : ℝ)⁻¹ • (p + q) + ζ • Y
  have hY : (r : ℂ) • Y = (2 : ℝ)⁻¹ • (q - p) := by
    rw [coe_smul, smul_smul, mul_inv, mul_left_comm, mul_inv_cancel₀ hr0.ne', mul_one]
  have hzp : z (-r) = p := by
    simp only [z]
    rw [neg_smul, hY]
    module
  have hzq : z r = q := by
    simp only [z]
    rw [hY]
    module
  have hz {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R) : z ζ ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff] at hζ ⊢
    have h1 : ‖(2 : ℝ)⁻¹ • (p + q)‖ ≤ d / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]
      gcongr
      exact norm_add_le p q
    have h2 : ‖ζ • Y‖ ≤ R * ((2 * r)⁻¹ * d) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖q - p‖ ≤ d := (norm_sub_le q p).trans_eq (add_comm _ _)
      gcongr
    have h3 : R * ((2 * r)⁻¹ * d) = (4 - d) * d / 4 := by
      have : 6 - d ≠ 0 := by linarith
      rw [hR, hr]
      field_simp
      ring
    refine (norm_add_le _ _).trans_lt ?_
    nlinarith
  have hzs : ContDiff ℝ ∞ z := by fun_prop
  have hzd (ζ v : ℂ) : fderiv ℝ z ζ v = v • Y := by
    have h1 : HasFDerivAt z ((ContinuousLinearMap.id ℝ ℂ).smulRight Y) ζ :=
      ((hasFDerivAt_id ζ).smul_const Y).const_add _
    rw [h1.fderiv]
    rfl
  let f (n : ℕ) (i : Fin 2) (ζ : ℂ) : ℂ := w n i (z ζ)
  let b (n : ℕ) (i : Fin 2) (ζ : ℂ) : ℂ := (A n i (z ζ) Y + I * A n i (z ζ) (I • Y)) / 2
  have hfb (n : ℕ) (i : Fin 2) :
      ContDiffOn ℝ ∞ (f n i) (ball 0 R) ∧ ContDiffOn ℝ ∞ (b n i) (ball 0 R) := by
    refine ⟨(hs n i).1.comp hzs.contDiffOn fun ζ hζ => hz hζ, ?_⟩
    have h1 (x : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun ζ => (A n i (z ζ) x : ℂ)) (ball 0 R) :=
      ofRealCLM.contDiff.comp_contDiffOn (((hs n i).2.comp hzs.contDiffOn fun ζ hζ =>
        hz hζ).clm_apply contDiffOn_const)
    exact ((h1 Y).add (contDiffOn_const.mul (h1 (I • Y)))).div_const 2
  have hnorm (n : ℕ) (i : Fin 2) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R) :
      ‖f n i ζ‖ ≤ max K (K * ‖Y‖) ∧ ‖b n i ζ‖ ≤ max K (K * ‖Y‖) ∧
        ‖wirtingerBar (f n i) ζ + I * b n i ζ * f n i ζ‖ ≤ δ n * ‖Y‖ := by
    obtain ⟨h1, h2, h3⟩ := h n i _ (hz hζ)
    have hIY : ‖I • Y‖ = ‖Y‖ := by rw [norm_smul, norm_I, one_mul]
    refine ⟨h1.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _), ?_⟩
    · have h4 := (h3 Y).1
      have h5 := (h3 (I • Y)).1
      rw [hIY] at h5
      rw [norm_div, norm_ofNat, div_le_iff₀ two_pos]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    · have h4 (v : ℂ) : fderiv ℝ (f n i) ζ v = fderiv ℝ (w n i) (z ζ) (v • Y) := by
        rw [show f n i = w n i ∘ z from rfl, fderiv_comp ζ (((hs n i).1.contDiffAt
          (isOpen_ball.mem_nhds (hz hζ))).differentiableAt (by simp))
            (hzs.differentiable (by simp) ζ), ContinuousLinearMap.comp_apply, hzd]
      have h5 : wirtingerBar (f n i) ζ + I * b n i ζ * f n i ζ =
          I * (covariantDeriv (A n i) (w n i) (z ζ) (I • Y) -
            I * covariantDeriv (A n i) (w n i) (z ζ) Y) / 2 := by
        rw [wirtingerBar, h4, h4, one_smul, covariantDeriv, covariantDeriv]
        simp only [f, b]
        linear_combination
          (fderiv ℝ (w n i) (z ζ) Y + I * A n i (z ζ) Y * w n i (z ζ)) / 2 * I_mul_I
      rw [h5, norm_div, norm_mul, norm_I, one_mul, norm_ofNat]
      exact (half_le_self (norm_nonneg _)).trans (h3 Y).2
  have hWz (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖W 0 (z ζ)‖ = ‖W 1 (z ζ)‖ ∧
      ∀ i, Tendsto (fun n => f n i ζ) atTop (𝓝 (W i (z ζ))) := by
    have hζ2 := hz (ball_subset_ball hR1.le hζ)
    refine ⟨?_, fun i => hW i _ hζ2⟩
    have h1 := ((hW 0 _ hζ2).norm.sub (hW 1 _ hζ2).norm).abs
    have h2 := tendsto_nhds_unique h1 (squeeze_zero (fun n => abs_nonneg _)
      (fun n => (h n 0 _ hζ2).2.1) hδ)
    exact sub_eq_zero.1 (abs_eq_zero.1 h2)
  have hL : TendstoUniformlyOnFilter (fun n (y : ℝ) => ∫ s in (0 : ℝ)..1, 4 * r *
      (b n 1 ((2 * s - 1) * r + y * I) - b n 0 ((2 * s - 1) * r + y * I)).re)
      (fun y => Λ (z (-r + y * I), z (r + y * I))) atTop (𝓝 0) := by
    have h1 (n : ℕ) (y : ℝ) : ∫ s in (0 : ℝ)..1, 4 * r *
        (b n 1 ((2 * s - 1) * r + y * I) - b n 0 ((2 * s - 1) * r + y * I)).re =
        conePrimitive (fun p => A n 1 p - A n 0 p) (z (-r + y * I)) (z (r + y * I)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      have e1 : z (r + y * I) - z (-r + y * I) = (2 * r) • Y := by
        simp only [z]
        rw [← coe_smul]
        push_cast
        module
      have e2 : z (-r + y * I) + s • (2 * r) • Y = z ((2 * s - 1) * r + y * I) := by
        simp only [z]
        rw [← coe_smul, ← coe_smul]
        push_cast
        module
      simp only
      rw [e1, e2, map_smul]
      simp [b]
      ring
    have h2 : Tendsto (fun y : ℝ => (z (-r + y * I), z (r + y * I))) (𝓝 0) (𝓝 (p, q)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hzp, hzq])
    have hU : ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2 ∈ 𝓝 (p, q) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
    refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
    obtain ⟨t, ht, h3⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hΛ ε hε _ (mem_of_mem_nhds hU)
    rw [nhdsWithin_eq_nhds.2 hU] at ht
    filter_upwards [h3.prod_mk (h2.eventually ht)] with x hx
    rw [h1]
    exact hx.1 _ hx.2
  have key := exp_mul_eq_of_norm_eq hr0 hr1 hR1 (g := fun i ζ => W i (z ζ))
    (by simpa using hδ.mul_const ‖Y‖) hfb hnorm hWz hL (by simpa only [hzp] using h0)
  simp only [hzp, hzq, ofReal_zero, zero_mul, add_zero] at key
  exact ⟨key.1, (hzs.continuous.tendsto' _ _ hzq).frequently key.2⟩

/-- **Nearly holomorphic sections of the same length** with bounded connections: far out in a
sequence there is a phase between them. -/
private theorem exists_angle_of_tendsto (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n i, ContDiffOn ℝ ∞ (w n i) (ball 0 2) ∧ ContDiffOn ℝ ∞ (A n i) (ball 0 2))
    (h : ∀ n i, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖w n i p‖ ≤ K ∧ |‖w n 0 p‖ - ‖w n 1 p‖| ≤ δ n ∧ ∀ x,
      |A n i p x| ≤ K * ‖x‖ ∧ ∀ y, ‖covariantDeriv (A n i) (w n i) p x‖ ≤ K * ‖x‖ ∧
        ‖covariantDeriv (A n i) (w n i) p (I • x) - I * covariantDeriv (A n i) (w n i) p x‖ ≤
          δ n * ‖x‖ ∧ |connectionCurvature (A n i) p x y| ≤ K * ‖x‖ * ‖y‖)
    (h1 : ∀ n, ∃ p ∈ ball (0 : ℂ × ℂ) 1, 1 ≤ K * ‖w n 0 p‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : ℂ × ℂ → ℝ), ContDiffOn ℝ ∞ u (ball 0 1) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 1,
      ‖exp (u q * I) * w n 0 q - w n 1 q‖ ≤ ε ∧
        ∀ x, |A n 0 q x - fderiv ℝ u q x - A n 1 q x| ≤ ε * ‖x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h 0 0 0 (mem_ball_self two_pos)).1
  have hw (n : ℕ) (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (q : ℂ × ℂ)
      (hq : q ∈ ball (0 : ℂ × ℂ) 2) : ‖w n i p - w n i q‖ ≤ (K + K * K) * ‖p - q‖ := by
    refine (convex_ball (0 : ℂ × ℂ) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hs n i).1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) hq hp
    obtain ⟨h2, -, h3⟩ := h n i z hz
    have h4 : fderiv ℝ (w n i) z x =
        covariantDeriv (A n i) (w n i) z x - I * A n i z x * w n i z := by
      rw [covariantDeriv]
      ring
    have h5 : ‖I * A n i z x * w n i z‖ ≤ K * ‖x‖ * K := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
      exact mul_le_mul (h3 x).1 h2 (norm_nonneg _) (by positivity)
    rw [h4]
    linarith [norm_sub_le (covariantDeriv (A n i) (w n i) z x) (I * A n i z x * w n i z),
      ((h3 x).2 0).1]
  let a (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ := A n 1 p - A n 0 p
  have ha (n : ℕ) : ContDiffOn ℝ ∞ (a n) (ball 0 2) := (hs n 1).2.sub (hs n 0).2
  have haK (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x : ℂ × ℂ) : |a n p x| ≤ 2 * K * ‖x‖ ∧
      ∀ y, |connectionCurvature (a n) p x y| ≤ 2 * K * ‖x‖ * ‖y‖ := by
    have h2 (i : Fin 2) := (h n i p hp).2.2 x
    refine ⟨(abs_sub (A n 1 p x) (A n 0 p x)).trans (by linarith [(h2 0).1, (h2 1).1]), fun y => ?_⟩
    have h3 (i : Fin 2) : DifferentiableAt ℝ (A n i) p :=
      ((hs n i).2.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
    have h4 : connectionCurvature (a n) p x y =
        connectionCurvature (A n 1) p x y - connectionCurvature (A n 0) p x y := by
      simp only [connectionCurvature, a]
      rw [fderiv_fun_sub (h3 1) (h3 0)]
      simp only [sub_apply]
      ring
    rw [h4]
    exact (abs_sub _ _).trans (by linarith [((h2 0).2 y).2.2, ((h2 1).2 y).2.2])
  have hL0 (n : ℕ) (p : ℂ × ℂ) : conePrimitive (a n) p p = 0 := by simp [conePrimitive]
  let F (n : ℕ) (x : (ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ × ℝ :=
    (w n 0 x.1, w n 1 x.1, conePrimitive (a n) x.1 x.2)
  have hL (n : ℕ) {x y : (ℂ × ℂ) × ℂ × ℂ} (hx : x ∈ ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2)
      (hy : y ∈ ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2) :
      |conePrimitive (a n) x.1 x.2 - conePrimitive (a n) y.1 y.2| ≤ 20 * K * ‖x - y‖ := by
    refine (abs_conePrimitive_sub_le (ha n) (haK n) hx.1 hx.2 hy.1 hy.2).trans ?_
    have h2 : K * ‖x.1 - y.1‖ ≤ K * ‖x - y‖ := by
      gcongr
      exact norm_fst_le (x - y)
    have h3 : K * ‖x.2 - y.2‖ ≤ K * ‖x - y‖ := by
      gcongr
      exact norm_snd_le (x - y)
    linarith
  let F (n : ℕ) (x : (ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ × ℝ :=
    (w n 0 x.1, w n 1 x.1, conePrimitive (a n) x.1 x.2)
  have hU : IsOpen (ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2) := isOpen_ball.prod isOpen_ball
  have hF (n : ℕ) (x : (ℂ × ℂ) × ℂ × ℂ) (hx : x ∈ ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2) :
      ‖F n x‖ ≤ 80 * K + K * K ∧ ∀ y ∈ ball (0 : ℂ × ℂ) 2 ×ˢ ball (0 : ℂ × ℂ) 2,
        ‖F n x - F n y‖ ≤ (80 * K + K * K) * ‖x - y‖ := by
    have hKK : 0 ≤ K * K := mul_nonneg hK0 hK0
    refine ⟨?_, fun y hy => ?_⟩
    · have h2 := hL n hx (y := (x.1, x.1)) ⟨hx.1, hx.1⟩
      have h3 : ‖x - (x.1, x.1)‖ ≤ 4 := by
        have h4 := norm_sub_le x.2 x.1
        have h5 := mem_ball_zero_iff.1 hx.1
        have h6 := mem_ball_zero_iff.1 hx.2
        refine norm_prod_le_iff.2 ⟨by simp, ?_⟩
        exact h4.trans (by linarith)
      have h4 : K * ‖x - (x.1, x.1)‖ ≤ K * 4 := by gcongr
      simp only [hL0, sub_zero] at h2
      exact norm_prod_le_iff.2 ⟨by linarith [(h n 0 _ hx.1).1], norm_prod_le_iff.2
        ⟨by linarith [(h n 1 _ hx.1).1], h2.trans (by linarith)⟩⟩
    · have h2 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
      have h3 (i : Fin 2) : ‖w n i x.1 - w n i y.1‖ ≤ (80 * K + K * K) * ‖x - y‖ :=
        (hw n i _ hx.1 _ hy.1).trans (by gcongr; linarith)
      exact norm_prod_le_iff.2 ⟨h3 0, norm_prod_le_iff.2 ⟨h3 1, (hL n hx hy).trans
        (by gcongr; linarith)⟩⟩
  obtain ⟨φ, G, hφ, hGc, hG⟩ := exists_subseq_tendstoLocallyUniformlyOn hU hF
  have hB {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 1) : q ∈ ball (0 : ℂ × ℂ) 2 :=
    ball_subset_ball one_le_two hq
  have hu : TendstoUniformlyOn (fun n => F (φ n)) G atTop (ball 0 1 ×ˢ ball 0 1) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).1 (hG.mono (prod_mono (closedBall_subset_ball one_lt_two)
        (closedBall_subset_ball one_lt_two)))).mono
          (prod_mono ball_subset_closedBall ball_subset_closedBall)
  let W (i : Fin 2) (p : ℂ × ℂ) : ℂ := ![(G (p, p)).1, (G (p, p)).2.1] i
  let Λ (x : (ℂ × ℂ) × ℂ × ℂ) : ℝ := (G x).2.2
  have hlim {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) := hG.tendsto_at (a := (p, p)) ⟨hp, hp⟩
  have hW (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      Tendsto (fun n => w (φ n) i p) atTop (𝓝 (W i p)) := by
    fin_cases i
    exacts [(hlim hp).fst_nhds, (hlim hp).snd_nhds.fst_nhds]
  have hWu (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ q ∈ ball (0 : ℂ × ℂ) 1, ∀ i, ‖w (φ n) i q - W i q‖ < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn q hq i
    have h2 := hn (q, q) ⟨hq, hq⟩
    rw [dist_comm, dist_eq_norm] at h2
    fin_cases i
    exacts [(norm_fst_le _).trans_lt h2, (norm_fst_le _).trans_lt ((norm_snd_le _).trans_lt h2)]
  have hΛ : TendstoLocallyUniformlyOn (fun n (x : (ℂ × ℂ) × ℂ × ℂ) =>
      conePrimitive (a (φ n)) x.1 x.2) Λ atTop (ball 0 2 ×ˢ ball 0 2) :=
    (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformlyOn hG
  have hΛ0 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 1) : Λ (p, p) = 0 := by
    have h2 := (hlim (hB hp)).snd_nhds.snd_nhds
    simp only [F, hL0] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  obtain ⟨p₀, hp₀, h0⟩ : ∃ p ∈ ball (0 : ℂ × ℂ) 1, W 0 p ≠ 0 := by
    by_contra! hc
    obtain ⟨n, hn⟩ := (hWu (1 / (K + 1)) (by positivity)).exists
    obtain ⟨p, hp, h2⟩ := h1 (φ n)
    have h3 := hn p hp 0
    rw [hc p hp, sub_zero, lt_div_iff₀ (by positivity)] at h3
    linarith [norm_nonneg (w (φ n) 0 p)]
  have hnorm : ‖W 0 p₀‖ = ‖W 1 p₀‖ := by
    have h2 := (((hW 0 p₀ (hB hp₀)).norm.sub (hW 1 p₀ (hB hp₀)).norm).abs)
    exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero
      (fun n => abs_nonneg _) (fun n => (h (φ n) 0 p₀ (hB hp₀)).2.1) (hδ.comp hφ.tendsto_atTop))))
  obtain ⟨θ, hθ⟩ := exists_eq_exp_mul
    ((continuous_snd.comp continuous_snd).comp_continuousOn (hGc.mono
      (prod_mono (ball_subset_ball one_le_two) (ball_subset_ball one_le_two)))) hΛ0
    (fun p hp q hq h2 => mul_eq_exp_mul_of_tendsto (hδ.comp hφ.tendsto_atTop)
      (fun n => hs (φ n)) (fun n i p hp => ⟨(h (φ n) i p hp).1, (h (φ n) i p hp).2.1, fun x =>
        ⟨((h (φ n) i p hp).2.2 x).1, (((h (φ n) i p hp).2.2 x).2 0).2.1⟩⟩) hW hΛ hp hq h2)
    hp₀ h0 hnorm
  have hΛu := ((uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformlyOn
    hu).congr_right (g := fun x => θ x.1 - θ x.2) fun x hx => (hθ x.1 hx.1).2 x.2 hx.2
  obtain ⟨n, ⟨u, hus, hn⟩, hn'⟩ := ((eventually_exists_abs_add_fderiv_le (fun n => ha (φ n))
    (fun n p hp x => (haK (φ n) p hp x).2) hΛu (ε := ε / (2 * (K + 1))) (by positivity)).and
      (hWu (ε / 4) (by positivity))).exists
  refine ⟨φ n, u, hus, fun q hq => ⟨?_, fun x => ?_⟩⟩
  · have h2 : exp (u q * I) * w (φ n) 0 q - w (φ n) 1 q =
        exp (θ q * I) * ((exp (I * (u q - θ q : ℝ)) - 1) * w (φ n) 0 q +
          (w (φ n) 0 q - W 0 q)) - (w (φ n) 1 q - W 1 q) := by
      have h3 : (u q : ℂ) * I = θ q * I + I * (u q - θ q : ℝ) := by
        push_cast
        ring
      rw [(hθ q hq).1, h3, exp_add]
      ring
    have h3 : ‖(exp (I * (u q - θ q : ℝ)) - 1) * w (φ n) 0 q‖ ≤ ε / (2 * (K + 1)) * K := by
      rw [norm_mul]
      exact mul_le_mul (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hn q hq).1)
        (h _ 0 q (hB hq)).1 (norm_nonneg _) (by positivity)
    have h4 : ε / (2 * (K + 1)) * K ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    linarith [hn' q hq 0, hn' q hq 1, norm_add_le ((exp (I * (u q - θ q : ℝ)) - 1) * w (φ n) 0 q)
      (w (φ n) 0 q - W 0 q)]
  · have h2 : ε / (2 * (K + 1)) ≤ ε := div_le_self hε.le (by linarith)
    have h3 : A (φ n) 0 q x - fderiv ℝ u q x - A (φ n) 1 q x = -(a (φ n) q x + fderiv ℝ u q x) := by
      simp only [a, sub_apply]
      ring
    rw [h3, abs_neg]
    exact ((hn q hq).2 x).trans (by gcongr)

end Limit

/-- **Nearly holomorphic sections of the same length** differ by a phase, if the connections are
bounded. -/
private theorem exists_angle_of_abs_norm_sub_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ (w : Fin 2 → ℂ × ℂ → ℂ) (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ),
      (∀ i, ContDiffOn ℝ ∞ (w i) (ball 0 2) ∧ ContDiffOn ℝ ∞ (A i) (ball 0 2)) →
      (∀ i, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖w i p‖ ≤ K ∧ |‖w 0 p‖ - ‖w 1 p‖| ≤ δ ∧ ∀ x,
        |A i p x| ≤ K * ‖x‖ ∧ ∀ y, ‖covariantDeriv (A i) (w i) p x‖ ≤ K * ‖x‖ ∧
          ‖covariantDeriv (A i) (w i) p (I • x) - I * covariantDeriv (A i) (w i) p x‖ ≤
            δ * ‖x‖ ∧ |connectionCurvature (A i) p x y| ≤ K * ‖x‖ * ‖y‖) →
      (∃ p ∈ ball (0 : ℂ × ℂ) 1, 1 ≤ K * ‖w 0 p‖) →
      ∃ u : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ u (ball 0 1) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 1,
        ‖exp (u p * I) * w 0 p - w 1 p‖ ≤ ε ∧
          ∀ x, |A 0 p x - fderiv ℝ u p x - A 1 p x| ≤ ε * ‖x‖ := by
  by_contra! hc
  choose w A hs h h1 hu using fun n : ℕ => hc (1 / (n + 1)) (by positivity)
  obtain ⟨n, u, hus, hn⟩ :=
    exists_angle_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hs h h1 hε
  obtain ⟨p, hp, h2⟩ := hu n u hus
  obtain ⟨x, h3⟩ := h2 (hn p hp).1
  exact h3.not_ge ((hn p hp).2 x)

/-- The derivative of a function to the circle with a given angle. -/
private theorem im_conj_exp_mul_fderiv {v : ℂ × ℂ → ℝ} {p : ℂ × ℂ}
    (hv : DifferentiableAt ℝ v p) (x : ℂ × ℂ) :
    (conj (exp (v p * I)) * fderiv ℝ (fun p => exp (v p * I)) p x).im = fderiv ℝ v p x := by
  have h1 : HasFDerivAt (fun p => exp (v p * I))
      (exp (v p * I) • (ofRealCLM.comp (fderiv ℝ v p)).smulRight I) p :=
    ((ofRealCLM.hasFDerivAt.comp p hv.hasFDerivAt).mul_const' I).cexp
  have h2 : conj (exp (v p * I)) * exp (v p * I) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    simp
  rw [h1.fderiv, smul_apply, smul_eq_mul, ← mul_assoc, h2]
  simp

/-- **Sections of the same length differ by a phase**, if they are nearly holomorphic and the
curvatures are bounded. -/
theorem exists_phase_of_abs_norm_sub_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ (w : Fin 2 → ℂ × ℂ → ℂ) (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ),
      (∀ i, ContDiffOn ℝ ∞ (w i) (ball 0 2) ∧ ContDiffOn ℝ ∞ (A i) (ball 0 2)) →
      (∀ i, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖w i p‖ ≤ K ∧ |‖w 0 p‖ - ‖w 1 p‖| ≤ δ ∧ ∀ x y,
        ‖covariantDeriv (A i) (w i) p x‖ ≤ K * ‖x‖ ∧
        ‖covariantDeriv (A i) (w i) p (I • x) - I * covariantDeriv (A i) (w i) p x‖ ≤ δ * ‖x‖ ∧
        |connectionCurvature (A i) p x y| ≤ K * ‖x‖ * ‖y‖) →
      (∃ p ∈ ball (0 : ℂ × ℂ) 1, 1 ≤ K * ‖w 0 p‖) →
      ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g (ball 0 1) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 1, ‖g p‖ = 1 ∧
        ‖g p * w 0 p - w 1 p‖ ≤ ε ∧
          ∀ x, |A 0 p x - (conj (g p) * fderiv ℝ g p x).im - A 1 p x| ≤ ε * ‖x‖ := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_angle_of_abs_norm_sub_le (2 * K) hε
  refine ⟨δ, hδ, fun w A hs h h1 => ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h 0 0 (mem_ball_self two_pos)).1
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  -- the gauge in which the connections vanish in the radial direction
  let v (i : Fin 2) : ℂ × ℂ → ℝ := conePrimitive (A i) 0
  have hv (i : Fin 2) : ContDiffOn ℝ ∞ (v i) (ball 0 2) :=
    AveragedPoincare.contDiffOn_conePrimitive isOpen_ball (convex_ball 0 2) (hs i).2 h0
  have hvd (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : DifferentiableAt ℝ (v i) p :=
    ((hv i).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  let c (i : Fin 2) (p : ℂ × ℂ) : ℂ := exp (v i p * I)
  have hc (i : Fin 2) : ContDiffOn ℝ ∞ (c i) (ball 0 2) :=
    ((ofRealCLM.contDiff.comp_contDiffOn (hv i)).mul contDiffOn_const).cexp
  have hc1 (i : Fin 2) (p : ℂ × ℂ) (_ : p ∈ ball (0 : ℂ × ℂ) 2) : ‖c i p‖ = 1 :=
    norm_exp_ofReal_mul_I _
  let A' (i : Fin 2) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ := A i p - fderiv ℝ (v i) p
  have hA' (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x : ℂ × ℂ) :
      A' i p x = A i p x - (conj (c i p) * fderiv ℝ (c i) p x).im := by
    rw [im_conj_exp_mul_fderiv (hvd i p hp)]
    rfl
  have hD (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (x : ℂ × ℂ) :
      covariantDeriv (A' i) (fun p => c i p * w i p) p x = c i p * covariantDeriv (A i) (w i) p x :=
    covariantDeriv_mul isOpen_ball (hs i).1 (hc i) (hc1 i) (hA' i) hp x
  have hn (i : Fin 2) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) (z : ℂ) : ‖c i p * z‖ = ‖z‖ := by
    rw [norm_mul, hc1 i p hp, one_mul]
  obtain ⟨u, hu, hu'⟩ := hδ' (fun i p => c i p * w i p) A'
    (fun i => ⟨(hc i).mul (hs i).1, (hs i).2.sub ((hv i).fderiv_of_isOpen isOpen_ball (by simp))⟩)
    (fun i p hp => by
      obtain ⟨h2, h3, h4⟩ := h i p hp
      rw [hn i p hp, hn 0 p hp, hn 1 p hp]
      refine ⟨by linarith, h3, fun x => ⟨?_, fun y => ?_⟩⟩
      · have h5 := abs_fderiv_conePrimitive_sub_le (hs i).2
          (fun p hp x y => ((h i p hp).2.2 x y).2.2) h0 hp x
        rw [sub_zero, abs_sub_comm] at h5
        refine h5.trans ?_
        have h6 : K * ‖x‖ * ‖p‖ ≤ K * ‖x‖ * 2 := by
          gcongr
          exact (mem_ball_zero_iff.1 hp).le
        linarith
      · rw [hD i p hp, hD i p hp, connectionCurvature_sub isOpen_ball (hs i).2 (hc i) (hc1 i)
          (hA' i) hp, mul_left_comm, ← mul_sub, hn i p hp, hn i p hp]
        obtain ⟨h5, h6, h7⟩ := h4 x y
        have h8 : 0 ≤ K * ‖x‖ := by positivity
        have h9 : 0 ≤ K * ‖x‖ * ‖y‖ := by positivity
        exact ⟨by linarith, h6, by linarith⟩)
    (by
      obtain ⟨p, hp, h2⟩ := h1
      exact ⟨p, hp, by
        rw [hn 0 p (ball_subset_ball one_le_two hp)]
        linarith⟩)
  have hB {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1) : p ∈ ball (0 : ℂ × ℂ) 2 :=
    ball_subset_ball one_le_two hp
  let θ (p : ℂ × ℂ) : ℝ := u p + v 0 p - v 1 p
  have hθ : ContDiffOn ℝ ∞ θ (ball 0 1) :=
    (hu.add ((hv 0).mono fun _ => hB)).sub ((hv 1).mono fun _ => hB)
  refine ⟨fun p => exp (θ p * I),
    ((ofRealCLM.contDiff.comp_contDiffOn hθ).mul contDiffOn_const).cexp, fun p hp =>
      ⟨norm_exp_ofReal_mul_I _, ?_, fun x => ?_⟩⟩
  · have h2 : c 1 p * (exp (θ p * I) * w 0 p - w 1 p) =
        exp (u p * I) * (c 0 p * w 0 p) - c 1 p * w 1 p := by
      have h3 : c 1 p * exp (θ p * I) = exp (u p * I) * c 0 p := by
        simp only [c, θ]
        rw [← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
      rw [mul_sub, ← mul_assoc, h3, mul_assoc]
    rw [← hn 1 p (hB hp), h2]
    exact (hu' p hp).1
  · have hy : HasFDerivAt θ (fderiv ℝ u p + fderiv ℝ (v 0) p - fderiv ℝ (v 1) p) p :=
      (((hu.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.add
        (hvd 0 p (hB hp)).hasFDerivAt).sub (hvd 1 p (hB hp)).hasFDerivAt
    refine le_of_eq_of_le (congrArg _ ?_) ((hu' p hp).2 x)
    rw [im_conj_exp_mul_fderiv hy.differentiableAt, hy.fderiv]
    simp only [A', add_apply, sub_apply]
    ring

end SeibergWitten.VortexPosition
