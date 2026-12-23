/-
The limit of integrals over the zeros of sections near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.Sheet
import Canon.Lemmas.SeibergWitten.VortexPosition.TestFunctions
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroVariation

/-!
# The limit of the variation of the zeros

The zeros of a section near a simple holomorphic curve are one sheet. The integral of a two-form
over it differs from that over the curve. Divided by the distance of the sheet from the curve, the
difference tends to the integral of the differential of the two-form over the displacement.

## Main result

* `SeibergWitten.VortexPosition.tendsto_integral_formProduct`
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set Topology
open SeibergWitten.MovingPath (formProduct)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Products of values of a two-form with compact support. -/
private theorem integrable_apply_mul {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hs : tsupport θ ⊆ U)
    {τ : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℝ} (hτ : ∀ x y, ContinuousOn (fun p => τ p x y) U)
    (x y x' y' : ℂ × ℂ) : Integrable fun p => θ p ![x, y] * τ p x' y' := by
  have h1 : tsupport (fun p => θ p ![x, y]) ⊆ tsupport θ :=
    closure_mono fun p hp h1 => hp (by simp [h1])
  have h2 : Continuous fun p => θ p ![x, y] := (continuous_eval_const _).comp hθ
  refine ((h2.continuousOn.mul (hτ x' y')).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_left.trans (h1.trans hs))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.of_isClosed_subset (isClosed_tsupport _) h1))

/-- Products of a two-form with compact support. -/
private theorem integrable_formProduct {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hs : tsupport θ ⊆ U)
    {τ : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℝ} (hτ : ∀ x y, ContinuousOn (fun p => τ p x y) U) :
    Integrable fun p => formProduct (fun x y => θ p ![x, y]) (τ p) := by
  have hi := integrable_apply_mul hθ hc hU hs hτ
  exact (((((hi _ _ _ _).sub (hi _ _ _ _)).add (hi _ _ _ _)).add (hi _ _ _ _)).sub
    (hi _ _ _ _)).add (hi _ _ _ _)

/-- The derivatives of a function with compact support are bounded. -/
private theorem exists_bound_derivs {h : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    ∃ M, ∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn
    (f := fun p => |h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * 1)
    (hh.continuous.abs.add (((hh.continuous_fderiv (by simp)).norm.add ((hh.fderiv_right (m := ∞)
      (by simp)).continuous_fderiv (by simp)).norm).mul continuous_const)).continuousOn
  refine ⟨|C|, fun p => ?_⟩
  have h1 : ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ =
      |h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * 1 := by
    rw [mul_one, add_assoc, Real.norm_eq_abs]
  rw [h1]
  by_cases hp : p ∈ tsupport h
  · exact (le_abs_self _).trans ((hC p hp).trans (le_abs_self C))
  · exact (abs_add_mul_eq_zero hp 1).trans_le (abs_nonneg C)

/-- Integrals of products with a two-form are bounded if those with functions are. -/
private theorem exists_abs_integral_formProduct_le {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hs : tsupport θ ⊆ U) : ∃ M, 0 ≤ M ∧ ∀ (τ : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℝ) (B : ℝ),
      (∀ x y, ContinuousOn (fun p => τ p x y) U) →
      (∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ U → ∀ M,
        (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) → ∀ x y,
          |∫ p, h p * τ p x y| ≤ B * ‖x‖ * ‖y‖ * M) →
      |∫ p, formProduct (fun x y => θ p ![x, y]) (τ p)| ≤ B * M := by
  have h1 (x y : ℂ × ℂ) : ContDiff ℝ ∞ (fun p => θ p ![x, y]) ∧
      HasCompactSupport (fun p => θ p ![x, y]) ∧ tsupport (fun p => θ p ![x, y]) ⊆ U := by
    have h2 : tsupport (fun p => θ p ![x, y]) ⊆ tsupport θ :=
      closure_mono fun p hp h2 => hp (by simp [h2])
    exact ⟨(ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp hθ,
      hc.of_isClosed_subset (isClosed_tsupport _) h2, h2.trans hs⟩
  choose M hM using fun x y => exists_bound_derivs (h1 x y).1 (h1 x y).2.1
  have hM0 x y : 0 ≤ M x y := le_trans (by positivity) (hM x y 0)
  refine ⟨M (1, 0) (I, 0) + M (1, 0) (0, 1) + M (1, 0) (0, I) + M (I, 0) (0, 1) +
    M (I, 0) (0, I) + M (0, 1) (0, I), by
      have := hM0 (1, 0) (I, 0)
      have := hM0 (1, 0) (0, 1)
      have := hM0 (1, 0) (0, I)
      have := hM0 (I, 0) (0, 1)
      have := hM0 (I, 0) (0, I)
      have := hM0 (0, 1) (0, I)
      positivity, fun τ B hτ h => ?_⟩
  let f (x y x' y' p : ℂ × ℂ) : ℝ := θ p ![x, y] * τ p x' y'
  have hi (x y x' y' : ℂ × ℂ) : Integrable (f x y x' y') :=
    integrable_apply_mul hθ.continuous hc hU hs hτ x y x' y'
  have h3 (x y x' y' : ℂ × ℂ) (hx : ‖x'‖ = 1) (hy : ‖y'‖ = 1) :
      |∫ p, f x y x' y' p| ≤ B * M x y := by
    obtain ⟨a1, a2, a3⟩ := h1 x y
    simpa [hx, hy] using h _ a1 a2 a3 (M x y) (hM x y) x' y'
  have h4 : ∫ p, formProduct (fun x y => θ p ![x, y]) (τ p) = ∫ p, (f (1, 0) (I, 0) (0, 1) (0, I) -
    f (1, 0) (0, 1) (I, 0) (0, I) + f (1, 0) (0, I) (I, 0) (0, 1) + f (I, 0) (0, 1) (1, 0) (0, I) -
      f (I, 0) (0, I) (1, 0) (0, 1) + f (0, 1) (0, I) (1, 0) (I, 0)) p := rfl
  rw [h4, integral_add' (((((hi _ _ _ _).sub (hi _ _ _ _)).add (hi _ _ _ _)).add
    (hi _ _ _ _)).sub (hi _ _ _ _)) (hi _ _ _ _), integral_sub' ((((hi _ _ _ _).sub
      (hi _ _ _ _)).add (hi _ _ _ _)).add (hi _ _ _ _)) (hi _ _ _ _), integral_add'
        (((hi _ _ _ _).sub (hi _ _ _ _)).add (hi _ _ _ _)) (hi _ _ _ _), integral_add'
          ((hi _ _ _ _).sub (hi _ _ _ _)) (hi _ _ _ _), integral_sub' (hi _ _ _ _) (hi _ _ _ _)]
  have n1 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
  have n2 : ‖((I, 0) : ℂ × ℂ)‖ = 1 := by simp
  have n3 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp
  have n4 : ‖((0, I) : ℂ × ℂ)‖ = 1 := by simp
  have b1 := abs_le.1 (h3 (1, 0) (I, 0) _ _ n3 n4)
  have b2 := abs_le.1 (h3 (1, 0) (0, 1) _ _ n2 n4)
  have b3 := abs_le.1 (h3 (1, 0) (0, I) _ _ n2 n3)
  have b4 := abs_le.1 (h3 (I, 0) (0, 1) _ _ n1 n4)
  have b5 := abs_le.1 (h3 (I, 0) (0, I) _ _ n1 n3)
  have b6 := abs_le.1 (h3 (0, 1) (0, I) _ _ n1 n2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Sections with the same curvature** against a two-form. -/
theorem exists_abs_integral_sub_integral_le {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hs : tsupport θ ⊆ U) : ∃ M, 0 ≤ M ∧ ∀ (w : Fin 2 → ℂ × ℂ → ℂ)
      (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (B : ℝ),
      (∀ k, ContDiffOn ℝ ∞ (w k) U ∧ ContDiffOn ℝ ∞ (A k) U) →
      (∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ U → ∀ M,
        (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) → ∀ x y,
          |∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
            windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
              connectionCurvature (A 0) p x y))| ≤ B * ‖x‖ * ‖y‖ * M) →
      ∫ p, formProduct (fun x y => θ p ![x, y]) (fun x y =>
        connectionCurvature (A 1) p x y - connectionCurvature (A 0) p x y) = 0 →
      |(∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm (w 1) (A 1) p ![x, y]) -
        ∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm (w 0) (A 0) p ![x, y]| ≤
          B * M := by
  obtain ⟨M, hM, h1⟩ := exists_abs_integral_formProduct_le hθ hc hU hs
  refine ⟨M, hM, fun w A B hwA hB h0 => ?_⟩
  have hw k := continuousOn_windingForm hU (hwA k).1 (hwA k).2
  have hA (x y : ℂ × ℂ) : ContinuousOn (fun p => connectionCurvature (A 1) p x y -
      connectionCurvature (A 0) p x y) U :=
    ((contDiffOn_connectionCurvature hU (hwA 1).2 x y).sub
      (contDiffOn_connectionCurvature hU (hwA 0).2 x y)).continuousOn
  let σ (p x y : ℂ × ℂ) : ℝ := 2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
    windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
      connectionCurvature (A 0) p x y)
  have h2 := h1 σ B
    (fun x y => (continuousOn_const.mul ((hw 1 x y).sub (hw 0 x y))).add (hA x y)) hB
  have iw k := integrable_formProduct hθ.continuous hc hU hs (hw k)
  have iA := integrable_formProduct hθ.continuous hc hU hs hA
  have h3 : ∫ p, formProduct (fun x y => θ p ![x, y]) (σ p) = 2 * Real.pi *
    ((∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm (w 1) (A 1) p ![x, y]) -
      ∫ p, formProduct (fun x y => θ p ![x, y]) fun x y => windingForm (w 0) (A 0) p ![x, y]) := by
    rw [← integral_sub (iw 1) (iw 0), ← integral_const_mul, ← add_zero (∫ _, 2 * Real.pi * _),
      ← h0]
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_))
      (integral_add (((iw 1).sub (iw 0)).const_mul _) iA)
    simp only [formProduct, σ]
    ring
  rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at h2
  refine (le_mul_of_one_le_left (abs_nonneg _) ?_).trans h2
  linarith [Real.pi_gt_three]

variable {K : ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {r δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {G : ℂ → ℂ}
  (hr : Tendsto r atTop atTop) (hJ : IsAlongAxis J K)
  (hL : ∀ n ζ x, ‖ζ‖ < 2 → L n (ζ, 0) (I • x) = I • L n (ζ, 0) x)
  (h : ∀ n, IsNearAxis J K (r n) (δ n) (w n) (A n))
  (ht : ∀ n, HasVortexTrace (L n) K (r n) (ball 0 2) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝[>] 0)) (hδr : ∀ n, 1 ≤ K * δ n * √(r n))
  (hG : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ z : ℕ → ℂ,
    (∀ᶠ n in atTop, z n ∈ ball (0 : ℂ) 1 ∧ w n (ζ, z n) = 0) →
      Tendsto (fun n => (δ n)⁻¹ • z n) atTop (𝓝 (G ζ)))

include hr hJ hL h ht hδ hδr hG

/-- The first moments of the zeros, divided by the distance. -/
private theorem tendsto_zeroMoment : (∃ C, ∀ᶠ n in atTop,
      ContinuousOn (zeroMoment (w n) (A n)) (ball 0 1) ∧
    ∀ ζ ∈ ball (0 : ℂ) 1, ‖(δ n)⁻¹ • zeroMoment (w n) (A n) ζ‖ ≤ C) ∧
    ∀ ζ ∈ ball (0 : ℂ) 1,
      Tendsto (fun n => (δ n)⁻¹ • zeroMoment (w n) (A n) ζ) atTop (𝓝 (G ζ)) := by
  have hr0 (n : ℕ) : r n = 2 * (1 / 2) * √(r n) ^ 2 := by
    have h1 : 0 < √(r n) := by
      refine (Real.sqrt_nonneg _).lt_of_ne fun h2 => ?_
      have h3 := hδr n
      rw [← h2, mul_zero] at h3
      linarith
    rw [Real.sq_sqrt (Real.sqrt_pos.1 h1).le]
    ring
  have h' n : IsNearAxis J K (2 * (1 / 2) * √(r n) ^ 2) (δ n) (w n) (A n) := hr0 n ▸ h n
  have ht' n : HasVortexTrace (L n) K (2 * (1 / 2) * √(r n) ^ 2) (ball 0 2) (w n) (A n) :=
    hr0 n ▸ ht n
  have hρ := Real.tendsto_sqrt_atTop.comp hr
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  obtain ⟨C, hC, h1⟩ := exists_bound_zeroMoment one_half_pos hρ (fun _ => hJ) h' hδ0 hδr
  obtain ⟨C₁, hC₁, h2⟩ := exists_exists_eq_zero K
  refine ⟨⟨C, ?_⟩, fun ζ hζ => ?_⟩
  · filter_upwards [h1] with n ⟨a1, a2, a3⟩
    refine ⟨a2.continuousOn, fun ζ hζ => ?_⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg a1.le, inv_mul_le_iff₀ a1, mul_comm]
    exact (a3 ζ hζ).1
  · have h3 : Tendsto (fun n => C₁ * δ n) atTop (𝓝 0) := by simpa using hδ0.const_mul C₁
    have h4 : ∀ᶠ n in atTop, ∃ z, z ∈ ball (0 : ℂ) 1 ∧ w n (ζ, z) = 0 := by
      filter_upwards [hr.eventually_ge_atTop C₁, h3.eventually_le_const one_pos] with n a1 a2
        using h2 J _ _ _ _ a1 a2 hJ (h n) ζ hζ
    obtain ⟨z, hz⟩ := h4.choice
    have h5 : Tendsto (fun n => (δ n)⁻¹ • (z n - zeroMoment (w n) (A n) ζ)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hz, hδ1, eventually_norm_sub_zeroMoment_le one_half_pos hρ (fun _ => hJ) hL
        h' ht' hδ0 hδr (mem_ball_zero_iff.1 hζ) (show 0 < ε / (2 * (|K| + 1)) by positivity)]
        with n a1 (a2 : 0 < δ n) a3
      have a4 := a3 ζ (mem_closedBall_zero_iff.2 le_rfl) (z n) a1.1 a1.2
      rw [Function.comp_apply, le_div_iff₀ (by positivity)] at a4
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg a2.le, inv_mul_lt_iff₀ a2]
      set x := ‖z n - zeroMoment (w n) (A n) ζ‖
      have a5 : 0 ≤ √(r n) * x := by positivity
      have a6 : x ≤ δ n * (|K| * (√(r n) * x)) := by
        calc x ≤ x * (K * δ n * √(r n)) := le_mul_of_one_le_right (norm_nonneg _) (hδr n)
          _ = δ n * (K * (√(r n) * x)) := by ring
          _ ≤ _ := by gcongr; exact le_abs_self K
      have a7 : |K| * (√(r n) * x) < ε := by linarith
      exact a6.trans_lt (mul_lt_mul_of_pos_left a7 a2)
    have h6 := (hG ζ hζ z hz).sub h5
    rw [sub_zero] at h6
    exact h6.congr fun n => by rw [← smul_sub, sub_sub_cancel]

/-- **The limit of the variation**: the integral of a two-form over the zeros. -/
theorem tendsto_integral_formProduct {θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ ball 0 1) :
    Tendsto (fun n => (δ n)⁻¹ * ((∫ p, formProduct (fun x y => θ p ![x, y])
        fun x y => windingForm (w n) (A n) p ![x, y]) - ∫ ζ : ℂ, θ (ζ, 0) ![(1, 0), (I, 0)])) atTop
      (𝓝 (∫ ζ in ball (0 : ℂ) 1, extDeriv θ (ζ, 0) ![(0, G ζ), (1, 0), (I, 0)])) := by
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  obtain ⟨⟨C, h1⟩, h2⟩ := tendsto_zeroMoment hr hJ hL h ht hδ hδr hG
  let a (c ζ : ℂ) : ℝ := extDeriv θ (ζ, 0) ![(0, c), (1, 0), (I, 0)]
  have ha (c : ℂ) : Continuous (a c) :=
    (continuous_eval_const (F := (ℂ × ℂ) [⋀^Fin 3]→L[ℝ] ℝ) _).comp
      (((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ).continuous.comp
        (hθ.continuous_fderiv (by simp))).comp (continuous_id.prodMk continuous_const))
  have hac (c ζ : ℂ) : a c ζ = c.re * a 1 ζ + c.im * a I ζ := by
    have h3 : ((0, c) : ℂ × ℂ) = c.re • (0, 1) + c.im • (0, I) := by simp [re_add_im]
    simp only [a]
    rw [h3, ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
      ContinuousAlternatingMap.vecCons_smul, smul_eq_mul, smul_eq_mul]
  have hi (c : ℂ) : IntegrableOn (a c) (ball 0 1) :=
    ((ha c).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have h3 : Tendsto (fun n => ∫ ζ in ball (0 : ℂ) 1, a ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) ζ)
      atTop (𝓝 (∫ ζ in ball (0 : ℂ) 1, a (G ζ) ζ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => C * (|a 1 ζ| + |a I ζ|)) ?_ ?_
      (((hi 1).abs.add (hi I).abs).const_mul C) ?_
    · filter_upwards [h1] with n hn
      have a1 := hn.1.const_smul (δ n)⁻¹
      exact (((continuous_re.comp_continuousOn a1).mul (ha 1).continuousOn).add
        ((continuous_im.comp_continuousOn a1).mul (ha I).continuousOn)).aestronglyMeasurable
          measurableSet_ball |>.congr (.of_forall fun ζ => (hac _ ζ).symm)
    · filter_upwards [h1] with n hn
      refine (ae_restrict_mem measurableSet_ball).mono fun ζ hζ => ?_
      have a1 := hn.2 ζ hζ
      rw [hac, Real.norm_eq_abs, mul_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans a1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ((abs_im_le_norm _).trans a1) (abs_nonneg _))
    · refine (ae_restrict_mem measurableSet_ball).mono fun ζ hζ => ?_
      have a1 := h2 ζ hζ
      rw [hac]
      exact ((((continuous_re.tendsto _).comp a1).mul_const _).add
        (((continuous_im.tendsto _).comp a1).mul_const _)).congr fun n => (hac _ ζ).symm
  have h4 (n : ℕ) (hn : 0 < δ n) : ∫ ζ : ℂ, a (zeroMoment (w n) (A n) ζ) ζ =
      δ n * ∫ ζ in ball (0 : ℂ) 1, a ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) ζ := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1)]
    · refine integral_congr_ae (.of_forall fun ζ => ?_)
      beta_reduce
      rw [hac, hac (_ • _), smul_re, smul_im, smul_eq_mul, smul_eq_mul]
      field_simp
    · intro ζ hζ
      have a1 : ((ζ, 0) : ℂ × ℂ) ∉ tsupport θ := fun a1 => hζ (by simpa [Prod.norm_def] using hs a1)
      have a2 : fderiv ℝ θ (ζ, 0) = 0 :=
        image_eq_zero_of_notMem_tsupport fun a2 => a1 (tsupport_fderiv_subset ℝ a2)
      change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ (fderiv ℝ θ (ζ, 0)) _ = 0
      rw [a2, map_zero]
      rfl
  have h5 : Tendsto (fun n => (δ n)⁻¹ * ((∫ p, formProduct (fun x y => θ p ![x, y])
      fun x y => windingForm (w n) (A n) p ![x, y]) - ∫ ζ : ℂ, θ (ζ, 0) ![(1, 0), (I, 0)]) -
        ∫ ζ in ball (0 : ℂ) 1, a ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) ζ) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨C', hC', h5⟩ := exists_abs_integral_formProduct_sub_le K hθ hc hs (half_pos hε)
    have h6 : Tendsto (fun n => C' * δ n) atTop (𝓝 0) := by simpa using hδ0.const_mul C'
    filter_upwards [hδ1, hr.eventually_ge_atTop C', h6.eventually_le_const one_pos]
      with n (a1 : 0 < δ n) a2 a3
    have a4 := h5 J _ _ _ _ a2 a3 (hδr n) hJ (h n)
    change |_ - ∫ ζ : ℂ, a (zeroMoment (w n) (A n) ζ) ζ| ≤ _ at a4
    have a5 (x y : ℝ) : x - δ n * y = δ n * ((δ n)⁻¹ * x - y) := by
      rw [mul_sub, mul_inv_cancel_left₀ a1.ne']
    rw [h4 n a1, a5, abs_mul, abs_of_pos a1, mul_comm] at a4
    rw [dist_zero_right]
    exact (le_of_mul_le_mul_right a4 a1).trans_lt (half_lt_self hε)
  have h6 := h5.add h3
  rw [zero_add] at h6
  exact h6.congr fun n => sub_add_cancel _ _

end SeibergWitten.VortexPosition
