/-
The inequality of Sobolev near one sheet of a curve near an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LineDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SobolevScales

/-!
# The inequality of Sobolev near one sheet

Near a sheet `z = a b`, a function on an end of `ℂ × ℂ` is a function of `b` and `z - a b`. So its
norm with exponent four is bounded by the product of the norms in mean square of the derivatives
along the sheet and of those along the fibres.

## Main definition

* `SeibergWitten.VortexEnd.acrossDensity`: squares of derivatives along the fibres.

## Main result

* `SeibergWitten.VortexEnd.exists_integral_piece_le`: the inequality.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {f s : ℂ × ℂ → ℂ}

/-- The integral over a period, by the planes. -/
theorem HasEndSupport.setIntegral_planes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ × ℂ → V} (h : HasEndSupport S f) (hf : Continuous f) :
    IntegrableOn (fun b => ∫ z, f (b, z)) {b | b.im ∈ Ioc 0 τ} ∧
      ∫ p in period τ, f p = ∫ b in {b : ℂ | b.im ∈ Ioc 0 τ}, ∫ z, f (b, z) := by
  have h1 := h.integrableOn (τ := τ) hf
  rw [period, Measure.volume_eq_prod] at h1 ⊢
  refine ⟨?_, (setIntegral_prod _ h1).trans (by simp only [setIntegral_univ])⟩
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  exact h1.integral_prod_left

variable {a : ℂ → ℂ} {l : ℂ × ℂ → ℝ} {K ρ : ℝ} {D : ℂ × ℂ → ℝ}

/-- A part of a function near a sheet. -/
theorem HasEndSupport.shear {M : ℝ} (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f)
    (ha : DifferentiableOn ℂ a {b | S < b.re}) (hM : ∀ b : ℂ, S < b.re → ‖a b‖ ≤ M) :
    HasEndSupport S (fun p : ℂ × ℂ => f (p.1, a p.1 + p.2)) ∧
      ContDiff ℝ ∞ fun p : ℂ × ℂ => f (p.1, a p.1 + p.2) := by
  have h1 : HasEndSupport S (fun p : ℂ × ℂ => f (p.1, a p.1 + p.2)) := by
    obtain ⟨S', R, hS, h0⟩ := h
    refine ⟨S', max R (R + M), hS, fun p hp => h0 _ ?_⟩
    obtain hp | hp | hp := hp
    · exact .inl hp
    · exact .inr (.inl ((le_max_left _ _).trans hp))
    · by_cases h1 : S < p.1.re
      · refine .inr (.inr ?_)
        have h2 := norm_le_norm_add_norm_sub' p.2 (a p.1 + p.2)
        rw [sub_add_cancel_right, norm_neg] at h2
        change R ≤ ‖a p.1 + p.2‖
        linarith [hM _ h1, (le_max_right R (R + M)).trans hp]
      · exact .inl ((not_lt.1 h1).trans hS.le)
  have h2 : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  exact ⟨h1, h1.contDiff (hf.comp_contDiffOn (contDiffOn_fst.prodMk (ContDiffOn.add
    (((ha.contDiffOn h2).restrict_scalars ℝ).comp contDiffOn_fst fun p hp => hp) contDiffOn_snd)))⟩

/-- The integrand that bounds derivatives across the sheets. -/
def acrossDensity (ρ : ℝ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ := ‖fibreDeriv f p‖ ^ 2 + (ρ * ‖f p‖) ^ 2

/-- The density across the sheets of a function with support in the end. -/
theorem HasEndSupport.acrossDensity (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f) (ρ : ℝ) :
    HasEndSupport S (acrossDensity ρ f) ∧ Continuous (VortexEnd.acrossDensity ρ f) :=
  ⟨h.of_eventuallyEq fun p hp => by
    simp [VortexEnd.acrossDensity, fibreDeriv_eq_zero hp, hp.self_of_nhds],
    ((continuous_fibreDeriv hf).norm.pow 2).add
      ((continuous_const.mul hf.continuous.norm).pow 2)⟩

/-- Integrals of functions near a sheet. -/
theorem integral_le_of_le_shear {S c : ℝ} {a : ℂ → ℂ} {F : ℂ → ℂ → ℝ} {G : ℂ × ℂ → ℝ}
    (hG : HasEndSupport S G) (hG' : Continuous G) (hF : ∀ b z, 0 ≤ F b z)
    (h : ∀ b z, b.im ∈ Ioc 0 τ → F b z ≤ c * G (b, a b + z))
    (h0 : ∀ b z, b.im ∉ Ioc 0 τ → F b z = 0) : ∫ b, ∫ z, F b z ≤ c * ∫ p in period τ, G p := by
  obtain ⟨h1, h2⟩ := hG.setIntegral_planes (τ := τ) hG'
  have h3 : MeasurableSet {b : ℂ | b.im ∈ Ioc 0 τ} := measurableSet_Ioc.preimage measurable_im
  have h4 (b : ℂ) : ∫ z, F b z ≤
      {b : ℂ | b.im ∈ Ioc 0 τ}.indicator (fun b => c * ∫ z, G (b, z)) b := by
    by_cases hb : b.im ∈ Ioc 0 τ
    · rw [indicator_of_mem (by exact hb), ← integral_const_mul,
        ← integral_add_left_eq_self (fun z => c * G (b, z)) (a b)]
      exact integral_mono_of_nonneg (ae_of_all _ (hF b))
        (((hG.integrable hG' b).const_mul c).comp_add_left (a b)) (ae_of_all _ fun z => h b z hb)
    · rw [indicator_of_notMem (by exact hb)]
      simp [h0 b _ hb]
  refine (integral_mono_of_nonneg (ae_of_all _ fun b => integral_nonneg (hF b))
    ((integrable_indicator_iff h3).2 (Integrable.const_mul h1 c)) (ae_of_all _ h4)).trans_eq ?_
  rw [integral_indicator h3, integral_const_mul, h2]

/-- The derivative along a sheet, in terms of the derivatives along the complex lines. -/
private theorem norm_mul_fderiv_le {p : ℂ × ℂ} {r d : ℝ} {a' v : ℂ} (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1)
    (h : |r| * ‖a' - s p‖ ≤ K * d) : ‖(r : ℂ) * fderiv ℝ f p (v, v * a')‖ ≤
      ‖alongDeriv s f 1 p‖ + ‖alongDeriv s f I p‖ + K * (d * ‖fibreDeriv f p‖) := by
  have h1 : fderiv ℝ f p (v, v * a') = v.re • alongDeriv s f 1 p + v.im • alongDeriv s f I p +
      fderiv ℝ f p (0, v * (a' - s p)) := by
    simp only [alongDeriv, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext (by simp) ?_
    simp
    linear_combination -(s p) * re_add_im v
  have h2 : ‖fderiv ℝ f p (0, v * (a' - s p))‖ ≤ ‖a' - s p‖ * ‖fibreDeriv f p‖ := by
    refine ((fibreDeriv f p).le_opNorm (v * (a' - s p))).trans ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hv) (norm_nonneg _)
  have h3 (x : ℂ) {t : ℝ} (ht : |t| ≤ ‖v‖) : |r| * ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg x) (mul_le_one₀ hr (abs_nonneg t) (ht.trans hv))
  have h4 := mul_le_mul_of_nonneg_right h (norm_nonneg (fibreDeriv f p))
  rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le ..) (abs_nonneg r)).trans ?_
  rw [mul_add, mul_add]
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
  linarith [h3 (alongDeriv s f 1 p) (abs_re_le_norm v), h3 (alongDeriv s f I p) (abs_im_le_norm v)]

/-- **The inequality of Sobolev near one sheet.** -/
theorem exists_integral_piece_le (hτ : 0 < τ) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S M ρ : ℝ} {s f : ℂ × ℂ → ℂ} {D l : ℂ × ℂ → ℝ} {a : ℂ → ℂ}, HasEndSupport S f →
      ContDiff ℝ ∞ f → ContDiffOn ℝ ∞ s {p | S < p.1.re} → ContinuousOn D {p | S < p.1.re} →
      ContDiffOn ℝ ∞ l {p | S < p.1.re} → DifferentiableOn ℂ a {b | S < b.re} →
      (∀ b : ℂ, S < b.re → ‖a b‖ ≤ M) →
      (∀ p : ℂ × ℂ, S < p.1.re → |l p| ≤ 1 ∧ |l p| * ‖deriv a p.1 - s p‖ ≤ K * D p ∧
        ∀ v : ℂ, ‖v‖ ≤ 1 → |fderiv ℝ l p (v, v * deriv a p.1)| ≤ K ∧
          |fderiv ℝ l p (0, v)| ≤ K * ρ) →
      ∫ b in {b : ℂ | b.im ∈ Ioc τ (2 * τ)}, ∫ z, (|l (b, z)| * ‖f (b, z)‖) ^ 4 ≤
        C * (∫ p in period (3 * τ), alongDensity s D f p) *
          ∫ p in period (3 * τ), acrossDensity ρ f p := by
  obtain ⟨C, hC⟩ := VortexSurface.exists_integral_pow_four_le ℂ
  set ψ : ContDiffBump (3 * τ / 2) := ⟨τ / 2, 3 * τ / 2, by positivity, by linarith⟩ with hψ
  obtain ⟨L, hL⟩ := ((ψ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support ψ.hasCompactSupport.deriv
  have hψ0 {t : ℝ} (ht : t ∉ Ioc 0 (3 * τ)) : ψ t = 0 := ψ.zero_of_le_dist (by
    rw [Real.dist_eq]
    by_contra h8
    obtain ⟨h9, h10⟩ := abs_lt.1 (not_le.1 h8)
    exact ht ⟨by simp only [hψ] at h9; linarith, by simp only [hψ] at h10; linarith⟩)
  have hψ1 {t : ℝ} (ht : t ∈ Ioc τ (2 * τ)) : ψ t = 1 := ψ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    simp only [hψ]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hψ' {t : ℝ} (ht : t ∉ Ioc 0 (3 * τ)) : deriv ψ t = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => (hψ0 ht).trans_le ψ.nonneg)
  refine ⟨|C| * (4 * (1 + (L + K) ^ 2 + K ^ 2)) * (2 * (1 + K ^ 2)), by positivity,
    fun {S M ρ s f D l a} h hf hs hD hl ha hM hb => ?_⟩
  have g1 : HasEndSupport S fun p => (l p : ℂ) * f p :=
    h.of_eventuallyEq fun p hp => by simp [hp.self_of_nhds]
  have g2 := g1.contDiff ((ofRealCLM.contDiff.comp_contDiffOn hl).mul hf.contDiffOn)
  obtain ⟨H1, H2⟩ := g1.shear g2 ha hM
  set H : ℂ × ℂ → ℂ := fun p => (l (p.1, a p.1 + p.2) : ℂ) * f (p.1, a p.1 + p.2) with hH
  set u : ℂ → ℂ → ℂ := fun b z => (ψ b.im : ℂ) * H (b, z) with hu
  have u1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => u p.1 p.2 :=
    (ofRealCLM.contDiff.comp (ψ.contDiff.comp (imCLM.contDiff.comp contDiff_fst))).mul H2
  have u2 : HasCompactSupport fun p : ℂ × ℂ => u p.1 p.2 := by
    obtain ⟨S', R, -, h0⟩ := H1
    refine .intro ((isCompact_Icc.reProdIm isCompact_Icc).prod
      (isCompact_closedBall (0 : ℂ) R)) (K := (Icc S' R ×ℂ Icc 0 (3 * τ)) ×ˢ
        Metric.closedBall (0 : ℂ) R) fun p hp => ?_
    by_cases h1 : p.1.im ∈ Ioc 0 (3 * τ)
    · have h2 : H p = 0 := h0 p (by
        by_contra! h2
        exact hp ⟨⟨⟨h2.1.le, h2.2.1.le⟩, Ioc_subset_Icc_self h1⟩,
          mem_closedBall_zero_iff.2 h2.2.2.le⟩)
      simp [hu, h2]
    · simp [hu, hψ0 h1]
  obtain ⟨A1, A2⟩ := (h.density hf hs hD).1
  obtain ⟨B1, B2⟩ := h.acrossDensity hf ρ
  -- the derivatives of the part of the function
  have hd {b : ℂ} (hb' : S < b.re) (z v w : ℂ) : fderiv ℝ H (b, z) (v, w) =
      fderiv ℝ l (b, a b + z) (v, v * deriv a b + w) * f (b, a b + z) +
        l (b, a b + z) * fderiv ℝ f (b, a b + z) (v, v * deriv a b + w) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => (l p : ℂ)) (ofRealCLM ∘L fderiv ℝ l (b, a b + z))
        (b, a b + z) := ofRealCLM.hasFDerivAt.comp _ ((hl.contDiffAt
      ((isOpen_end S).mem_nhds hb')).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.fun_mul (hf.differentiable (by simp) (b, a b + z)).hasFDerivAt
    have h3 : HasFDerivAt a _ b := ((ha.differentiableAt ((isOpen_lt continuous_const
      continuous_re).mem_nhds hb')).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have h4 : HasFDerivAt (fun p : ℂ × ℂ => (p.1, a p.1 + p.2)) _ (b, z) :=
      hasFDerivAt_fst.prodMk ((h3.comp (b, z) hasFDerivAt_fst).fun_add hasFDerivAt_snd)
    have h5 := h2.comp (b, z) h4
    refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (v, w)) h5.fderiv).trans ?_
    simp
    ring
  have hu1 (b z v : ℂ) : fderiv ℝ (fun c => u c z) b v =
      ψ b.im * fderiv ℝ H (b, z) (v, 0) + deriv ψ b.im * v.im * H (b, z) := by
    have h1 : HasFDerivAt (fun c : ℂ => (ψ c.im : ℂ)) _ b := ofRealCLM.hasFDerivAt.comp b
      ((((ψ.contDiff (n := 1)).differentiable (by simp) b.im).hasDerivAt).comp_hasFDerivAt b
        imCLM.hasFDerivAt)
    have h2 := (H2.differentiable (by simp) (b, z)).hasFDerivAt.comp b (f := fun c => (c, z))
      ((hasFDerivAt_id b).prodMk (hasFDerivAt_const z b))
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.fun_mul h2).fderiv).trans ?_
    simp
    ring
  have hu2 (b z v : ℂ) : fderiv ℝ (u b) z v = ψ b.im * fderiv ℝ H (b, z) (0, v) := by
    have h2 := (H2.differentiable (by simp) (b, z)).hasFDerivAt.comp z (f := fun z => (b, z))
      ((hasFDerivAt_const b z).prodMk (hasFDerivAt_id z))
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2.const_mul (ψ b.im : ℂ)).fderiv).trans ?_
    simp
  have X : ∫ b, ∫ z, ‖fderiv ℝ (fun c => u c z) b‖ ^ 2 ≤
      4 * (1 + (L + K) ^ 2 + K ^ 2) * ∫ p in period (3 * τ), alongDensity s D f p := by
    refine integral_le_of_le_shear (a := a) (F := fun b z => ‖fderiv ℝ (fun c => u c z) b‖ ^ 2)
      A1 A2 (fun b z => sq_nonneg _) (fun b z hb' => ?_) fun b z hb' => ?_
    · by_cases hS : S < b.re
      · obtain ⟨l1, l2, l3⟩ := hb (b, a b + z) hS
        have hK : 0 ≤ K := (abs_nonneg _).trans (l3 0 (by simp)).1
        have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
        have hD0 : 0 ≤ K * (D (b, a b + z) * ‖fibreDeriv f (b, a b + z)‖) := by
          rw [← mul_assoc]
          exact mul_nonneg ((by positivity : (0 : ℝ) ≤ _).trans l2) (norm_nonneg _)
        set p : ℂ × ℂ := (b, a b + z) with hp
        have h2 : ‖fderiv ℝ (fun c => u c z) b‖ ≤ (L + K) * ‖f p‖ +
            (‖alongDeriv s f 1 p‖ + ‖alongDeriv s f I p‖) + K * (D p * ‖fibreDeriv f p‖) := by
          refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
          have h5 : |v.im| ≤ 1 := (abs_im_le_norm v).trans hv.le
          have h6 : |ψ b.im| ≤ 1 := abs_le.2 ⟨by linarith [ψ.nonneg (x := b.im)], ψ.le_one⟩
          have h7 := norm_mul_fderiv_le (f := f) hv.le l1 l2
          have h8 := (l3 v hv.le).1
          have h9 : H (b, z) = l p * f p := rfl
          have h10 : ‖(ψ b.im : ℂ) * (fderiv ℝ l p (v, v * deriv a b) * f p +
              l p * fderiv ℝ f p (v, v * deriv a b))‖ ≤ K * ‖f p‖ +
                (‖alongDeriv s f 1 p‖ + ‖alongDeriv s f I p‖ + K * (D p * ‖fibreDeriv f p‖)) := by
            rw [norm_mul, norm_real]
            refine (mul_le_of_le_one_left (norm_nonneg _) h6).trans
              ((norm_add_le _ _).trans (add_le_add ?_ h7))
            rw [norm_mul, norm_real]
            exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
          have h11 : ‖(deriv ψ b.im * v.im * (l p * f p) : ℂ)‖ ≤ L * ‖f p‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_real]
            exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) h5).trans (hL _))
              (mul_le_of_le_one_left (norm_nonneg _) l1) (by positivity) hL0
          rw [hu1, hd hS, add_zero, h9]
          linarith [norm_add_le ((ψ b.im : ℂ) * (fderiv ℝ l p (v, v * deriv a b) * f p +
              l p * fderiv ℝ f p (v, v * deriv a b))) (deriv ψ b.im * v.im * (l p * f p) : ℂ)]
        have h3 (x y z w : ℝ) : (x + (y + z) + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
          nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w), sq_nonneg (y - z),
            sq_nonneg (y - w), sq_nonneg (z - w)]
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ((h3 _ _ _ _).trans ?_)
        rw [alongDensity, mul_assoc]
        have h4 := sq_nonneg ‖f p‖
        have h5 := sq_nonneg (D p * ‖fibreDeriv f p‖)
        have h6 : 0 ≤ ‖alongDeriv s f 1 p‖ ^ 2 + ‖alongDeriv s f I p‖ ^ 2 := by positivity
        nlinarith [mul_nonneg (sq_nonneg (L + K)) h5, mul_nonneg (sq_nonneg (L + K)) h6,
          mul_nonneg (sq_nonneg K) h4, mul_nonneg (sq_nonneg K) h6]
      · have h2 := H1.eventuallyEq (p := (b, z)) hS
        have h3 : fderiv ℝ (fun c => u c z) b = 0 := by
          ext; simp [hu1, h2.fderiv_eq, h2.self_of_nhds]
        rw [h3, norm_zero, zero_pow two_ne_zero, alongDensity]
        positivity
    · have h3 : fderiv ℝ (fun c => u c z) b = 0 := by
        ext; simp [hu1, hψ0 hb', hψ' hb']
      rw [h3, norm_zero, zero_pow two_ne_zero]
  have Y : ∫ b, ∫ z, ‖fderiv ℝ (u b) z‖ ^ 2 ≤
      2 * (1 + K ^ 2) * ∫ p in period (3 * τ), acrossDensity ρ f p := by
    refine integral_le_of_le_shear (a := a) (F := fun b z => ‖fderiv ℝ (u b) z‖ ^ 2) B1 B2
      (fun b z => sq_nonneg _) (fun b z hb' => ?_) fun b z hb' => ?_
    · by_cases hS : S < b.re
      · obtain ⟨l1, l2, l3⟩ := hb (b, a b + z) hS
        have hK : 0 ≤ K * ρ := (abs_nonneg _).trans (l3 0 (by simp)).2
        set p : ℂ × ℂ := (b, a b + z) with hp
        have h2 : ‖fderiv ℝ (u b) z‖ ≤ K * ρ * ‖f p‖ + ‖fibreDeriv f p‖ := by
          refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
          have h6 : |ψ b.im| ≤ 1 := abs_le.2 ⟨by linarith [ψ.nonneg (x := b.im)], ψ.le_one⟩
          have h8 := (l3 v hv.le).2
          have h7 : ‖fderiv ℝ f p (0, v)‖ ≤ ‖fibreDeriv f p‖ :=
            (fibreDeriv f p).unit_le_opNorm v hv.le
          rw [hu2, hd hS, zero_mul, zero_add, norm_mul, norm_real]
          refine (mul_le_of_le_one_left (norm_nonneg _) h6).trans
            ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          · rw [norm_mul, norm_real]
            exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
          · rw [norm_mul, norm_real]
            exact (mul_le_of_le_one_left (norm_nonneg _) l1).trans h7
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        rw [acrossDensity]
        nlinarith [sq_nonneg (K * ρ * ‖f p‖ - ‖fibreDeriv f p‖), sq_nonneg (ρ * ‖f p‖),
          mul_nonneg (sq_nonneg K) (sq_nonneg ‖fibreDeriv f p‖)]
      · have h2 := H1.eventuallyEq (p := (b, z)) hS
        have h3 : fderiv ℝ (u b) z = 0 := by
          ext; simp [hu2, h2.fderiv_eq]
        rw [h3, norm_zero, zero_pow two_ne_zero, acrossDensity]
        positivity
    · have h3 : fderiv ℝ (u b) z = 0 := by
        ext; simp [hu2, hψ0 hb']
      rw [h3, norm_zero, zero_pow two_ne_zero]
  have Z : ∫ b in {b : ℂ | b.im ∈ Ioc τ (2 * τ)}, ∫ z, (|l (b, z)| * ‖f (b, z)‖) ^ 4 ≤
      ∫ b, ∫ z, ‖u b z‖ ^ 4 := by
    have h1 : Integrable (fun p : ℂ × ℂ => ‖u p.1 p.2‖ ^ 4) (volume.prod volume) :=
      (u1.continuous.norm.pow 4).integrable_of_hasCompactSupport
        (u2.mono fun p hp h0 => hp (by simp [h0]))
    have h2 : MeasurableSet {b : ℂ | b.im ∈ Ioc τ (2 * τ)} :=
      measurableSet_Ioc.preimage measurable_im
    refine (setIntegral_congr_fun h2 fun b hb' => ?_).trans_le
      (setIntegral_le_integral h1.integral_prod_left
        (ae_of_all _ fun b => integral_nonneg fun z => by positivity))
    refine (integral_add_left_eq_self (fun z => (|l (b, z)| * ‖f (b, z)‖) ^ 4) (a b)).symm.trans
      (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp [hu, hH, hψ1 hb']
  have A3 : 0 ≤ ∫ p in period (3 * τ), alongDensity s D f p := integral_nonneg fun p => by
    simp only [alongDensity]
    positivity
  calc _ ≤ _ := Z.trans (hC u u1 u2)
    _ ≤ |C| * (∫ b, ∫ z, ‖fderiv ℝ (fun c => u c z) b‖ ^ 2) * ∫ b, ∫ z, ‖fderiv ℝ (u b) z‖ ^ 2 := by
      gcongr
      exact le_abs_self C
    _ ≤ |C| * (4 * (1 + (L + K) ^ 2 + K ^ 2) * ∫ p in period (3 * τ), alongDensity s D f p) *
        (2 * (1 + K ^ 2) * ∫ p in period (3 * τ), acrossDensity ρ f p) := by
      gcongr
    _ = _ := by ring

end SeibergWitten.VortexEnd
