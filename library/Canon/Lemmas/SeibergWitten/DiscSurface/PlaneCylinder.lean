/-
The adjoint of a Cauchy-Riemann equation on a cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CutSolution
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneDuality
import Canon.Lemmas.SeibergWitten.DiscSurface.SmallDiscs

/-!
# The adjoint equation on a cylinder

Functions on a cylinder are functions on the plane with a period `p * I`. We solve the adjoint of a
Cauchy-Riemann equation with a nondegenerate term of order zero on functions with compact support,
up to a small error. Parts of functions with a period are functions with support in a strip.

## Main results

* `SeibergWitten.DiscSurface.exists_cut_planeAdjoint`: **the adjoint equation on a cylinder**.
* `SeibergWitten.DiscSurface.exists_periodic_partition`, `exists_isPlaneTest_strip`: parts of
  functions with a period.
* `SeibergWitten.DiscSurface.IsPlaneTest.exists_periodic`: functions with a period from their parts.
* `SeibergWitten.DiscSurface.setIntegral_period_eq`: integrals over a period.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.DiscSurface

section Adjoint

variable {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- The adjoint of an operator with a period preserves functions with the same period. -/
theorem periodic_planeAdjoint {w : ℂ} (hA : Function.Periodic A w) (hA' : Function.Periodic A' w)
    (hC : Function.Periodic C w) {f : ℂ → ℂ} (hf : Function.Periodic f w) :
    Function.Periodic (planeAdjoint A A' C f) w := fun z => by
  have h {B : ℂ → ℂ →L[ℝ] ℂ} (hB : Function.Periodic B w) :
      fderiv ℝ (fun x => (B x).adjoint (f x)) (z + w) =
        fderiv ℝ (fun x => (B x).adjoint (f x)) z := by
    rw [← fderiv_comp_add_right]
    simp only [hB _, hf _]
  simp only [planeAdjoint, h hA, h hA', hC z, hf z]

variable (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hC : ContDiff ℝ ∞ C)
include hA hA'

/-- The adjoint of an operator is linear. -/
theorem planeAdjoint_sum {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (z : ℂ) : planeAdjoint A A' C (fun z => ∑ j, f j z) z = ∑ j, planeAdjoint A A' C (f j) z := by
  have h {B : ℂ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) :
      fderiv ℝ (fun x => ∑ j, (B x).adjoint (f j x)) z =
        ∑ j, fderiv ℝ (fun x => (B x).adjoint (f j x)) z :=
    fderiv_fun_sum fun j _ => ((contDiffOn_univ.1 (contDiffOn_adjoint
      hB.contDiffOn)).clm_apply (hf j)).differentiable (by simp) z
  simp only [planeAdjoint, map_sum, h hA, h hA', sum_apply, Finset.sum_sub_distrib]

include hC

/-- The adjoint of an operator takes smooth functions to continuous ones. -/
theorem continuous_planeAdjoint {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (planeAdjoint A A' C f) := by
  have h {B : ℂ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ fun x => (B x).adjoint (f x) :=
    (contDiffOn_univ.1 (contDiffOn_adjoint hB.contDiffOn)).clm_apply hf
  exact ((h hC).continuous.sub (((h hA).continuous_fderiv (by simp)).clm_apply
    continuous_const)).sub (((h hA').continuous_fderiv (by simp)).clm_apply continuous_const)

end Adjoint

/-- Two periodic functions with sum one, each of which vanishes near one point of the period. -/
theorem exists_periodic_partition {p : ℝ} (hp : 0 < p) : ∃ (c : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ),
    (∀ j, ContDiff ℝ ∞ (ψ j) ∧ ∀ t, ψ j (t + p) = ψ j t ∧ ψ j t ∈ Icc 0 1 ∧
      (|t - c j| ≤ p / 8 → ψ j t = 0)) ∧ ∀ t, ∑ j, ψ j t = 1 := by
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (1 / 2 - Real.cos (2 * Real.pi * (t / p))) with hφ
  have h1 : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.div_const p))))
  have h2 (t : ℝ) : φ (t + p) = φ t := by
    rw [hφ]
    simp only
    rw [add_div, div_self hp.ne', mul_add, mul_one, Real.cos_add_two_pi]
  have h3 (t : ℝ) : φ t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h4 (t : ℝ) (ht : |t| ≤ p / 8) : 1 / 2 ≤ Real.cos (2 * Real.pi * (t / p)) := by
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (t / p)))
    have h5 : |2 * Real.pi * (t / p)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos hp, abs_of_pos Real.two_pi_pos]
      have h6 : |t| / p ≤ 1 / 8 := by
        rw [div_le_iff₀ hp]
        linarith
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [(sq_le_one_iff_abs_le_one _).2 h5]
  refine ⟨![0, p / 2], ![φ, fun t => 1 - φ t], Fin.forall_fin_two.2
    ⟨⟨h1, fun t => ⟨h2 t, h3 t, fun ht => ?_⟩⟩, contDiff_const.sub h1,
      fun t => ⟨?_, ?_, fun ht => ?_⟩⟩, fun t => by simp⟩
  · exact Real.smoothTransition.zero_of_nonpos (by linarith [h4 t (by simpa using ht)])
  · simp [h2]
  · exact ⟨by simpa using (h3 t).2, by simpa using (h3 t).1⟩
  · have h5 := h4 (t - p / 2) (by simpa using ht)
    have h6 : 2 * Real.pi * ((t - p / 2) / p) = 2 * Real.pi * (t / p) - Real.pi := by
      field_simp
    rw [h6, Real.cos_sub_pi] at h5
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hφ, sub_eq_zero, eq_comm]
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The part of a function in a strip. -/
theorem exists_isPlaneTest_strip {a b c c' r : ℝ} (hr : 0 < r) {H : ℂ → ℂ} (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ z : ℂ, z.re ∉ Icc a b → H z = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ t, ψ t ∈ Icc 0 1) (hψ0 : ∀ t, |t - c| ≤ r ∨ |t - c'| ≤ r → ψ t = 0) :
    ∃ φ, IsPlaneTest (Icc a b ×ℂ Icc (c + r) (c' - r)) φ ∧
      (∀ z : ℂ, z.im ∈ Ioo (c - r) (c' + r) → φ z = ψ z.im • H z) ∧
      ∫ z, ‖φ z‖ ^ 2 ≤ ∫ z in Icc a b ×ℂ Icc c c', ‖H z‖ ^ 2 := by
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - c) / r) * Real.smoothTransition ((c' - t) / r) with hχ
  have h1 : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const r)).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const r))
  set φ : ℂ → ℂ := fun z => (χ z.im * ψ z.im) • H z with hφ
  have h2 : Function.support φ ⊆ Icc a b ×ℂ Icc (c + r) (c' - r) := fun z hz => by
    have h3 := left_ne_zero_of_mul (left_ne_zero_of_smul hz)
    have h4 := right_ne_zero_of_mul (left_ne_zero_of_smul hz)
    refine ⟨by_contra fun h => right_ne_zero_of_smul hz (hH0 z h), ?_, ?_⟩
    · by_contra! h
      have h5 : c < z.im := by
        by_contra! h5
        exact left_ne_zero_of_mul h3 (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h5) hr.le))
      exact h4 (hψ0 _ (.inl (abs_le.2 ⟨by linarith, by linarith⟩)))
    · by_contra! h
      have h5 : z.im < c' := by
        by_contra! h5
        exact right_ne_zero_of_mul h3 (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h5) hr.le))
      exact h4 (hψ0 _ (.inr (abs_le.2 ⟨by linarith, by linarith⟩)))
  have hφs : ContDiff ℝ ∞ φ := ((h1.mul hψ).comp imCLM.contDiff).smul hH
  refine ⟨φ, ⟨hφs, .of_support_subset_isCompact (isCompact_Icc.reProdIm isCompact_Icc) h2,
    closure_minimal h2 (isClosed_Icc.reProdIm isClosed_Icc)⟩, fun z hz => ?_, ?_⟩
  · rw [hφ]
    simp only
    by_cases h3 : |z.im - c| ≤ r ∨ |z.im - c'| ≤ r
    · rw [hψ0 _ h3, mul_zero]
    · have h4 : c + r < z.im ∧ z.im < c' - r := by
        simp only [abs_le, not_or, not_and, not_le] at h3
        exact ⟨by linarith [h3.1 (by linarith [hz.1])], by_contra fun h => by
          linarith [h3.2 (by linarith), hz.2]⟩
      rw [hχ]
      simp only
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)),
        Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)), one_mul, one_mul]
  · have h3 : IsCompact (Icc a b ×ℂ Icc c c') := isCompact_Icc.reProdIm isCompact_Icc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b ×ℂ Icc c c') fun z hz => ?_]
    · refine setIntegral_mono ((hφs.continuous.norm.pow 2).continuousOn.integrableOn_compact h3)
        ((hH.continuous.norm.pow 2).continuousOn.integrableOn_compact h3) fun z => ?_
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h4 : χ z.im * ψ z.im ∈ Icc 0 1 :=
        unitInterval.mul_mem (unitInterval.mul_mem ⟨Real.smoothTransition.nonneg _,
          Real.smoothTransition.le_one _⟩ ⟨Real.smoothTransition.nonneg _,
            Real.smoothTransition.le_one _⟩) (hψ1 _)
      rw [hφ, norm_smul, Real.norm_eq_abs, abs_of_nonneg h4.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h4.2
    · rw [Function.notMem_support.1 fun h => hz ⟨(h2 h).1, by linarith [(h2 h).2.1],
        by linarith [(h2 h).2.2]⟩]
      simp

/-- A function with support in a strip is equal there to a function with a period. -/
theorem IsPlaneTest.exists_periodic {c p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : IsPlaneTest {z | z.im ∈ Ioo c (c + p)} g) : ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧
      (∀ z, G (z + p * I) = G z) ∧ (∀ z : ℂ, z.im ∈ Icc c (c + p) → G z = g z) ∧
      ∀ x, (∀ y, g ⟨x, y⟩ = 0) → ∀ y, G ⟨x, y⟩ = 0 := by
  set G : ℂ → ℂ := fun z => g (z - (⌊(z.im - c) / p⌋ * p : ℝ) * I) with hG
  have h0 (z : ℂ) (hz : z.im ∉ Ioo c (c + p)) : z ∉ tsupport g := fun h =>
    hz (hg.tsupport_subset h)
  have him (z : ℂ) (m : ℤ) : (z - (m * p : ℝ) * I).im = z.im - m * p := by simp
  have hm (z : ℂ) (m : ℤ) (h : z.im ∈ Ico (c + m * p) (c + m * p + p)) :
      G z = g (z - (m * p : ℝ) * I) := by
    have h1 : ⌊(z.im - c) / p⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp, add_one_mul]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hG]
    simp only [h1]
  have hex (z : ℂ) : ∃ m : ℤ, z.im ∈ Ico (c + m * p) (c + m * p + p) := by
    refine ⟨⌊(z.im - c) / p⌋, ?_, ?_⟩
    · linarith [(le_div_iff₀ hp).1 (Int.floor_le ((z.im - c) / p))]
    · linarith [(div_lt_iff₀ hp).1 (Int.lt_floor_add_one ((z.im - c) / p))]
  refine ⟨G, contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_, fun z hz => ?_, fun x hx y => ?_⟩
  · obtain ⟨m, h1⟩ := hex z
    have hs (m : ℤ) : ContDiff ℝ ∞ fun z : ℂ => g (z - (m * p : ℝ) * I) :=
      hg.contDiff.comp (contDiff_id.sub contDiff_const)
    rcases h1.1.eq_or_lt with h2 | h2
    · -- near the end of a strip the function vanishes
      have h3 (k : ℤ) (hk : z.im - k * p ∉ Ioo c (c + p)) :
          ∀ᶠ x in 𝓝 z, g (x - (k * p : ℝ) * I) = 0 := by
        have h4 : Filter.Tendsto (fun x : ℂ => x - (k * p : ℝ) * I) (𝓝 z)
          (𝓝 (z - (k * p : ℝ) * I)) := (continuous_id.sub continuous_const).continuousAt
        exact h4.eventually (notMem_tsupport_iff_eventuallyEq.1 (h0 _ (by rwa [him])))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h4 : ∀ᶠ x : ℂ in 𝓝 z, x.im ∈ Ioo (c + m * p - p) (c + m * p + p) :=
        continuous_im.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith) h1.2)
      filter_upwards [h3 m fun h => by linarith [h.1], h3 (m - 1) fun h => by
        push_cast at h
        linarith [h.2], h4] with x h5 h6 h7
      rcases lt_or_ge x.im (c + m * p) with h8 | h8
      · rw [hm x (m - 1) ⟨by push_cast; linarith [h7.1], by push_cast; linarith⟩, h6]
      · rw [hm x m ⟨h8, h7.2⟩, h5]
    · refine (hs m).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually_mem (Ioo_mem_nhds h2 h1.2)] with x hx
        using hm x m ⟨hx.1.le, hx.2⟩
  · obtain ⟨m, h1⟩ := hex z
    rw [hm z m h1, hm (z + p * I) (m + 1) (by
      push_cast
      simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
    congr 1
    push_cast
    ring
  · rcases hz.2.eq_or_lt with h1 | h1
    · rw [hm z 1 (by simp [h1, hp]), image_eq_zero_of_notMem_tsupport (h0 z fun h => h.2.ne h1),
        image_eq_zero_of_notMem_tsupport (h0 _ fun h => ?_)]
      rw [him, h1] at h
      push_cast at h
      linarith [h.1]
    · rw [hm z 0 (by simpa using ⟨hz.1, h1⟩)]
      simp
  · obtain ⟨m, h1⟩ := hex ⟨x, y⟩
    rw [hm _ m h1]
    convert hx (y - m * p) using 2
    apply Complex.ext <;> simp

/-- Integrals over rectangles. -/
private theorem setIntegral_reProdIm {φ : ℂ → ℝ} {s t : Set ℝ} (hφ : IntegrableOn φ (s ×ℂ t)) :
    ∫ z in s ×ℂ t, φ z = ∫ x in s, ∫ y in t, φ ⟨x, y⟩ := by
  have h1 := (volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding φ (s ×ℂ t)
  have h2 : measurableEquivRealProd.symm ⁻¹' (s ×ℂ t) = s ×ˢ t := by
    ext z
    rfl
  rw [← h1, h2]
  refine setIntegral_prod (fun z : ℝ × ℝ => φ ⟨z.1, z.2⟩) ?_
  have h3 := ((volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
    measurableEquivRealProd.symm.measurableEmbedding (s := s ×ℂ t) (f := φ)).2 hφ
  rw [h2] at h3
  exact h3

/-- Integrals over a period do not depend on its beginning. -/
theorem setIntegral_period_eq {φ : ℂ → ℝ} {p a b : ℝ} (hp : 0 ≤ p)
    (hφ : ContinuousOn φ (re ⁻¹' Icc a b)) (hφp : ∀ z : ℂ, z.re ∈ Icc a b → φ (z + p * I) = φ z)
    (c c' : ℝ) : ∫ z in Icc a b ×ℂ Icc c (c + p), φ z = ∫ z in Icc a b ×ℂ Icc c' (c' + p), φ z := by
  have h1 (c : ℝ) : ∫ z in Icc a b ×ℂ Icc c (c + p), φ z =
      ∫ x in Icc a b, ∫ y in c..c + p, φ ⟨x, y⟩ := by
    rw [setIntegral_reProdIm]
    · refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    · exact (hφ.mono fun z hz => hz.1).integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
  rw [h1, h1]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  refine Function.Periodic.intervalIntegral_add_eq (fun y => ?_) c c'
  rw [← hφp ⟨x, y⟩ hx]
  congr 1
  apply Complex.ext <;> simp


/-- Square means over a period after scaling. -/
private theorem setIntegral_period_eq_mul {f : ℂ → ℂ} {p a b : ℝ} (hp : 0 < p) (hf : Continuous f)
    (hfp : ∀ z : ℂ, f (z + p * I) = f z) (h0 : ∀ z : ℂ, z.re ∉ Icc a b → f z = 0) (c : ℝ) :
    ∫ z in Icc a b ×ℂ Icc c (c + p), ‖f z‖ ^ 2 =
      p ^ 2 * ∫ s : ℝ, ∫ t in (0 : ℝ)..1, ‖f ⟨-p * s, p * t⟩‖ ^ 2 := by
  have hf2 : Continuous fun z => ‖f z‖ ^ 2 := hf.norm.pow 2
  rw [setIntegral_period_eq hp.le hf2.continuousOn (fun z _ => by rw [hfp]) c 0,
    setIntegral_reProdIm
      (hf2.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [h0 ⟨x, _⟩ hx]]
  have h1 (x : ℝ) : ∫ y in Icc 0 (0 + p), ‖f ⟨x, y⟩‖ ^ 2 =
      p * ∫ t in (0 : ℝ)..1, ‖f ⟨x, p * t⟩‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => ‖f ⟨x, y⟩‖ ^ 2) hp.ne', smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne', mul_zero, mul_one, zero_add,
      intervalIntegral.integral_of_le hp.le, integral_Icc_eq_integral_Ioc]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x => ∫ t in (0 : ℝ)..1, ‖f ⟨x, p * t⟩‖ ^ 2) (-p), smul_eq_mul, inv_neg, abs_neg,
    abs_of_pos (inv_pos.2 hp)]
  field_simp

/-- **The adjoint equation on a cylinder** with a nondegenerate flow can be solved with supports
that are longer by a fixed length, up to a small error. -/
theorem exists_cut_planeAdjoint {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)
    (hn : IsNondegeneratePotential S) {p : ℝ} (hp : 0 < p) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ δ > 0, ∃ L > 0,
      ∀ {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {G : ℂ → ℂ} {a b : ℝ},
        (∀ z x, A z x = I * x ∧ A' z x = -x ∧ p * Q z x = I * S (z.im / p) x) → ContDiff ℝ ∞ G →
        (∀ z, G (z + p * I) = G z) → (∀ z : ℂ, z.re ∉ Icc a b → G z = 0) → ∃ f : ℂ → ℂ,
          ContDiff ℝ ∞ f ∧ (∀ z, f (z + p * I) = f z) ∧
          (∀ z : ℂ, z.re ∉ Icc (a - L) (b + L) → f z = 0) ∧ ∀ c,
            ∫ z in Icc (a - L) (b + L) ×ℂ Icc c (c + p), ‖f z‖ ^ 2 ≤
              κ ^ 2 * ∫ z in Icc (a - L) (b + L) ×ℂ Icc c (c + p), ‖G z‖ ^ 2 ∧
            ∫ z in Icc (a - L) (b + L) ×ℂ Icc c (c + p), ‖planeAdjoint A A' Q f z - G z‖ ^ 2 ≤
              δ ^ 2 * ∫ z in Icc (a - L) (b + L) ×ℂ Icc c (c + p), ‖G z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_cut_solution hS hn
  refine ⟨p * √(max K 0), by positivity, fun δ hδ => ?_⟩
  obtain ⟨L, hL, hcut⟩ := hK (δ ^ 2) (by positivity)
  refine ⟨p * L, by positivity, fun {A A' Q G a b} hA hG hGp hG0 => ?_⟩
  set g : ℝ → ℝ → ℂ := fun s t => p * G ⟨-p * s, p * t⟩ with hg
  have hmap : ContDiff ℝ ∞ fun x : ℝ × ℝ => (⟨-p * x.1, p * x.2⟩ : ℂ) :=
    equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  have hgp : IsPeriodicField g := by
    refine ⟨contDiff_const.mul (hG.comp hmap), fun s t => ?_⟩
    rw [hg]
    simp only
    rw [← hGp ⟨-p * s, p * t⟩]
    congr 2
    apply Complex.ext <;> simp [mul_add]
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  obtain ⟨h, hh, hh0, hhg, hDh⟩ := hcut hgp (a := -b / p) (b := -a / p) fun s t hs => by
    rw [hg]
    simp only
    rw [hG0 ⟨-p * s, p * t⟩ fun h => ?_, mul_zero]
    have h1 : a ≤ -p * s ∧ -p * s ≤ b := h
    rcases hs with hs | hs
    · rw [lt_div_iff₀ hp] at hs
      linarith
    · rw [div_lt_iff₀ hp] at hs
      linarith
  -- the solution runs backwards
  set h' : ℂ → ℂ := fun z => h (-z.re / p) (z.im / p) with hh'
  have hmap' : ContDiff ℝ ∞ fun z : ℂ => (-z.re / p, z.im / p) :=
    ((reCLM.contDiff.neg).div_const p).prodMk (imCLM.contDiff.div_const p)
  have hd (z : ℂ) : fderiv ℝ h' z 1 = -(p⁻¹ * deriv (fun s => h s (z.im / p)) (-z.re / p)) ∧
      fderiv ℝ h' z I = p⁻¹ * deriv (h (-z.re / p)) (z.im / p) := by
    have h1 : HasFDerivAt (fun z : ℂ => (-z.re / p, z.im / p))
        ((-p⁻¹ • reCLM).prod (p⁻¹ • imCLM)) z := by
      have h2 : (fun z : ℂ => (-z.re / p, z.im / p)) = (-p⁻¹ • reCLM).prod (p⁻¹ • imCLM) := by
        ext z <;> simp [div_eq_inv_mul]
      rw [h2]
      exact ContinuousLinearMap.hasFDerivAt _
    have h2 := ((hh.smooth.differentiable (by simp) (-z.re / p, z.im / p)).hasFDerivAt.comp z
      h1).fderiv
    have h3 : h' = (fun q : ℝ × ℝ => h q.1 q.2) ∘ fun z : ℂ => (-z.re / p, z.im / p) := rfl
    have h4 : ((-p⁻¹ • reCLM).prod (p⁻¹ • imCLM)) 1 = -p⁻¹ • ((1 : ℝ), (0 : ℝ)) := by simp
    have h5 : ((-p⁻¹ • reCLM).prod (p⁻¹ • imCLM)) I = p⁻¹ • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h3, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h4, h5, map_smul,
      map_smul, (hh.hasDerivAt_fst _ _).deriv, (hh.hasDerivAt_snd _ _).deriv]
    simp
  have hadj (z : ℂ) : planeAdjoint A A' Q (fun z => I * h' z) z =
      p⁻¹ * cylinderOperator (fun _ => S) h (-z.re / p) (z.im / p) := by
    have hI (x y : ℂ) : ⟪I * x, I * y⟫ = ⟪x, y⟫ := by simp [real_inner_eq_re_inner]
    have h1 (z x : ℂ) : (A z).adjoint (I * x) = x := ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, (hA z y).1, hI]
    have h2 (z x : ℂ) : (A' z).adjoint (I * x) = -(I * x) := ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, (hA z y).2.1, inner_neg_left, inner_neg_right]
    have h3 (z x : ℂ) : (Q z).adjoint (I * x) = p⁻¹ * S (z.im / p) x := by
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ← inv_mul_cancel_left₀ hp' (Q z y), (hA z y).2.2,
        ← ofReal_inv, ← real_smul, ← real_smul, inner_smul_left, inner_smul_right, hI,
        hS.inner_apply]
      rfl
    have h4 : fderiv ℝ (fun x => -(I * h' x)) z I = -(I * fderiv ℝ h' z I) := by
      have h5 : DifferentiableAt ℝ h' z :=
        ((hh.smooth.comp hmap').differentiable (by simp)).differentiableAt
      rw [fderiv_fun_neg, fderiv_const_mul h5]
      rfl
    simp only [planeAdjoint, h1, h2, h3]
    rw [h4, (hd z).1, (hd z).2, cylinderOperator]
    ring
  have hp1 (z : ℂ) : h' (z + p * I) = h' z := by
    have h1 : (z + p * I).re = z.re ∧ (z + p * I).im = z.im + p := by simp
    simp only [hh', h1]
    rw [add_div, div_self hp.ne', hh.periodic]
  have h0 (z : ℂ) (hz : z.re ∉ Icc (a - p * L) (b + p * L)) : h' z = 0 := by
    refine hh0 _ _ ?_
    by_contra! h
    rw [← sub_nonneg, ← sub_nonneg (b := -z.re / p), ← mul_nonneg_iff_of_pos_left hp,
      ← mul_nonneg_iff_of_pos_left hp (b := -a / p + L - -z.re / p)] at h
    field_simp at h
    exact hz ⟨by linarith [h.2], by linarith [h.1]⟩
  have hG1 (z : ℂ) (hz : z.re ∉ Icc (a - p * L) (b + p * L)) : G z = 0 :=
    hG0 z fun h => hz ⟨by nlinarith [h.1, mul_pos hp hL], by nlinarith [h.2, mul_pos hp hL]⟩
  have hmem (s t : ℝ) : h' ⟨-p * s, p * t⟩ = h s t := by
    simp only [hh']
    congr 1 <;> field_simp
  refine ⟨fun z => I * h' z, contDiff_const.mul (hh.smooth.comp hmap'), fun z => by simp only [hp1],
    fun z hz => by simp only [h0 z hz, mul_zero], fun c => ?_⟩
  have hN : ∫ z in Icc (a - p * L) (b + p * L) ×ℂ Icc c (c + p), ‖G z‖ ^ 2 =
      ∫ s, ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 := by
    rw [setIntegral_period_eq_mul hp hG.continuous hGp hG1]
    simp only [hg, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
      intervalIntegral.integral_const_mul, integral_const_mul]
  rw [hN]
  constructor
  · have h1 := setIntegral_period_eq_mul (f := h') hp (hh.smooth.comp hmap').continuous hp1 h0 c
    simp only [hmem] at h1
    simp only [norm_mul, norm_I, one_mul]
    rw [h1, mul_pow, Real.sq_sqrt (le_max_right _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        sq_nonneg _))) (sq_nonneg _)
  · have h1 := setIntegral_period_eq_mul (a := a - p * L) (b := b + p * L)
      (f := fun z => p⁻¹ * cylinderOperator (fun _ => S) h (-z.re / p) (z.im / p) - G z) hp
      ((continuous_const.mul ((hh.cylinderOperator hS).smooth.comp hmap').continuous).sub
        hG.continuous) (fun z => ?_) (fun z hz => ?_) c
    · simp only [hadj]
      rw [h1]
      refine le_trans (le_of_eq ?_) hDh
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s => ?_)
      beta_reduce
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h2 : -(-p * s) / p = s ∧ p * t / p = t := by constructor <;> field_simp
      simp only [h2]
      rw [← sq_abs p, ← Real.norm_eq_abs, ← norm_real, ← mul_pow, ← norm_mul, mul_sub, ofReal_inv,
        mul_inv_cancel_left₀ hp']
    · have h1 : (z + p * I).re = z.re ∧ (z + p * I).im = z.im + p := by simp
      simp only [hGp, h1]
      rw [add_div, div_self hp.ne', (hh.cylinderOperator hS).periodic]
    · rw [hG1 z hz, sub_zero, ← hadj]
      have h1 : (fun z => I * h' z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_re).mem_nhds hz] with x hx
        rw [h0 x hx, mul_zero]
      rw [planeAdjoint_congr h1]
      simp [planeAdjoint]

end SeibergWitten.DiscSurface
