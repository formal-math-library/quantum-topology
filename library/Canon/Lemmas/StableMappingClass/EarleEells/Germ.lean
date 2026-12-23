/-
Straightening families of germs of diffeomorphisms of the half plane at a point.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Straightening families of germs

A smooth family over a simply connected space of germs at zero of immersions into the upper half
plane is deformed to a fixed germ, keeping it fixed where it already is that germ: the first
column of the differential is turned and scaled by a logarithm, then the germs are joined linearly.

## Main results

* `StableMappingClass.EarleEells.exists_smooth_log`: logarithms of families.
* `StableMappingClass.EarleEells.exists_germ_path`: the deformation.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of two vectors of the plane. -/
def det2 (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

/-- The determinant is homogeneous of degree two for complex multiples. -/
theorem det2_mul (c v w : ℂ) : det2 (c * v) (c * w) = Complex.normSq c * det2 v w := by
  simp [det2, Complex.normSq_apply]
  ring

/-- A real-linear map of the plane is injective exactly when its determinant is not zero. -/
theorem injective_iff_det2_ne_zero (A : ℂ →L[ℝ] ℂ) :
    Injective A ↔ det2 (A 1) (A Complex.I) ≠ 0 := by
  have hA : ∀ z : ℂ, A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      simp only [Complex.real_smul, mul_one, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  refine ⟨fun h h0 => ?_, fun h => (injective_iff_map_eq_zero A).2 fun z hz => ?_⟩
  · have h1 : A 1 ≠ 0 := fun e => one_ne_zero (h (e.trans A.map_zero.symm))
    have key : ((Complex.normSq (A 1) : ℝ) : ℂ) * A Complex.I -
        ((A 1).re * (A Complex.I).re + (A 1).im * (A Complex.I).im : ℝ) * A 1 = 0 := by
      unfold det2 at h0
      apply Complex.ext <;> simp [Complex.normSq_apply]
      · linear_combination -(A 1).im * h0
      · linear_combination (A 1).re * h0
    have h2 := h (a₁ := (Complex.normSq (A 1)) • Complex.I -
      ((A 1).re * (A Complex.I).re + (A 1).im * (A Complex.I).im) • (1 : ℂ)) (a₂ := 0) (by
        rw [map_sub, map_smul, map_smul, map_zero, Complex.real_smul, Complex.real_smul, key])
    have h3 := congrArg Complex.im h2
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, mul_one, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, Complex.add_im, zero_mul, sub_zero, Complex.zero_im, map_eq_zero] at h3
    exact h1 h3
  · have e := hA z
    rw [hz] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at e1 e2
    unfold det2 at h
    have hy : z.im = 0 := mul_left_cancel₀ h (by linear_combination (A 1).im * e1 - (A 1).re * e2)
    have hx : z.re = 0 := mul_left_cancel₀ h
      (by linear_combination -(A Complex.I).im * e1 + (A Complex.I).re * e2)
    exact Complex.ext hx hy

/-- A smooth family of nonzero numbers which is one on a connected set has a smooth family of
logarithms which is zero on this set. -/
theorem exists_smooth_log {X : E → ℂ} (hX : ContDiff ℝ ∞ X) (hne : ∀ a, X a ≠ 0) {T : Set E}
    (hT : IsPreconnected T) {a₀ : E} (ha₀ : a₀ ∈ T) (hT1 : ∀ a ∈ T, X a = 1) :
    ∃ L : E → ℂ, ContDiff ℝ ∞ L ∧ (∀ a, Complex.exp (L a) = X a) ∧ ∀ a ∈ T, L a = 0 := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨X a, hne a⟩, hX.continuous.subtype_mk _⟩ : C(E, {z : ℂ // z ≠ 0}))
    a₀ 0 (Subtype.ext (by simp [hT1 a₀ ha₀]))
  have hexp : ∀ a, Complex.exp (F a) = X a := fun a => congrArg Subtype.val (congrFun hF a)
  refine ⟨F, ?_, hexp, fun b hb => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro a₁
    have hlog : ∀ᶠ a in 𝓝 a₁, F a = F a₁ + Complex.log (X a / X a₁) := by
      have hc : ContinuousAt (fun a => (F a - F a₁).im) a₁ :=
        (Complex.continuous_im.comp (F.continuous.sub continuous_const)).continuousAt
      filter_upwards [hc.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
        (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))] with a ha
      rw [← hexp a, ← hexp a₁, ← Complex.exp_sub, Complex.log_exp ha.1 ha.2.le, add_sub_cancel]
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const.add ?_) hlog
    exact (((Complex.contDiffAt_log (by simp [hne a₁])).restrict_scalars ℝ)).comp a₁
      (hX.contDiffAt.mul contDiffAt_const)
  · have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hT
    exact congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun s : T => F s) (g := fun _ => 0)
      (F.continuous.comp continuous_subtype_val) continuous_const
      (fun s => by rw [hexp, hT1 s s.2, Complex.exp_zero]) (x₀ := ⟨a₀, ha₀⟩) hF0) ⟨b, hb⟩

/-- A smooth family of germs at zero of immersions into the upper half plane is deformed to a
fixed germ, keeping it fixed where it already is that germ. -/
theorem exists_germ_path {h : E × ℂ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ Metric.ball 0 r)) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r))
    (hpos : ∀ w, 0 < (h (w, 0)).im) (hgpos : 0 < (g 0).im)
    (hinj : ∀ w, Injective fun v : ℂ => fderiv ℝ h (w, 0) (0, v))
    {T : Set E} (hT : IsPreconnected T) {a₀ : E} (ha₀ : a₀ ∈ T)
    (hTg : ∀ w ∈ T, ∀ z ∈ Metric.ball (0 : ℂ) r, h (w, z) = g z) :
    ∃ e : (ℝ × E) × ℂ → ℂ, ContDiffOn ℝ ∞ e (univ ×ˢ Metric.ball 0 r) ∧
      (∀ u w z, u ≤ 0 → e ((u, w), z) = h (w, z)) ∧ (∀ u w z, 1 ≤ u → e ((u, w), z) = g z) ∧
      (∀ u w, ∀ z ∈ Metric.ball (0 : ℂ) r, w ∈ T → e ((u, w), z) = g z) ∧
      (∀ a, 0 < (e (a, 0)).im) ∧
      ∀ a, Injective fun v : ℂ => fderiv ℝ e (a, 0) (0, v) := by
  have hopen : IsOpen ((univ : Set E) ×ˢ Metric.ball (0 : ℂ) r) :=
    isOpen_univ.prod Metric.isOpen_ball
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  -- the differentials at zero
  set A : E → ℂ →L[ℝ] ℂ := fun w =>
    (fderiv ℝ h (w, 0)).comp (ContinuousLinearMap.inr ℝ E ℂ)
  have hAd : ∀ w, HasFDerivAt (fun z => h (w, z)) (A w) 0 := fun w =>
    ((hh.contDiffAt (hopen.mem_nhds ⟨trivial, h0r⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      (0 : ℂ) (hasFDerivAt_prodMk_right w 0)
  have hAs : ∀ v, ContDiff ℝ ∞ fun w => A w v := fun v => by
    have h1 : ContDiffOn ℝ ∞ (fun a => fderiv ℝ h a (0, v)) (univ ×ˢ Metric.ball 0 r) :=
      (hh.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
    exact contDiffOn_univ.1 (h1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun w _ => ⟨trivial, h0r⟩)
  set B : ℂ →L[ℝ] ℂ := fderiv ℝ g 0
  have hBd : HasFDerivAt g B 0 :=
    ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds h0r)).differentiableAt (by simp)).hasFDerivAt
  have hAT : ∀ w ∈ T, A w = B := fun w hw =>
    (hAd w).unique (hBd.congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds h0r) fun z hz => hTg w hw z hz))
  have hdet : ∀ w, det2 (A w 1) (A w Complex.I) ≠ 0 := fun w =>
    (injective_iff_det2_ne_zero (A w)).1 (hinj w)
  have hdetB : det2 (B 1) (B Complex.I) ≠ 0 := hAT a₀ ha₀ ▸ hdet a₀
  have hsign : ∀ w, 0 < det2 (A w 1) (A w Complex.I) * det2 (B 1) (B Complex.I) := by
    intro w
    set d : E → ℝ := fun w => det2 (A w 1) (A w Complex.I) * det2 (B 1) (B Complex.I)
    have hd : Continuous d := by
      simp only [d, det2]
      have h1 := (hAs 1).continuous
      have h2 := (hAs Complex.I).continuous
      fun_prop
    have hd0 : ∀ w, d w ≠ 0 := fun w => mul_ne_zero (hdet w) hdetB
    by_contra hle
    push Not at hle
    have hpos0 : 0 ≤ d a₀ := by
      simp only [d, hAT a₀ ha₀]
      exact mul_self_nonneg _
    obtain ⟨w', hw'⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨w, hle⟩ ⟨a₀, hpos0⟩
    exact hd0 w' hw'
  have hB1 : B 1 ≠ 0 := fun e => hdetB (by simp [det2, e])
  have hA1 : ∀ w, A w 1 ≠ 0 := fun w e => hdet w (by simp [det2, e])
  obtain ⟨L, hL, hLexp, hLT⟩ := exists_smooth_log (X := fun w => A w 1 / B 1)
    ((hAs 1).div_const _) (fun w => div_ne_zero (hA1 w) hB1) hT ha₀
    fun w hw => by rw [hAT w hw, div_self hB1]
  set u₁ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  set u₂ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have hu₁ : ContDiff ℝ ∞ u₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hu₂ : ContDiff ℝ ∞ u₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let e : (ℝ × E) × ℂ → ℂ := fun a =>
    (1 - u₂ a.1.1) • (h (a.1.2, 0) +
      Complex.exp (-((u₁ a.1.1 : ℂ) * L a.1.2)) * (h (a.1.2, a.2) - h (a.1.2, 0))) +
    u₂ a.1.1 • g a.2
  have heT : ∀ u w, ∀ z ∈ Metric.ball (0 : ℂ) r, w ∈ T → e ((u, w), z) = g z := by
    intro u w z hz hw
    simp only [e, hLT w hw, hTg w hw z hz, hTg w hw 0 h0r, mul_zero, neg_zero, Complex.exp_zero,
      one_mul, add_sub_cancel]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hes : ContDiffOn ℝ ∞ e (univ ×ˢ Metric.ball 0 r) := by
    have hw : ContDiff ℝ ∞ fun a : (ℝ × E) × ℂ => a.1.2 := contDiff_snd.comp contDiff_fst
    have hu : ContDiff ℝ ∞ fun a : (ℝ × E) × ℂ => a.1.1 := contDiff_fst.comp contDiff_fst
    have h0 : ContDiffOn ℝ ∞ (fun a : (ℝ × E) × ℂ => h (a.1.2, 0)) (univ ×ˢ Metric.ball 0 r) :=
      hh.comp (hw.prodMk contDiff_const).contDiffOn fun a _ => ⟨trivial, h0r⟩
    have h1 : ContDiffOn ℝ ∞ (fun a : (ℝ × E) × ℂ => h (a.1.2, a.2))
        (univ ×ˢ Metric.ball 0 r) :=
      hh.comp (hw.prodMk contDiff_snd).contDiffOn fun a ha => ⟨trivial, ha.2⟩
    have hexp : ContDiff ℝ ∞ fun a : (ℝ × E) × ℂ =>
        Complex.exp (-((u₁ a.1.1 : ℂ) * L a.1.2)) :=
      ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
        ((Complex.ofRealCLM.contDiff.comp (hu₁.comp hu)).mul (hL.comp hw)).neg
    exact (((contDiff_const.sub (hu₂.comp hu)).contDiffOn).smul
      (h0.add (hexp.contDiffOn.mul (h1.sub h0)))).add
      ((hu₂.comp hu).contDiffOn.smul (hg.comp contDiff_snd.contDiffOn fun a ha => ha.2))
  refine ⟨e, hes, fun u w z hu => ?_, fun u w z hu => ?_, heT, fun a => ?_, fun a => ?_⟩
  · simp [e, u₁, u₂, Real.smoothTransition.zero_of_nonpos (x := 2 * u)
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hu),
      Real.smoothTransition.zero_of_nonpos (x := 2 * u - 1) (by linarith)]
  · simp [e, u₂, Real.smoothTransition.one_of_one_le (x := 2 * u - 1)
      (le_sub_iff_add_le.2 ((add_le_add hu hu).trans_eq (two_mul _).symm))]
  · have h1 := hpos a.2
    simp only [e, sub_self, mul_zero, add_zero, Complex.add_im, Complex.smul_im, smul_eq_mul]
    rcases (Real.smoothTransition.nonneg (2 * a.1 - 1)).eq_or_lt with h2 | h2
    · simp only [u₂, ← h2, sub_zero, one_mul, zero_mul, add_zero]
      exact h1
    · have h3 : 0 ≤ 1 - u₂ a.1 := sub_nonneg.2 (Real.smoothTransition.le_one _)
      have h4 : 0 < u₂ a.1 * (g 0).im := mul_pos h2 hgpos
      have h5 := mul_nonneg h3 h1.le
      exact add_pos_of_nonneg_of_pos h5 h4
  · -- the differential at zero
    obtain ⟨u, w⟩ := a
    set c := Complex.exp (-((u₁ u : ℂ) * L w))
    have hd : HasFDerivAt (fun z => e ((u, w), z))
        ((1 - u₂ u) • (c • A w) + u₂ u • B) 0 :=
      (((((hAd w).sub_const (h (w, 0))).const_mul c).const_add (h (w, 0))).const_smul
        (1 - u₂ u)).add (hBd.const_smul (u₂ u))
    have hd' : HasFDerivAt (fun z => e ((u, w), z))
        ((fderiv ℝ e ((u, w), 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) ℂ)) 0 :=
      ((hes.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨trivial, h0r⟩)).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℂ)
          (hasFDerivAt_prodMk_right (u, w) 0)
    set M := (fderiv ℝ e ((u, w), 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) ℂ)
    refine (injective_iff_det2_ne_zero M).2 ?_
    have hM : ∀ v, M v = (1 - u₂ u) • (c * A w v) + u₂ u • B v := fun v => by
      rw [show M = _ from hd'.unique hd]
      simp
    rw [hM, hM]
    rcases eq_or_ne (u₂ u) 0 with h0 | h0
    · simp only [h0, sub_zero, one_smul, zero_smul, add_zero, det2_mul]
      exact mul_ne_zero (Complex.normSq_pos.2 (Complex.exp_ne_zero _)).ne' (hdet w)
    · have hu1 : u₁ u = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        by_contra hlt
        exact h0 (Real.smoothTransition.zero_of_nonpos ((sub_neg.2 (not_le.1 hlt)).le))
      have hc1 : c * A w 1 = B 1 := by
        simp only [c, hu1, Complex.ofReal_one, one_mul, Complex.exp_neg, hLexp]
        field_simp [hA1 w, hB1]
      have hpos' : 0 < det2 (c * A w 1) (c * A w Complex.I) * det2 (B 1) (B Complex.I) := by
        rw [det2_mul, mul_assoc]
        exact mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) (hsign w)
      rw [hc1] at hpos' ⊢
      rw [← add_smul, sub_add_cancel, one_smul]
      intro hzero
      have hlin : det2 (B 1) ((1 - u₂ u) • (c * A w Complex.I) + u₂ u • B Complex.I) =
          (1 - u₂ u) * det2 (B 1) (c * A w Complex.I) + u₂ u * det2 (B 1) (B Complex.I) := by
        simp [det2]
        ring
      rw [hlin] at hzero
      have h1 : 0 ≤ 1 - u₂ u := sub_nonneg.2 (Real.smoothTransition.le_one _)
      have h2 : 0 < u₂ u := (Real.smoothTransition.nonneg _).lt_of_ne (Ne.symm h0)
      have h4 : 0 < u₂ u * (det2 (B 1) (B Complex.I) * det2 (B 1) (B Complex.I)) :=
        mul_pos h2 (mul_self_pos.2 hdetB)
      have h5 := mul_nonneg h1 hpos'.le
      have h6 := congrArg (· * det2 (B 1) (B Complex.I)) hzero
      simp only [zero_mul] at h6
      nlinarith

end StableMappingClass.EarleEells
