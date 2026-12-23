/-
Elliptic equations of order one on small discs in the plane.
-/
import Canon.Lemmas.FloerAnalysis.TR.Carleman
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Elliptic equations on small discs

An elliptic operator of order one bounds the derivatives of the functions with support in a small
disc, and so the functions themselves, by a constant which tends to zero with the disc. The same
holds for its adjoint.

## Main definitions

* `SeibergWitten.DiscSurface.adjointTerm`: the term of order zero of an adjoint.

## Main results

* `SeibergWitten.DiscSurface.IsPlaneTest.integral_norm_sq_le`: Poincaré's inequality.
* `SeibergWitten.DiscSurface.IsPlaneTest.planeAdjoint_eq`: adjoints are operators of order one.
* `SeibergWitten.DiscSurface.exists_integral_norm_sq_fderiv_le`: the bound of the derivatives.
* `SeibergWitten.DiscSurface.exists_ball_integral_le`: the bound for the adjoint.
-/

open AngularForm Complex Filter FloerAnalysis MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

section Constant

/-- Multiplication by the imaginary unit is skew. -/
private theorem inner_I_mul_comm (a b : ℂ) : ⟪I * b, a⟫ = -⟪I * a, b⟫ := by
  simp only [Complex.inner, map_mul, conj_I, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
    conj_im]
  ring

/-- The determinant of the derivative of a test function has integral zero. -/
private theorem integral_inner_I_mul_eq_zero {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : ∫ z, ⟪I * fderiv ℝ w z 1, fderiv ℝ w z I⟫ = 0 := by
  have hd (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ w z v :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hs (z : ℂ) : fderiv ℝ (fun z => fderiv ℝ w z I) z 1 =
      fderiv ℝ (fun z => fderiv ℝ w z 1) z I := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ w) z :=
      (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    have h2 (v : ℂ) := fderiv_clm_apply h1 (differentiableAt_const v)
    rw [h2, h2]
    simpa using ((contDiff_infty.1 hw 2).contDiffAt.isSymmSndFDerivAt (by simp)) 1 I
  let F (v : ℂ) (z : ℂ) : ℝ := ⟪I * w z, fderiv ℝ w z v⟫
  have hI : ContDiff ℝ ∞ fun z => I * w z := contDiff_const.mul hw
  have hF (v : ℂ) : ContDiff ℝ ∞ (F v) := hI.inner ℝ (hd v)
  have hFc (v : ℂ) : HasCompactSupport (F v) := by
    refine hc.mono' fun z hz => subset_tsupport _ fun h => hz ?_
    simp [F, h]
  have hF' (v u z : ℂ) : fderiv ℝ (F v) z u = ⟪I * w z, fderiv ℝ (fun z => fderiv ℝ w z v) z u⟫ +
      ⟪I * fderiv ℝ w z u, fderiv ℝ w z v⟫ := by
    refine (fderiv_inner_apply ℝ (hI.differentiable (by simp) z)
      ((hd v).differentiable (by simp) z) u).trans ?_
    rw [fderiv_const_mul (hw.differentiable (by simp) z)]
    rfl
  have h1 := integral_fderiv_apply_eq_zero ((hF I).of_le (by simp)) (hFc I) 1
  have h2 := integral_fderiv_apply_eq_zero ((hF 1).of_le (by simp)) (hFc 1) I
  have h3 (u v : ℂ) : Integrable fun z => fderiv ℝ (F v) z u :=
    Continuous.integrable_of_hasCompactSupport
      (((hF v).continuous_fderiv (by simp)).clm_apply continuous_const) ((hFc v).fderiv_apply ℝ u)
  have h4 : ∫ z, (fderiv ℝ (F I) z 1 - fderiv ℝ (F 1) z I) = 0 := by
    rw [integral_sub (h3 _ _) (h3 _ _), h1, h2, sub_zero]
  have h5 (z : ℂ) : fderiv ℝ (F I) z 1 - fderiv ℝ (F 1) z I =
      2 * ⟪I * fderiv ℝ w z 1, fderiv ℝ w z I⟫ := by
    rw [hF', hF', hs, inner_I_mul_comm (fderiv ℝ w z 1)]
    ring
  simp only [h5] at h4
  rw [integral_const_mul] at h4
  linarith

/-- Quadratic functions on the plane without zeros are definite. -/
private theorem exists_mul_norm_sq_le {g : ℂ → ℝ} (hg : Continuous g)
    (h2 : ∀ (r : ℝ) e, g (r * e) = r ^ 2 * g e) (h0 : ∀ e, e ≠ 0 → g e ≠ 0) :
    ∃ s c : ℝ, |s| = 1 ∧ 0 < c ∧ ∀ e, c * ‖e‖ ^ 2 ≤ s * g e := by
  have key {g : ℂ → ℝ} (hg : Continuous g) (h2 : ∀ (r : ℝ) e, g (r * e) = r ^ 2 * g e)
      (h0 : ∀ e, e ≠ 0 → g e ≠ 0) (h1 : 0 < g 1) : ∃ c, 0 < c ∧ ∀ e, c * ‖e‖ ^ 2 ≤ g e := by
    have hS : IsPreconnected (sphere (0 : ℂ) 1) :=
      isPreconnected_sphere (by simp [rank_real_complex]) 0 1
    have h3 (e : ℂ) (he : e ∈ sphere (0 : ℂ) 1) : e ≠ 0 := ne_of_mem_sphere he one_ne_zero
    have h4 (e : ℂ) (he : e ∈ sphere (0 : ℂ) 1) : 0 < g e := by
      by_contra! h5
      obtain ⟨e', h6, h7⟩ := hS.intermediate_value he (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)
        hg.continuousOn ⟨h5, h1.le⟩
      exact h0 e' (h3 e' h6) h7
    obtain ⟨e₀, h5, h6⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hg.continuousOn
    refine ⟨g e₀, h4 e₀ h5, fun e => ?_⟩
    rcases eq_or_ne e 0 with rfl | he
    · have h7 := h2 0 0
      simp at h7
      simp [h7]
    · have h7 : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      have h8 := h6 (show (‖e‖⁻¹ : ℂ) * e ∈ sphere (0 : ℂ) 1 by simp [h7])
      have h9 := h2 ‖e‖ ((‖e‖⁻¹ : ℂ) * e)
      rw [mul_inv_cancel_left₀ (by exact_mod_cast h7)] at h9
      rw [h9, mul_comm]
      exact mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
  rcases (h0 1 one_ne_zero).lt_or_gt with h1 | h1
  · obtain ⟨c, hc, h⟩ := key (g := fun e => -g e) hg.neg (fun r e => by rw [h2, mul_neg])
      (fun e he => neg_ne_zero.2 (h0 e he)) (neg_pos.2 h1)
    exact ⟨-1, c, by simp, hc, fun e => (h e).trans_eq (neg_one_mul _).symm⟩
  · obtain ⟨c, hc, h⟩ := key hg h2 h0 h1
    exact ⟨1, c, by simp, hc, fun e => (h e).trans_eq (one_mul _).symm⟩

/-- Elliptic operators bound all derivatives up to the determinant. -/
private theorem exists_norm_sq_add_le {A B : ℂ →L[ℝ] ℂ}
    (h : ∀ x y : ℝ, (x, y) ≠ 0 → Function.Injective (x • A + y • B)) : ∃ K l : ℝ, 0 < K ∧
      ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ K * ‖A a + B b‖ ^ 2 + l * ⟪I * a, b⟫ := by
  have hA : Function.Injective A := by simpa using h 1 0 (by simp)
  let L := LinearEquiv.ofInjectiveEndo A.toLinearMap hA
  let Q : ℂ →L[ℝ] ℂ := L.toContinuousLinearEquiv.symm.toContinuousLinearMap
  have hQ (a : ℂ) : Q (A a) = a := L.symm_apply_apply a
  have hQ' (a : ℂ) : A (Q a) = a := L.apply_symm_apply a
  let T : ℂ →L[ℝ] ℂ := -(Q ∘L B)
  obtain ⟨s, c, hs, hc, h1⟩ := exists_mul_norm_sq_le (g := fun e => ⟪I * T e, e⟫) (by fun_prop)
    (fun r e => by
      have h1 : T (r * e) = r * T e := by simpa using map_smul T r e
      rw [h1, mul_left_comm]
      have h3 (u v : ℂ) : ⟪(r : ℂ) * u, r * v⟫ = r ^ 2 * ⟪u, v⟫ := by
        rw [← real_smul, ← real_smul, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
      exact h3 _ _) (fun e he h1 => by
      have h3 : T e = (⟪e, T e⟫ / ‖e‖ ^ 2 : ℝ) * e := by
        have h3 : conj e * T e = (⟪e, T e⟫ : ℝ) := by
          refine Complex.ext (by rw [ofReal_re, Complex.inner, mul_comm]) ?_
          simp only [Complex.inner, map_mul, conj_I, mul_re, mul_im, neg_re, neg_im, I_re, I_im,
            conj_re, conj_im, ofReal_im] at h1 ⊢
          linarith
        have h4 : conj e ≠ 0 := by simpa using he
        rw [ofReal_div, ← h3, ofReal_pow, ← conj_mul']
        field_simp
      set r : ℝ := ⟪e, T e⟫ / ‖e‖ ^ 2
      refine he (h r 1 (by simp) ?_)
      have h4 : A (T e) = -B e := by
        change A (-Q (B e)) = _
        rw [map_neg, hQ']
      have h5 : A (r * e) = r * A e := by simpa using map_smul A r e
      rw [h3, h5] at h4
      simp [h4])
  have h2 (a b : ℂ) : a - T b = Q (A a + B b) := by
    rw [map_add, hQ, neg_apply, sub_neg_eq_add]
    rfl
  obtain ⟨M, hM, hQM⟩ := Q.bound
  obtain ⟨τ, hτ, hTτ⟩ := T.bound
  have h3 (a b : ℂ) : c ^ 2 * ‖b‖ ^ 2 ≤ ‖a - T b‖ ^ 2 + 2 * c * s * ⟪I * a, b⟫ := by
    have h4 := h1 b
    have h5 : |s * ⟪I * (a - T b), b⟫| ≤ ‖a - T b‖ * ‖b‖ := by
      rw [abs_mul, hs, one_mul]
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [norm_mul, norm_I, one_mul]
    have h6 : s * ⟪I * a, b⟫ = s * ⟪I * (a - T b), b⟫ + s * ⟪I * T b, b⟫ := by
      rw [← mul_add, ← inner_add_left, ← mul_add, sub_add_cancel]
    nlinarith [neg_abs_le (s * ⟪I * (a - T b), b⟫), sq_nonneg (‖a - T b‖ - c * ‖b‖)]
  set κ := (2 * τ ^ 2 + 1) / c ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨(2 + κ) * M ^ 2, κ * (2 * c * s), by positivity, fun a b => ?_⟩
  have h4 : ‖a - T b‖ ^ 2 ≤ M ^ 2 * ‖A a + B b‖ ^ 2 := by
    rw [← mul_pow, h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQM _) 2
  have h5 : ‖a‖ ^ 2 ≤ 2 * ‖a - T b‖ ^ 2 + 2 * τ ^ 2 * ‖b‖ ^ 2 := by
    have h5 : ‖a‖ ≤ ‖a - T b‖ + τ * ‖b‖ := by
      refine le_trans ?_ (add_le_add_right (hTτ b) _)
      simpa using norm_add_le (a - T b) (T b)
    nlinarith [norm_nonneg a, sq_nonneg (‖a - T b‖ - τ * ‖b‖)]
  have h6 := mul_le_mul_of_nonneg_left (h3 a b) hκ0
  have h7 : κ * (c ^ 2 * ‖b‖ ^ 2) = (2 * τ ^ 2 + 1) * ‖b‖ ^ 2 := by
    rw [hκ]
    field_simp
  have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 + κ by positivity)
  linarith

end Constant

section Tests

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {U : Set ℂ}
  {A B C : ℂ → E →L[ℝ] F}

/-- The squares of continuous functions with compact support are integrable. -/
theorem integrable_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable fun z => ‖f z‖ ^ 2 :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport <| hc.mono' fun z hz =>
    subset_tsupport _ fun h => hz (by simp [h])

/-- **Poincaré's inequality** for functions on a ball. -/
theorem IsPlaneTest.integral_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℂ} {ρ : ℝ} {w : ℂ → E} (hw : IsPlaneTest (ball c ρ) w) :
    ∫ z, ‖w z‖ ^ 2 ≤ 4 * ρ ^ 2 * ∫ z, ‖fderiv ℝ w z 1‖ ^ 2 := by
  let F (z : ℂ) : ℝ := reCLM (z - c) * ‖w z‖ ^ 2
  have hF : ContDiff ℝ ∞ F :=
    (reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul (hw.contDiff.norm_sq ℝ)
  have hFc : HasCompactSupport F := hw.hasCompactSupport.mono' fun z hz =>
    subset_tsupport _ fun h => hz (by simp [F, h])
  have hF' (z : ℂ) : fderiv ℝ F z 1 = ‖w z‖ ^ 2 + reCLM (z - c) * (2 * ⟪w z, fderiv ℝ w z 1⟫) := by
    have h1 : HasFDerivAt (fun z : ℂ => reCLM (z - c)) reCLM z :=
      reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
    rw [(h1.fun_mul (hw.contDiff.differentiable (by simp) z).hasFDerivAt.norm_sq).fderiv]
    simp
    ring
  have h1 := integral_fderiv_apply_eq_zero (hF.of_le (by simp)) hFc 1
  have h2 : Integrable fun z => fderiv ℝ F z 1 :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ 1)
  have h3 := (integrable_norm_sq ((hw.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const) (hw.hasCompactSupport.fderiv_apply ℝ 1)).const_mul (4 * ρ ^ 2)
  have h4 := integral_mono (integrable_norm_sq hw.contDiff.continuous hw.hasCompactSupport)
    ((h2.const_mul 2).add h3) fun z => ?_
  · rwa [integral_add' (h2.const_mul 2) h3, integral_const_mul, h1, mul_zero, zero_add,
      integral_const_mul] at h4
  · change ‖w z‖ ^ 2 ≤ 2 * fderiv ℝ F z 1 + 4 * ρ ^ 2 * ‖fderiv ℝ w z 1‖ ^ 2
    rw [hF']
    by_cases hz : z ∈ ball c ρ
    · have h5 : |reCLM (z - c)| ≤ ρ := (abs_re_le_norm _).trans (mem_ball_iff_norm.1 hz).le
      have h6 := abs_real_inner_le_norm (w z) (fderiv ℝ w z 1)
      have h7 : |reCLM (z - c) * ⟪w z, fderiv ℝ w z 1⟫| ≤ ρ * (‖w z‖ * ‖fderiv ℝ w z 1‖) := by
        rw [abs_mul]
        exact mul_le_mul h5 h6 (abs_nonneg _) ((abs_nonneg _).trans h5)
      nlinarith [neg_abs_le (reCLM (z - c) * ⟪w z, fderiv ℝ w z 1⟫),
        sq_nonneg (‖w z‖ - 2 * ρ * ‖fderiv ℝ w z 1‖)]
    · have h5 : w z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hw.tsupport_subset h)
      rw [h5, norm_zero, inner_zero_left]
      simp
      positivity

omit [FiniteDimensional ℝ E] in
theorem IsPlaneTest.mono {V : Set ℂ} {w : ℂ → E} (hw : IsPlaneTest U w) (h : U ⊆ V) :
    IsPlaneTest V w :=
  ⟨hw.contDiff, hw.hasCompactSupport, hw.tsupport_subset.trans h⟩

omit [FiniteDimensional ℝ E] in
/-- Functions and their derivatives vanish off the support. -/
private theorem eq_zero_of_notMem {w : ℂ → E} {z : ℂ} (hz : z ∉ tsupport w) :
    w z = 0 ∧ fderiv ℝ w z = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hz,
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Operators with continuous coefficients take tests to continuous functions. -/
theorem IsPlaneTest.continuous_planeOperator (hU : IsOpen U) (hA : ContinuousOn A U)
    (hB : ContinuousOn B U) (hC : ContinuousOn C U) {w : ℂ → E}
    (hw : IsPlaneTest U w) : Continuous (planeOperator A B C w) ∧
      HasCompactSupport (planeOperator A B C w) := by
  have h1 (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 (z : ℂ) (hz : z ∉ tsupport w) : planeOperator A B C w z = 0 := by
    simp [planeOperator, eq_zero_of_notMem hz]
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, hw.hasCompactSupport.mono' fun z hz => by
    by_contra h
    exact hz (h2 z h)⟩
  by_cases hz : z ∈ tsupport w
  · have h3 := hU.mem_nhds (hw.tsupport_subset hz)
    exact (((hA.continuousAt h3).clm_apply (h1 1).continuousAt).add
      ((hB.continuousAt h3).clm_apply (h1 I).continuousAt)).add
        ((hC.continuousAt h3).clm_apply hw.contDiff.continuous.continuousAt)
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with x hx
    exact (h2 x hx).symm

/-- The coefficient of order zero of the adjoint of an operator of order one. -/
def adjointTerm (A B C : ℂ → E →L[ℝ] F) (z : ℂ) : F →L[ℝ] E :=
  (C z).adjoint - fderiv ℝ (fun x => (A x).adjoint) z 1 - fderiv ℝ (fun x => (B x).adjoint) z I

/-- **The adjoint of an operator of order one** is an operator of order one. -/
theorem IsPlaneTest.planeAdjoint_eq (hU : IsOpen U) (hA : DifferentiableOn ℝ A U)
    (hB : DifferentiableOn ℝ B U) {w : ℂ → F} (hw : IsPlaneTest U w) (z : ℂ) :
    planeAdjoint A B C w z = planeOperator (fun z => -(A z).adjoint) (fun z => -(B z).adjoint)
      (adjointTerm A B C) w z := by
  by_cases hz : z ∈ tsupport w
  · have h1 {A : ℂ → E →L[ℝ] F} (hA : DifferentiableOn ℝ A U) (v : ℂ) :
        fderiv ℝ (fun x => (A x).adjoint (w x)) z v =
          (A z).adjoint (fderiv ℝ w z v) + fderiv ℝ (fun x => (A x).adjoint) z v (w z) := by
      have h2 : DifferentiableAt ℝ (fun x => (A x).adjoint) z :=
        (adjointCLM (E := E) (V := F)).differentiableAt.comp z
          (hA.differentiableAt (hU.mem_nhds (hw.tsupport_subset hz)))
      rw [fderiv_clm_apply h2 (hw.contDiff.differentiable (by simp) z)]
      rfl
    rw [planeAdjoint, h1 hA, h1 hB, planeOperator, adjointTerm]
    simp only [neg_apply, sub_apply]
    abel
  · have h1 (A : ℂ → E →L[ℝ] F) (v : ℂ) : fderiv ℝ (fun x => (A x).adjoint (w x)) z v = 0 := by
      have h2 : (fun x => (A x).adjoint (w x)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with x hx
        rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
      rw [h2.fderiv_eq]
      simp
    simp [planeAdjoint, planeOperator, h1, eq_zero_of_notMem hz]

end Tests

/-- There are small numbers with small squares. -/
private theorem exists_mul_sq_le (M : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ x > 0, x ≤ r ∧ M * x ^ 2 ≤ t := by
  have h1 : Filter.Tendsto (fun x : ℝ => M * x ^ 2) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨x, h2, h3⟩ := (((h1.mono_left nhdsWithin_le_nhds).eventually_le_const ht).and
    (Ioc_mem_nhdsGT hr)).exists
  exact ⟨x, h3.1, h3.2, h2⟩

/-- **Elliptic equations** bound the derivatives of functions on small discs. -/
theorem exists_integral_norm_sq_fderiv_le {U : Set ℂ} (hU : IsOpen U) {A B C : ℂ → ℂ →L[ℝ] ℂ}
    (hA : ContinuousOn A U) (hB : ContinuousOn B U) (hC : ContinuousOn C U) {c : ℂ} (hc : c ∈ U)
    (he : ∀ x y : ℝ, (x, y) ≠ 0 → Function.Injective (x • A c + y • B c)) :
    ∃ K > 0, ∃ ρ > 0, ball c ρ ⊆ U ∧ ∀ w, IsPlaneTest (ball c ρ) w →
      ∫ z, (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z I‖ ^ 2) ≤
        K * ∫ z, ‖planeOperator A B C w z‖ ^ 2 := by
  obtain ⟨K, l, hK, h1⟩ := exists_norm_sq_add_le he
  set N := ‖C c‖ + 1
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨η, hη, -, hηK⟩ := exists_mul_sq_le (4 * K) one_pos hq
  have h2 : ∀ᶠ z in 𝓝 c, z ∈ U ∧ ‖A z - A c‖ ≤ η ∧ ‖B z - B c‖ ≤ η ∧ ‖C z‖ ≤ N := by
    have hcU := hU.mem_nhds hc
    filter_upwards [hcU, hA.continuousAt hcU (closedBall_mem_nhds _ hη),
      hB.continuousAt hcU (closedBall_mem_nhds _ hη),
      (hC.continuousAt hcU).norm.eventually_le_const (lt_add_one _)] with z h3 h4 h5 h6
    exact ⟨h3, mem_closedBall_iff_norm.1 h4, mem_closedBall_iff_norm.1 h5, h6⟩
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨ρ, hρ, hρr, hρK⟩ := exists_mul_sq_le (16 * K * N ^ 2) hr hq
  have hρU : ball c ρ ⊆ U := fun z hz => (h3 z (ball_subset_ball hρr hz)).1
  refine ⟨8 * K, by positivity, ρ, hρ, hρU, fun w hw => ?_⟩
  have h4 (z : ℂ) : ‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z I‖ ^ 2 ≤
      4 * K * ‖planeOperator A B C w z‖ ^ 2 + 4 * K * η ^ 2 *
        (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z I‖ ^ 2) + 4 * K * N ^ 2 * ‖w z‖ ^ 2 +
          l * ⟪I * fderiv ℝ w z 1, fderiv ℝ w z I⟫ := by
    by_cases hz : z ∈ tsupport w
    · obtain ⟨-, h4, h5, h6⟩ := h3 z (ball_subset_ball hρr (hw.tsupport_subset hz))
      set a := fderiv ℝ w z 1 with ha
      set b := fderiv ℝ w z I with hb
      set p := planeOperator A B C w z with hp
      have h7 : A c a + B c b = p - (A z - A c) a - (B z - B c) b - C z (w z) := by
        simp only [hp, planeOperator, ← ha, ← hb, sub_apply]
        abel
      have h8 : ‖A c a + B c b‖ ≤ ‖p‖ + η * ‖a‖ + η * ‖b‖ + N * ‖w z‖ := by
        rw [h7]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add_right ?_ _)) ?_)) ?_)
        · exact ContinuousLinearMap.le_of_opNorm_le _ h4 _
        · exact ContinuousLinearMap.le_of_opNorm_le _ h5 _
        · exact ContinuousLinearMap.le_of_opNorm_le _ h6 _
      have h9 (x y s t : ℝ) : (x + y + s + t) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2) := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (x - s), sq_nonneg (x - t), sq_nonneg (y - s),
          sq_nonneg (y - t), sq_nonneg (s - t)]
      have h10 := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) h8 2).trans (h9 _ _ _ _)) hK.le
      have h11 := h1 a b
      simp only [mul_pow] at h10
      linarith
    · have h5 := eq_zero_of_notMem hz
      simp [h5]
      positivity
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc (v : ℂ) := hw.hasCompactSupport.fderiv_apply ℝ v
  have hP := (hw.mono hρU).continuous_planeOperator hU hA hB hC
  have i1 (v : ℂ) := integrable_norm_sq (hd v) (hdc v)
  have i2 := (integrable_norm_sq hP.1 hP.2).const_mul (4 * K)
  have i3 := ((i1 1).add (i1 I)).const_mul (4 * K * η ^ 2)
  have i4 := (integrable_norm_sq hw.contDiff.continuous hw.hasCompactSupport).const_mul
    (4 * K * N ^ 2)
  have i5 : Integrable fun z => l * ⟪I * fderiv ℝ w z 1, fderiv ℝ w z I⟫ :=
    (((continuous_const.mul (hd 1)).inner (hd I)).integrable_of_hasCompactSupport ((hdc 1).mono'
      fun z hz => subset_tsupport _ fun h => hz (by simp [h]))).const_mul l
  have h5 := integral_mono ((i1 1).add (i1 I)) (((i2.add i3).add i4).add i5) h4
  rw [integral_add' ((i2.add i3).add i4) i5, integral_add' (i2.add i3) i4, integral_add' i2 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inner_I_mul_eq_zero hw.contDiff hw.hasCompactSupport, mul_zero, add_zero] at h5
  have h6 := hw.integral_norm_sq_le
  have h7 : ∫ z, ‖fderiv ℝ w z 1‖ ^ 2 ≤ ∫ z, (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z I‖ ^ 2) :=
    integral_mono (i1 1) ((i1 1).add (i1 I)) fun z => le_add_of_nonneg_right (sq_nonneg _)
  have h8 : 0 ≤ ∫ z, ‖fderiv ℝ w z 1‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h9 := mul_le_mul_of_nonneg_right hηK (h8.trans h7)
  have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * K * N ^ 2 by positivity)
  have h11 := mul_le_mul_of_nonneg_right hρK h8
  simp only [Pi.add_apply] at h5
  linarith

section Elliptic

variable {U : Set ℂ} {A B C : ℂ → ℂ →L[ℝ] ℂ}

/-- The adjoint of an elliptic operator is elliptic. -/
theorem IsPlaneElliptic.adjoint (he : IsPlaneElliptic A B U) :
    IsPlaneElliptic (fun z => -(A z).adjoint) (fun z => -(B z).adjoint) U := by
  intro z hz x y hxy
  let T := x • A z + y • B z
  have h3 : x • -(A z).adjoint + y • -(B z).adjoint = -T.adjoint := by
    simp only [T, ← adjointCLM_apply, map_add, map_smul, smul_neg, neg_add]
  rw [h3]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (f := T.toLinearMap) (he z hz x y hxy) v
  have h4 : T.adjoint v = 0 := neg_eq_zero.1 hv
  have h5 := T.adjoint_inner_left u v
  rw [h4, inner_zero_left, show T u = v from hu] at h5
  exact inner_self_eq_zero.1 h5.symm

variable (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
  (hC : ContDiffOn ℝ ∞ C U)

/-- The adjoints of a smooth family. -/
theorem contDiffOn_adjoint (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun z => (A z).adjoint) U :=
  (adjointCLM (E := ℂ) (V := ℂ)).contDiff.comp_contDiffOn hA

include hU hA hB hC

/-- The coefficients of the adjoint are smooth. -/
theorem contDiffOn_adjointTerm : ContDiffOn ℝ ∞ (adjointTerm A B C) U := by
  have h1 {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A U) (v : ℂ) :
      ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun z => (A z).adjoint) z v) U :=
    ((contDiffOn_adjoint hA).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  exact ((contDiffOn_adjoint hC).sub (h1 hA 1)).sub (h1 hB I)

variable (he : IsPlaneElliptic A B U)
include he

/-- **Elliptic equations on small discs**: the adjoint bounds functions, by a small constant. -/
theorem exists_ball_integral_le {z : ℂ} (hz : z ∈ U) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ball z ρ ⊆ U ∧
    ∀ w, IsPlaneTest (ball z ρ) w → ∫ z, ‖w z‖ ^ 2 ≤ ε * ∫ z, ‖planeAdjoint A B C w z‖ ^ 2 := by
  obtain ⟨K, hK, ρ₀, hρ₀, hρU, h4⟩ := exists_integral_norm_sq_fderiv_le hU
    (contDiffOn_adjoint hA).continuousOn.neg (contDiffOn_adjoint hB).continuousOn.neg
    (contDiffOn_adjointTerm hU hA hB hC).continuousOn hz (he.adjoint z hz)
  obtain ⟨ρ, hρ, hρρ, hρK⟩ := exists_mul_sq_le (4 * K) hρ₀ hε
  refine ⟨ρ, hρ, (ball_subset_ball hρρ).trans hρU, fun w hw => hw.integral_norm_sq_le.trans ?_⟩
  have i1 (v : ℂ) := integrable_norm_sq ((hw.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const) (hw.hasCompactSupport.fderiv_apply ℝ v)
  have h5 : ∫ z, ‖fderiv ℝ w z 1‖ ^ 2 ≤ ∫ z, (‖fderiv ℝ w z 1‖ ^ 2 + ‖fderiv ℝ w z I‖ ^ 2) :=
    integral_mono (i1 1) ((i1 1).add (i1 I)) fun z => le_add_of_nonneg_right (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h5.trans (h4 w (hw.mono (ball_subset_ball hρρ))))
    (show 0 ≤ 4 * ρ ^ 2 by positivity)).trans ?_
  simp only [(hw.mono ((ball_subset_ball hρρ).trans hρU)).planeAdjoint_eq hU
    (hA.differentiableOn (by simp)) (hB.differentiableOn (by simp))]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun z => sq_nonneg _)

end Elliptic

end SeibergWitten.DiscSurface
