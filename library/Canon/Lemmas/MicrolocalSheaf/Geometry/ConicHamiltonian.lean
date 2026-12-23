/-
Functions on the cotangent bundle that are homogeneous of degree one, and their gradients.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Profile
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Conic Hamiltonians

A time-dependent function `H (t, x, p)` on the non-zero covectors of a Euclidean space, homogeneous
of degree one in `p` and zero for large `x`.  Its gradient in `p` is homogeneous of degree zero and
its gradient in `x` of degree one, and they are related by Euler's formula.

## Main definitions

* `MicrolocalSheaf.IsConicHamiltonian H`.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E]

/-- The set of the non-zero covectors at all times is open. -/
theorem isOpen_covector_ne_zero : IsOpen {q : ℝ × E × E | q.2.2 ≠ 0} :=
  isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const

variable [InnerProductSpace ℝ E]

/-- The function `H (t, x, p)` is smooth for `p ≠ 0`, homogeneous of degree one in `p`, and zero
when `x` is large. -/
structure IsConicHamiltonian (H : ℝ × E × E → ℝ) : Prop where
  /-- The function is smooth away from the zero covectors. -/
  contDiffOn : ContDiffOn ℝ ∞ H {q | q.2.2 ≠ 0}
  /-- The function is homogeneous of degree one. -/
  smul : ∀ (t : ℝ) (x p : E) (c : ℝ), 0 < c → p ≠ 0 → H (t, x, c • p) = c * H (t, x, p)
  /-- The function is zero for large `x`. -/
  exists_radius : ∃ R : ℝ, ∀ t x p, R ≤ ‖x‖ → H (t, x, p) = 0

namespace IsConicHamiltonian

variable {H : ℝ × E × E → ℝ} (h : IsConicHamiltonian H)
include h

/-- A conic Hamiltonian is smooth at a non-zero covector. -/
theorem contDiffAt {q : ℝ × E × E} (hq : q.2.2 ≠ 0) : ContDiffAt ℝ ∞ H q :=
  h.contDiffOn.contDiffAt (isOpen_covector_ne_zero.mem_nhds hq)

/-- The differential at a multiple of a covector. -/
theorem fderiv_smul {t : ℝ} {x p : E} (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) (a : ℝ) (b w : E) :
    fderiv ℝ H (t, x, c • p) (a, b, c • w) = c * fderiv ℝ H (t, x, p) (a, b, w) := by
  set m : ℝ × E × E →L[ℝ] ℝ × E × E := (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
    (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ ℝ (E × E))).prod
      (c • (ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))))
  have h1 : HasFDerivAt (fun q => H (m q)) ((fderiv ℝ H (t, x, c • p)).comp m) (t, x, p) :=
    HasFDerivAt.comp (t, x, p) (g := H) (f := m)
      ((h.contDiffAt (q := (t, x, c • p)) (smul_ne_zero hc.ne' hp)).differentiableAt
        (by simp)).hasFDerivAt m.hasFDerivAt
  have h2 : HasFDerivAt (fun q => c * H q) (c • fderiv ℝ H (t, x, p)) (t, x, p) :=
    ((h.contDiffAt (q := (t, x, p)) hp).differentiableAt (by simp)).hasFDerivAt.const_mul c
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [isOpen_covector_ne_zero.mem_nhds (x := (t, x, p)) hp] with q hq
    exact h.smul q.1 q.2.1 q.2.2 c hc hq))
  exact DFunLike.congr_fun h3 (a, b, w)

variable [CompleteSpace E]

/-- The gradient in the covector is homogeneous of degree zero. -/
theorem gradFib_smul {t : ℝ} {x p : E} (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    gradFib H (t, x, c • p) = gradFib H (t, x, p) :=
  ext_inner_right ℝ fun w => by
    have h1 := h.fderiv_smul (t := t) (x := x) hp hc 0 0 (c⁻¹ • w)
    rw [smul_inv_smul₀ hc.ne', show ((0 : ℝ), (0 : E), c⁻¹ • w) = c⁻¹ • ((0 : ℝ), (0 : E), w) by
      simp, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc.ne'] at h1
    rw [inner_gradFib, inner_gradFib, h1]

/-- The gradient in the base point is homogeneous of degree one. -/
theorem gradBase_smul {t : ℝ} {x p : E} (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    gradBase H (t, x, c • p) = c • gradBase H (t, x, p) :=
  ext_inner_right ℝ fun w => by
    have h1 := h.fderiv_smul (t := t) (x := x) hp hc 0 w 0
    rw [smul_zero] at h1
    rw [inner_gradBase, real_inner_smul_left, inner_gradBase, h1]

/-- **Euler's formula.** -/
theorem inner_gradFib_self {q : ℝ × E × E} (hq : q.2.2 ≠ 0) : ⟪gradFib H q, q.2.2⟫ = H q := by
  obtain ⟨t, x, p⟩ := q
  rw [inner_gradFib]
  have h1 : HasDerivAt (fun c : ℝ => (t, x, c • p)) ((0 : ℝ), (0 : E), p) 1 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _)
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const p))
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
    ((h.contDiffAt (q := (t, x, p)) hq).differentiableAt (by simp)).hasFDerivAt h1 (by simp)
  have h3 : HasDerivAt (fun c : ℝ => c * H (t, x, p)) (H (t, x, p)) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (H (t, x, p))
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds one_pos] with c hc
  exact h.smul t x p c hc hq

/-- The gradient in the covector is smooth. -/
theorem contDiffOn_gradFib : ContDiffOn ℝ ∞ (gradFib H) {q | q.2.2 ≠ 0} :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    ((h.contDiffOn.fderiv_of_isOpen isOpen_covector_ne_zero (by simp)).clm_comp contDiffOn_const)

/-- The gradient in the base point is smooth. -/
theorem contDiffOn_gradBase : ContDiffOn ℝ ∞ (gradBase H) {q | q.2.2 ≠ 0} :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    ((h.contDiffOn.fderiv_of_isOpen isOpen_covector_ne_zero (by simp)).clm_comp contDiffOn_const)

/-- The differential of the gradient in the covector, paired with the covector. -/
theorem inner_fderiv_gradFib {q : ℝ × E × E} (hq : q.2.2 ≠ 0) (a b : E) :
    ⟪q.2.2, fderiv ℝ (gradFib H) q (0, a, b)⟫ = ⟪gradBase H q, a⟫ := by
  have h1 : DifferentiableAt ℝ (gradFib H) q :=
    (h.contDiffOn_gradFib.contDiffAt (isOpen_covector_ne_zero.mem_nhds hq)).differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ (fun q : ℝ × E × E => q.2.2) q := by fun_prop
  have h3 := fderiv_inner_apply ℝ h1 h2 (0, a, b)
  have h4 : (fun q => ⟪gradFib H q, q.2.2⟫) =ᶠ[𝓝 q] H := by
    filter_upwards [isOpen_covector_ne_zero.mem_nhds hq] with r hr
    exact h.inner_gradFib_self hr
  have h5 : fderiv ℝ (fun q : ℝ × E × E => q.2.2) q (0, a, b) = b := by
    have h6 : HasFDerivAt (fun q : ℝ × E × E => q.2.2)
        ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))) q :=
      ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt
    rw [h6.fderiv]
    rfl
  rw [h4.fderiv_eq, h5, fderiv_eq_timeDeriv_add, map_zero, zero_add] at h3
  rw [real_inner_comm]
  linarith

/-- Both gradients are zero for large `x`. -/
theorem exists_radius_grad : ∃ R : ℝ, ∀ t x p, R < ‖x‖ →
    gradFib H (t, x, p) = 0 ∧ gradBase H (t, x, p) = 0 := by
  obtain ⟨R, hR⟩ := h.exists_radius
  refine ⟨R, fun t x p hx => ?_⟩
  have h1 : H =ᶠ[𝓝 (t, x, p)] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_fst.comp continuous_snd).norm).mem_nhds (x := (t, x, p)) hx] with q hq
    exact hR q.1 q.2.1 q.2.2 (le_of_lt hq)
  simp [gradFib, gradBase, h1.fderiv_eq]

end IsConicHamiltonian

end MicrolocalSheaf
