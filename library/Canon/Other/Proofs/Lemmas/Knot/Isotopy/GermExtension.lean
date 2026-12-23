import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A map near a regular point as the end of an ambient isotopy

A smooth map defined near the origin of space, with positive Jacobian determinant there, agrees
on a small ball with the end of an ambient isotopy.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A map vanishing to second order at the origin can be cut off near it to a map with as small
a derivative as wanted, without changing it on a small ball and vanishing off a given
neighbourhood. -/
lemma exists_small_cutoff {R : E → E} {V : Set E} (hV : IsOpen V) (h0 : (0 : E) ∈ V)
    (hR : ContDiffOn ℝ ∞ R V) (hR0 : R 0 = 0) (hR1 : fderiv ℝ R 0 = 0) :
    ∃ (X : E → E) (r : ℝ), 0 < r ∧ closedBall 0 r ⊆ V ∧ ContDiff ℝ ∞ X ∧
      (∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) ∧ (∀ x ∈ closedBall (0 : E) r, X x = R x) ∧
      ∀ x ∉ V, X x = 0 := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η := 1 / (2 * (2 * C + 1))
  have hη : 0 < η := by positivity
  obtain ⟨d, hd, hdV⟩ := Metric.eventually_nhds_iff.1 <| (hV.eventually_mem h0).and <|
    ((hR.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds h0)).norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ R 0‖ < η by rwa [hR1, norm_zero]))
  set r := d / 3 with hrd
  have hr : 0 < r := by positivity
  have hsub : closedBall (0 : E) (2 * r) ⊆ V := fun x hx => (hdV (by
    rw [mem_closedBall] at hx; linarith)).1
  have hRd : ∀ x ∈ closedBall (0 : E) (2 * r), ‖fderiv ℝ R x‖ ≤ η := fun x hx =>
    (hdV (by rw [mem_closedBall] at hx; linarith)).2.le
  have hRb : ∀ x ∈ closedBall (0 : E) (2 * r), ‖R x‖ ≤ η * (2 * r) := fun x hx => by
    have := (convex_closedBall (0 : E) (2 * r)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hR.contDiffAt (hV.mem_nhds (hsub hy))).differentiableAt (by simp)) hRd
      (mem_closedBall_self (by positivity)) hx
    rw [hR0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hη.le)
  let φ : E → ℝ := fun x => χ (r⁻¹ • x)
  have hφ : ContDiff ℝ ∞ φ := χ.contDiff.comp (contDiff_const_smul _)
  have hφ' : ∀ x, ‖fderiv ℝ φ x‖ ≤ C * r⁻¹ := fun x => by
    have h : HasFDerivAt φ ((fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      (((χ.contDiff (n := ⊤)).differentiable (by simp)) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul r⁻¹)
    rw [h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
  have hzero : ∀ x, x ∉ closedBall (0 : E) (2 * r) → ∀ᶠ y in 𝓝 x, φ y = 0 := fun x hx => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    refine χ.zero_of_le_dist ?_
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    rw [le_inv_mul_iff₀ hr]
    change r * 2 ≤ ‖y‖
    linarith
  refine ⟨fun x => φ x • R x, r, hr, fun x hx => hsub (closedBall_subset_closedBall
    (by linarith) hx), contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => by simp [(hzero x fun h => hx (hsub h)).self_of_nhds]⟩
  · by_cases hx : x ∈ V
    · exact hφ.contDiffAt.smul (hR.contDiffAt (hV.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hzero x fun h => hx (hsub h)] with y hy
      rw [hy, zero_smul]
  · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    by_cases hx : x ∈ closedBall (0 : E) (2 * r)
    · have hd' : HasFDerivAt (fun x => φ x • R x)
          (φ x • fderiv ℝ R x + (fderiv ℝ φ x).smulRight (R x)) x :=
        (hφ.differentiable (by simp) x).hasFDerivAt.smul
          ((hR.contDiffAt (hV.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt
      rw [hd'.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have h1 : |φ x| * ‖fderiv ℝ R x‖ ≤ 1 * η := mul_le_mul
        (by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) (hRd x hx) (norm_nonneg _) zero_le_one
      have h2 : ‖fderiv ℝ φ x‖ * ‖R x‖ ≤ C * r⁻¹ * (η * (2 * r)) :=
        mul_le_mul (hφ' x) (hRb x hx) (norm_nonneg _) (by positivity)
      have h3 : C * r⁻¹ * (η * (2 * r)) = 2 * C * η := by field_simp
      have h4 : (2 * C + 1) * η = 1 / 2 := by simp only [η]; field_simp
      linarith
    · have : (fun x => φ x • R x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hzero x hx] with y hy
        rw [hy, zero_smul]
      rw [this.fderiv_eq, fderiv_fun_const]
      simp
  · have : φ x = 1 := χ.one_of_mem_closedBall (by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr)] at hx ⊢
      rw [inv_mul_le_iff₀ hr, mul_one]
      exact hx)
    simp only [this, one_smul]

/-- A smooth map near the origin with positive Jacobian determinant there agrees near it with
the end of an ambient isotopy. -/
theorem exists_ambientIsotopy_of_germ {f : E → E} {V : Set E} (hV : IsOpen V)
    (h0 : (0 : E) ∈ V) (hf : ContDiffOn ℝ ∞ f V) (hdet : 0 < (fderiv ℝ f 0).det) :
    ∃ (ψ : AmbientIsotopy) (r : ℝ), 0 < r ∧ closedBall 0 r ⊆ V ∧
      ∀ x ∈ closedBall (0 : E) r, ψ.toFun 1 x = f x := by
  set A := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hA : ∀ v, A v = fderiv ℝ f 0 v := fun v => rfl
  let R : E → E := fun x => A.symm (f x - f 0) - x
  have hR : ContDiffOn ℝ ∞ R V :=
    (A.symm.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)).sub contDiffOn_id
  have hR1 : fderiv ℝ R 0 = 0 := by
    have h : HasFDerivAt R ((A.symm : E →L[ℝ] E).comp (fderiv ℝ f 0) -
        ContinuousLinearMap.id ℝ E) 0 :=
      ((A.symm : E →L[ℝ] E).hasFDerivAt.comp 0
        (((hf.contDiffAt (hV.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt.sub_const
          (f 0))).sub (hasFDerivAt_id 0)
    rw [h.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, ← hA,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply, sub_self, _root_.zero_apply]
  obtain ⟨X, r, hr, hrV, hX, hsmall, heq, -⟩ := exists_small_cutoff hV h0 hR (by simp [R]) hR1
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small hX hsmall
  let Φ : E → E := fun x => f 0 + A (ψ.toFun 1 x)
  let Ψ : E → E := fun y => ψ.invFun 1 (A.symm (y - f 0))
  have hnear : ∀ x ∈ closedBall (0 : E) r, Φ x = f x := fun x hx => by
    simp [Φ, hψ, heq x hx, R]
  have hΦd : fderiv ℝ Φ 0 = fderiv ℝ f 0 :=
    (eventuallyEq_of_mem (closedBall_mem_nhds 0 hr) hnear).fderiv_eq
  obtain ⟨θ, hθ⟩ := AmbientIsotopy.exists_eq_of_det_pos (Φ := Φ) (Ψ := Ψ)
    (contDiff_const.add (A.contDiff.comp (ψ.smooth_at 1)))
    ((ψ.smooth_inv_at 1).comp (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
    (fun x => by simp [Φ, Ψ, ψ.left_inv 1 x]) (fun y => by simp [Φ, Ψ, ψ.right_inv 1 _])
    (by rwa [hΦd])
  exact ⟨θ, r, hr, hrV, fun x hx => (hθ x).trans (hnear x hx)⟩

end Canon
