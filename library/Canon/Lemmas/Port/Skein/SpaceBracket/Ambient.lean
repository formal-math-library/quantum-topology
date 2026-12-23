import Canon.Lemmas.Port.Knot.DiffeoIsotopy
import Canon.Lemmas.Port.Knot.IsotopyExtension
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Canon.Lemmas.Port.Skein.Homotopy.SupportedIsotopy
import Canon.Lemmas.Port.Notions.Knot.Framed.FramingNumber
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Port.Skein.FramingParity.FrameSpace
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Canon.Lemmas.Port.Skein.TraceMap.Transport
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.BigOperators.Fin
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Ambient isotopies and local models

An ambient isotopy of space moves a framed link to an isotopic one, and a local model to the model
in the moved coordinates. Coordinates of space near a point may be straightened by an ambient
isotopy, so that they become the identity near the origin.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff Topology

namespace Port

open Skein.FrameParity

namespace AmbientIsotopy

variable (ψ : AmbientIsotopy)

lemma contDiff_toFun (t : ℝ) : ContDiff ℝ ∞ (ψ.toFun t) :=
  ψ.smooth.comp (contDiff_const.prodMk contDiff_id)

end AmbientIsotopy

namespace Skein.SpaceBracket

/-- The tangent map of the end of an ambient isotopy. -/
def push (ψ : AmbientIsotopy) : TangentBundle (𝓡 3) E3 → TangentBundle (𝓡 3) E3 :=
  tangentMap (𝓡 3) (𝓡 3) (ψ.toFun 1)

@[simp] lemma proj_push (ψ : AmbientIsotopy) (p : TangentBundle (𝓡 3) E3) :
    (push ψ p).proj = ψ.toFun 1 p.proj := rfl

/-- The tangent map of the end of two isotopies in succession. -/
lemma push_trans (ψ χ : AmbientIsotopy) : push (ψ.trans χ) = push χ ∘ push ψ :=
  tangentMap_comp ((χ.contDiff_toFun 1).contMDiff.mdifferentiable (by simp))
    ((ψ.contDiff_toFun 1).contMDiff.mdifferentiable (by simp))

/-- Coordinates of space near a point become the identity near the origin after an ambient
isotopy. -/
theorem exists_ambientIsotopy_straighten {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ)
    (hopen : IsOpenEmbedding φ) (hbij : ∀ q, Bijective (fderiv ℝ φ q))
    (hdet : 0 < (fderiv ℝ φ 0).det) :
    ∃ ψ : AmbientIsotopy, ∃ δ : ℝ, 0 < δ ∧ ∀ q : E3, ‖q‖ ≤ δ → ψ.toFun 1 (φ q) = q := by
  set A : E3 →L[ℝ] E3 := fderiv ℝ φ 0 with hA
  obtain ⟨l, hl⟩ := (AmbientIsotopy.isLinearlyReached_of_det_pos hdet).exists_ambientIsotopy
  let α : AmbientIsotopy := (l.trans (AmbientIsotopy.translation (φ 0))).symm
  have hα : ∀ q, α.toFun 1 (φ 0 + A q) = q := fun q => by
    have h : (l.trans (AmbientIsotopy.translation (φ 0))).toFun 1 q = φ 0 + A q := by
      show (AmbientIsotopy.translation (φ 0)).toFun 1 (l.toFun 1 q) = _
      rw [AmbientIsotopy.translation_toFun_one, hl, add_comm]
    rw [← h]
    exact (l.trans (AmbientIsotopy.translation (φ 0))).left_inv 1 q
  -- in the new coordinates the chart is tangent to the identity
  set f : E3 → E3 := α.toFun 1 ∘ φ with hf_def
  have hf : ContDiff ℝ ∞ f := (α.contDiff_toFun 1).comp hφ
  have hf0 : f 0 = 0 := by simpa [f] using hα 0
  have hf1 : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ E3 := by
    have h₁ := ((α.contDiff_toFun 1).differentiable (by simp) (φ 0)).hasFDerivAt
    have h₂ := (hφ.differentiable (by simp) 0).hasFDerivAt
    rw [(h₁.comp 0 h₂).fderiv]
    have h₃ : HasFDerivAt (fun q => α.toFun 1 (φ 0 + A q))
        ((fderiv ℝ (α.toFun 1) (φ 0)).comp A) 0 :=
      HasFDerivAt.comp 0 (by simpa using h₁) (A.hasFDerivAt.const_add (φ 0))
    exact ((h₃.congr_of_eventuallyEq (Eventually.of_forall fun q => (hα q).symm)).unique
      (hasFDerivAt_id (0 : E3)))
  -- a left inverse, smooth on a neighbourhood of the origin
  set g : E3 → E3 := fun x => invFun φ (α.invFun 1 x) with hg_def
  have hgf : ∀ q, g (f q) = q := fun q => by
    show invFun φ (α.invFun 1 (α.toFun 1 (φ q))) = q
    rw [α.left_inv, leftInverse_invFun hopen.injective q]
  have hg : ∀ᶠ x in 𝓝 (0 : E3), ContDiffAt ℝ ∞ g x := by
    have hi : ContDiff ℝ ∞ (α.invFun 1) :=
      α.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h0 : α.invFun 1 0 = φ 0 :=
      (congrArg (α.invFun 1) hf0.symm).trans (α.left_inv 1 (φ 0))
    filter_upwards [hi.continuous.continuousAt.eventually_mem
      (hopen.isOpen_range.mem_nhds ⟨0, h0.symm⟩)] with x ⟨q, hq⟩
    have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) φ q) := by
      rw [mfderiv_eq_fderiv]; exact hbij q
    exact ContDiffAt.comp x (hq ▸ contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_invFun hφ.contMDiff hopen hb)) hi.contDiffAt
  set h : E3 → E3 := fun x => g x - x
  have hh0 : h 0 = 0 := by
    have := hgf 0
    rw [hf0] at this
    simp [h, this]
  have hh1 : fderiv ℝ h 0 = 0 := by
    have hgd := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hfd := (hf.differentiable (by simp) 0).hasFDerivAt
    rw [hf1] at hfd
    have hc : HasFDerivAt (g ∘ f) ((fderiv ℝ g 0).comp (ContinuousLinearMap.id ℝ E3)) 0 :=
      HasFDerivAt.comp 0 (by rwa [hf0]) hfd
    have h' := hc.unique ((hasFDerivAt_id (0 : E3)).congr_of_eventuallyEq
      (Eventually.of_forall hgf))
    rw [ContinuousLinearMap.comp_id] at h'
    rw [show h = fun x => g x - id x from rfl,
      (hgd.fun_sub (hasFDerivAt_id (0 : E3))).fderiv, h']
    exact sub_self _
  -- the bump of the unit scale, and a bound of its derivative
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η : ℝ := 1 / (2 * (2 * C + 1)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, hUs, hUb⟩ : ∃ r > (0 : ℝ), (∀ x ∈ Metric.ball (0 : E3) r, ContDiffAt ℝ ∞ g x) ∧
      ∀ x ∈ Metric.ball (0 : E3) r, ‖fderiv ℝ h x‖ ≤ η := by
    have hhs : ContDiffAt ℝ ∞ h 0 := hg.self_of_nhds.sub contDiffAt_id
    have hb : ∀ᶠ x in 𝓝 (0 : E3), ‖fderiv ℝ h x‖ ≤ η := by
      refine ((hhs.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
        (eventually_le_nhds ?_))
      simpa [hh1] using hη
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and hb)
    exact ⟨r, hr, fun x hx => (hr' x hx).1, fun x hx => (hr' x hx).2⟩
  set δ : ℝ := U / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have hbound : ∀ x : E3, ‖x‖ ≤ 2 * δ → ‖h x‖ ≤ η * (2 * δ) := fun x hx => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h)
      (fun y hy => ((hUs y hy).sub contDiffAt_id).differentiableAt (by simp)) hUb
      (convex_ball (0 : E3) U) (Metric.mem_ball_self hU)
      (show x ∈ Metric.ball (0 : E3) U by simp; linarith)
    simp only [hh0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx hη.le)
  set X : E3 → E3 := fun x => χ (δ⁻¹ • x) • h x with hX_def
  have hzero : ∀ x : E3, 2 * δ ≤ ‖x‖ → χ (δ⁻¹ • x) = 0 := fun x hx => χ.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), le_inv_mul_iff₀ hδ]
    linarith)
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : ‖x‖ < 3 * δ
    · exact ((χ.contDiff.comp (contDiff_const_smul _)).contDiffAt).smul
        ((hUs x (by simp; linarith)).sub contDiffAt_id)
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * δ)) continuous_norm).mem_nhds
        (show 2 * δ < ‖x‖ by linarith [not_lt.1 hx])] with y hy
      simp [X, hzero y (le_of_lt hy)]
  have hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    by_cases hx : ‖x‖ ≤ 2 * δ
    · have hxU : x ∈ Metric.ball (0 : E3) U := by simp; linarith
      have h₁ := ((χ.contDiff (n := 1)).differentiable one_ne_zero (δ⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul δ⁻¹)
      have h₂ := (((hUs x hxU).sub contDiffAt_id).differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ X x = _ from (h₁.fun_smul h₂).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs,
        Function.comp_apply]
      have hchi : |χ (δ⁻¹ • x)| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg' (δ⁻¹ • x)], χ.le_one⟩
      have hd : ‖(fderiv ℝ (χ : E3 → ℝ) (δ⁻¹ • x)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ E3)‖ ≤ C * δ⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hδ.le) fun v => ?_
        simp [norm_smul, abs_of_pos hδ]
      calc |χ (δ⁻¹ • x)| * _ + _ * ‖h x‖ ≤ 1 * η + C * δ⁻¹ * (η * (2 * δ)) := by
            gcongr
            · exact hUb x hxU
            · exact hbound x hx
        _ ≤ 1 / 2 := by rw [hη_def]; field_simp; linarith
    · rw [show fderiv ℝ X x = 0 from ?_, norm_zero]
      · norm_num
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : E3))]
      · simp
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * δ)) continuous_norm).mem_nhds
        (not_le.1 hx)] with y hy
      simp [X, hzero y (le_of_lt hy)]
  obtain ⟨ξ, hξ⟩ := exists_ambientIsotopy_of_small hXs hsmall
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.continuous.tendsto' 0 0 hf0).eventually (Metric.ball_mem_nhds (0 : E3) hδ))
  refine ⟨α.trans ξ, r / 2, half_pos hr, fun q hq => ?_⟩
  have h₁ := hgf q
  have h₂ := hr' q (by simp; linarith)
  show ξ.toFun 1 (f q) = q
  rw [hξ]
  have hone : χ (δ⁻¹ • f q) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ),
      inv_mul_le_iff₀ hδ]
    simpa [χ] using le_of_lt (by simpa using h₂ : ‖f q‖ < δ))
  simp [X, h, hone, h₁]

end Skein.SpaceBracket

end Port
