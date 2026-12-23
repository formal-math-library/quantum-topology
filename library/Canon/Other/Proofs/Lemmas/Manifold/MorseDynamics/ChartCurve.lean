import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Curves and fields given in a chart

A curve in the target of a chart that follows the reading of a vector field is an integral curve
of that field, and a field with compact support in the target gives a smooth field on the manifold.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)

include he

/-- A chart of the smooth atlas is differentiable in both directions. -/
theorem mdifferentiable_chart : e.MDifferentiable (𝓡 n) (𝓡 n) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

/-- The derivative of the inverse chart undoes that of the chart. -/
theorem mfderiv_symm_differential {x : M} (hx : x ∈ e.source) (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) (𝓡 n) e.symm (e x) (differential (𝓡 n) (𝓡 n) e x v) = v :=
  DFunLike.congr_fun ((mdifferentiable_chart he).symm_comp_deriv hx) v

/-- The derivative of the chart undoes that of the inverse chart. -/
theorem differential_mfderiv_symm {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target)
    (w : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) (𝓡 n) e (e.symm y) (differential (𝓡 n) (𝓡 n) e.symm y w) = w :=
  DFunLike.congr_fun ((mdifferentiable_chart he).comp_symm_deriv hy) w

/-- A curve in the target following the reading of a field gives an integral curve. -/
theorem isMIntegralCurveOn_symm_comp {X : M → EuclideanSpace ℝ (Fin n)}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} (hc : ∀ t ∈ s, c t ∈ e.target)
    (hX : ∀ t ∈ s, differential (𝓡 n) (𝓡 n) e (e.symm (c t)) (X (e.symm (c t))) = W (c t))
    (hd : ∀ t ∈ s, HasDerivWithinAt c (W (c t)) s t) :
    IsMIntegralCurveOn (I := 𝓡 n) (fun t => e.symm (c t)) (fun x => X x) s := by
  intro t ht
  have h :=
    (((mdifferentiable_chart he).symm.mdifferentiableAt
      (hc t ht)).hasMFDerivAt).comp_hasMFDerivWithinAt t
      (hd t ht).hasFDerivWithinAt.hasMFDerivWithinAt
  refine h.congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)
  have h' := mfderiv_symm_differential he (e.map_target (hc t ht)) (X (e.symm (c t)))
  rw [e.right_inv (hc t ht), hX t ht] at h'
  change differential (𝓡 n) (𝓡 n) e.symm (c t) ((id a : ℝ) • W (c t)) = (id a : ℝ) • X
    (e.symm (c t))
  rw [map_smul, h']

open Classical in
omit he in
/-- The field on the manifold read as `w` in the chart, zero outside the chart. -/
def chartPush (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  if x ∈ e.source then differential (𝓡 n) (𝓡 n) e.symm (e x) (w (e x)) else 0

/-- In the chart the pushed field reads as the given one. -/
theorem differential_chartPush (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : M}
    (hx : x ∈ e.source) : differential (𝓡 n) (𝓡 n) e x (chartPush e w x) = w (e x) := by
  rw [chartPush, if_pos hx]
  have h := differential_mfderiv_symm he (e.map_source hx) (w (e x))
  rwa [e.left_inv hx] at h

omit he in
/-- The pushed field vanishes off the image of the support. -/
theorem chartPush_eq_zero {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hw : ∀ y ∉ K, w y = 0) {x : M}
    (hx : x ∉ e.symm '' K) : chartPush e w x = 0 := by
  rw [chartPush]
  split_ifs with h
  · rw [hw (e x) fun h' => hx ⟨e x, h', e.left_inv h⟩]
    exact map_zero (differential (𝓡 n) (𝓡 n) e.symm (e x))
  · rfl

/-- The derivative of a function is that of its reading in the chart. -/
theorem differential_apply_of_eq_comp {f : M → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : M} (hx : x ∈ e.source)
    (hg : DifferentiableAt ℝ g (e x)) (hfg : ∀ y ∈ e.source, f y = g (e y))
    (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) f x v = fderiv ℝ g (e x) (differential (𝓡 n) (𝓡 n) e x v) := by
  have h : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (g ∘ e) x :=
    Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) hfg)
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v = _
  rw [h, mfderiv_comp x hg.mdifferentiableAt ((mdifferentiable_chart he).mdifferentiableAt hx),
    mfderiv_eq_fderiv]
  rfl

/-- A smooth compactly supported field in the target gives a smooth field on the manifold. -/
theorem contMDiff_chartPush [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiff ℝ ∞ w) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K ⊆ e.target)
    (hKc : IsCompact K) (hw0 : ∀ y ∉ K, w y = 0) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, chartPush e w x⟩ : TangentBundle (𝓡 n) M) := by
  intro x
  by_cases hx : x ∈ e.source
  · have hsec : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun y => (⟨y, w y⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n))) := fun y =>
      contMDiffAt_vectorSpace_iff_contDiffAt.2 hw.contDiffAt
    have hT := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin
      (m := ∞) le_rfl e.open_target.uniqueMDiffOn
    have h : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun z =>
        tangentMapWithin (𝓡 n) (𝓡 n) e.symm e.target ⟨e z, w (e z)⟩) e.source :=
      hT.comp (hsec.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
        fun z hz => e.map_source hz
    refine ((h.congr fun z hz => ?_).contMDiffAt (e.open_source.mem_nhds hx))
    change _ = (⟨e.symm (e z), mfderivWithin (𝓡 n) (𝓡 n) e.symm e.target (e z) (w (e z))⟩ :
      TangentBundle (𝓡 n) M)
    rw [mfderivWithin_of_isOpen e.open_target (e.map_source hz), chartPush, if_pos hz]
    exact (congrArg (fun q : M => (⟨q, differential (𝓡 n) (𝓡 n) e.symm (e z) (w (e z))⟩ :
      TangentBundle (𝓡 n) M)) (e.left_inv hz)).symm
  · have hclosed : IsClosed (e.symm '' K) :=
      (hKc.image_of_continuousOn (e.continuousOn_symm.mono hK)).isClosed
    have hxK : x ∉ e.symm '' K := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hK hy))
    refine (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡 n) : M → Type _) x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hclosed.isOpen_compl.mem_nhds hxK) fun z hz => ?_)
    change (⟨z, chartPush e w z⟩ : TangentBundle (𝓡 n) M) = Bundle.zeroSection _ _ z
    rw [chartPush_eq_zero hw0 hz]
    rfl

end Canon.MorseDynamics
