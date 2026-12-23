/-
The integral over the boundary of a normalised kernel, its first point fixed.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.BoundaryKernel.SphereSwap

/-!
# A normalised kernel integrated over second points of the boundary

* `Manifold.BoundaryKernel.integral_boundary_slice_eq`: if `η` is smooth off the diagonal with
  `dη = χ` there, extends continuously to the blow-up of the diagonal near an interior point `x`,
  and its normalised integrals over small spheres of first points about `x` tend to `1`, then its
  integral over second points on the boundary, the first being `x`, is `(-1) ^ (n + 1)` plus the
  integral of `χ` over second points.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N} {x : M}
  {η : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}
  {χ : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}

/-- **A normalised kernel integrated over the second points of the boundary.** -/
theorem integral_boundary_slice_eq (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hη : ∀ z : M × M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hdη : ∀ z : M × M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z)
    {δ : ℝ} (hδ : 0 < δ)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ⊆
      interior (extChartAt (𝓡∂ (n + 1)) x).target)
    {F : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ContinuousOn F {c | c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
      c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
      0 ≤ c.2.1 ∧ c.2.2 ≠ 0})
    (hFη : ∀ c, c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
      c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
      0 < c.2.1 → c.2.2 ≠ 0 →
      F c = (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) η
        (c.1, c.1 + c.2.1 • c.2.2)).compContinuousLinearMap
          (fderiv ℝ (fun c : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ×
            EuclideanSpace ℝ (Fin (n + 1)) => (c.1, c.1 + c.2.1 • c.2.2)) c))
    (hone : Tendsto (fun r : ℝ => frameSign (oM.toFun x) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
              r • (u : EuclideanSpace ℝ (Fin (n + 1)))), x)) η)) (𝓝[>] 0) (𝓝 1)) :
    integral (𝓡 n) oN (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η) =
      (-1 : ℝ) ^ (n + 1) + integral (𝓡∂ (n + 1)) oM
        (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y)) χ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set ι : M → M × M := fun y => (x, y)
  set s := frameSign (oM.toFun x) (fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1))))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
    contMDiff_const.prodMk contMDiff_id
  have hs : s ≠ 0 := fun h => by
    simp [h] at hone
  have hfirst := (hone.const_mul s⁻¹).congr' (Eventually.of_forall fun r =>
    inv_mul_cancel_left₀ hs _)
  rw [mul_one] at hfirst
  have hsecond := (tendsto_integral_sphere_swap hδ hball hη hF hFη hfirst).const_mul s
  rw [show s * ((-1 : ℝ) ^ (n + 1) * s⁻¹) = (-1) ^ (n + 1) by field_simp] at hsecond
  set θ := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η
  have hθ : ∀ y, y ≠ x → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) y θ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y) := fun y hy =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun y' => hι y') (hη _ hy.symm)
  have hdθ : ∀ y, y ≠ x → extDeriv (𝓡∂ (n + 1)) θ y =
      pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι χ y := fun y hy => by
    rw [extDeriv_pullback_apply (Eventually.of_forall fun y' => hι y')
      ((hη (ι y) hy.symm).differentiableWithinAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    ext v
    rw [pullback_apply, pullback_apply, hdη _ hy.symm]
  have hL : Tendsto (fun r : ℝ => s * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (n + 1))) := by
    refine hsecond.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm x).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [c₀, e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl
  rw [show (fun y : N => (x, j y)) = ι ∘ j from rfl,
    pullback_comp (hι.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)),
    integral_boundary_eq_add hb hj hx hθ (hχ.pullback hι) hdθ hL, add_comm]

end Manifold.BoundaryKernel
