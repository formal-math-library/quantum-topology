/-
Local isometries from the upper half-plane to a surface, in the coordinates of the hyperboloid.
-/
import Canon.Lemmas.Teichmuller.HyperboloidCoordinates

/-!
# Local isometries of the upper half-plane

A smooth map from the upper half-plane to a surface pulls a Riemannian metric back to the hyperbolic
metric `(dx² + dy²) / y²` if and only if it pulls it back to the metric of the hyperboloid in the
coordinates of the hyperboloid.  So the developing covers of a surface of curvature `-1` are the
same thing as its coverings by the upper half-plane through local isometries.

* `Teichmuller.inner_mfderiv_eq_iff_metric`: the comparison.
-/

open UpperHalfPlane Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Teichmuller

open Hyperbolic Hyperbolic.HyperboloidCoord

/-- The derivative of the coordinates as a map of manifolds. -/
theorem mfderiv_planeCoord (z : ℍ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCoord z = fderiv ℝ coordFun z := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) planeCoord z :=
    planeCoord.contMDiff.mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡 2) z planeCoord =ᶠ[𝓝 (z : ℂ)] coordFun := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) z] with w hw
    exact congrArg coordFun ((extChartAt 𝓘(ℝ, ℂ) z).right_inv hw)
  simp only [mfld_simps, fderivWithin_univ]
  exact h.fderiv_eq

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S => TangentSpace (𝓡 2) x)} {p : ℍ → S}

omit [IsManifold (𝓡 2) ∞ S] in
/-- A map on the upper half-plane is smooth if it is so in the coordinates of the hyperboloid. -/
theorem contMDiff_comp_planeCoord_symm :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (p ∘ planeCoord.symm) ↔ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p := by
  refine ⟨fun hp => ?_, fun hp => hp.comp planeCoord.symm.contMDiff⟩
  have h := hp.comp planeCoord.contMDiff
  rwa [show (p ∘ planeCoord.symm) ∘ planeCoord = p from
    funext fun w => congrArg p (planeCoord.symm_apply_apply w)] at h

omit [IsManifold (𝓡 2) ∞ S] in
/-- The derivative of a map on the upper half-plane in the coordinates of the hyperboloid. -/
theorem mfderiv_eq_mfderiv_comp_planeCoord_symm (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (z : ℍ)
    (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u =
      mfderiv (𝓡 2) (𝓡 2) (p ∘ planeCoord.symm) (planeCoord z) (fderiv ℝ coordFun z u) := by
  have h := mfderiv_comp z ((contMDiff_comp_planeCoord_symm.2 hp).mdifferentiableAt (by simp))
    (planeCoord.contMDiff.mdifferentiableAt (by simp) (x := z))
  rw [mfderiv_planeCoord, show (p ∘ planeCoord.symm) ∘ planeCoord = p from
    funext fun w => congrArg p (planeCoord.symm_apply_apply w)] at h
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L u) h

/-- The pullbacks of the metric in the two coordinates. -/
theorem inner_mfderiv_comp_planeCoord_symm (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (z : ℍ) (u w : ℂ) :
    g.inner ((p ∘ planeCoord.symm) (planeCoord z))
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ planeCoord.symm) (planeCoord z) (fderiv ℝ coordFun z u))
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ planeCoord.symm) (planeCoord z) (fderiv ℝ coordFun z w)) =
    g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z w) := by
  have hpt : ∀ y : S, y = p z → ∀ a b : EuclideanSpace ℝ (Fin 2),
      g.inner y a b = g.inner (p z) a b := by
    rintro _ rfl a b
    rfl
  rw [mfderiv_eq_mfderiv_comp_planeCoord_symm hp, mfderiv_eq_mfderiv_comp_planeCoord_symm hp]
  exact hpt _ (congrArg p (planeCoord.symm_apply_apply z)) _ _

/-- A map that pulls a metric back to the hyperbolic metric on vectors does so on pairs of
vectors. -/
theorem inner_mfderiv_eq_inner_div (hg : ∀ (z : ℍ) (u : ℂ), g.inner (p z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2)
    (z : ℍ) (u w : ℂ) : g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z w) = ⟪u, w⟫ / z.im ^ 2 := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := g.inner (p z)
  have hB : ∀ u, B (L u) (L u) = ‖u‖ ^ 2 / z.im ^ 2 := hg z
  have hs : B (L w) (L u) = B (L u) (L w) := g.symm _ _ _
  have h := hB (u + w)
  simp only [map_add, add_apply] at h
  rw [hB, hB, hs, norm_add_sq_real] at h
  change B (L u) (L w) = _
  linear_combination h / 2

/-- **Local isometries in the coordinates of the hyperboloid.**  A smooth map from the upper
half-plane pulls a metric back to the hyperbolic metric if and only if in the coordinates of the
hyperboloid it pulls it back to the metric of the hyperboloid. -/
theorem inner_mfderiv_eq_iff_metric (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) :
    (∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2) ↔
    ∀ v a b, g.inner ((p ∘ planeCoord.symm) v) (mfderiv (𝓡 2) (𝓡 2) (p ∘ planeCoord.symm) v a)
      (mfderiv (𝓡 2) (𝓡 2) (p ∘ planeCoord.symm) v b) = metric v a b := by
  refine ⟨fun h v a b => ?_, fun h z u => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z, planeCoord z = v := planeCoord.surjective v
    have hD : Function.Surjective (fderiv ℝ coordFun z) := by
      rw [← mfderiv_planeCoord]
      exact (planeCoord.mfderivToContinuousLinearEquiv (by simp) z).surjective
    obtain ⟨u, rfl⟩ := hD a
    obtain ⟨w, rfl⟩ := hD b
    exact (inner_mfderiv_comp_planeCoord_symm hp z u w).trans
      ((inner_mfderiv_eq_inner_div h z u w).trans (metric_coordFun z u w).symm)
  · rw [← real_inner_self_eq_norm_sq]
    exact (inner_mfderiv_comp_planeCoord_symm hp z u u).symm.trans
      ((h _ _ _).trans (metric_coordFun z u u))

end Teichmuller
