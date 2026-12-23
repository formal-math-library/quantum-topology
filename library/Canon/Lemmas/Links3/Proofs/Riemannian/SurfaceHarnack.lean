/-
The Harnack quantity of a surface in the proofs about Ricci flow.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.LaplaceBeltrami
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Evolution
import Canon.Published3.Riemannian.SurfaceHarnack

/-!
# The Harnack quantity of a surface

The proofs about Ricci flow write `Δ log R + R` in index notation.  Where the scalar curvature `R`
is not zero this is the official quantity.

## Main results

* `Published3.Links.SurfaceHarnack.harnackQuantity_eq`: a metric in coordinates.
* `Published3.Links.SurfaceHarnack.surfaceHarnack_eq`: a surface.
-/

open scoped Manifold ContDiff Topology
open Bundle Riemannian

namespace Published3.Links.SurfaceHarnack

/-- **In coordinates** the two Harnack quantities are equal where the scalar curvature is not
zero. -/
theorem harnackQuantity_eq {g : Coord.Space 2 → Coord.Space 2 →L[ℝ] Coord.Space 2 →L[ℝ] ℝ}
    {U : Set (Coord.Space 2)} (hg : IsMetricOn g U) {y : Coord.Space 2} (hy : y ∈ U)
    (h : Published3.Riemannian.scalarCurvature g y ≠ 0) :
    Coord.harnackQuantity g y = Published3.Riemannian.surfaceHarnack g y := by
  have hU := hg.isOpen.mem_nhds hy
  have hs : Coord.scal g =ᶠ[𝓝 y] Published3.Riemannian.scalarCurvature g :=
    Filter.eventually_of_mem hU fun z hz => Coordinates.scal_eq hg hz
  have hl : Real.log ∘ Coord.scal g =ᶠ[𝓝 y]
      fun z => Real.log (Published3.Riemannian.scalarCurvature g z) := hs.fun_comp Real.log
  have hd : ContDiffAt ℝ ∞ (Real.log ∘ Coord.scal g) y :=
    ((Coord.contDiffOn_scal hg).contDiffAt hU).log (hs.eq_of_nhds ▸ h)
  rw [Coord.harnackQuantity, Coordinates.lap_eq g
    ((hd.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)), hs.eq_of_nhds]
  simp only [Published3.Riemannian.surfaceHarnack, Published3.Riemannian.laplacian,
    Published3.Riemannian.hessian, hl.fderiv_eq, hl.fderiv.fderiv_eq]

/-- **On a surface** the two Harnack quantities are equal where the scalar curvature is not zero. -/
theorem surfaceHarnack_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)) {x : M}
    (h : Published3.Riemannian.scalarCurvatureAt g x ≠ 0) :
    Global.surfaceHarnack g x = Published3.Riemannian.surfaceHarnackAt g x := by
  have hs : Global.scal g = Published3.Riemannian.scalarCurvatureAt g :=
    funext fun z => scal_eq_scalarCurvatureAt g z
  have hd : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 (Real.log ∘ Global.scal g) x :=
    ((Real.contDiffAt_log.2 (hs ▸ h)).contMDiffAt.comp x (Global.contMDiff_scal g x)).of_le
      (by norm_cast)
  rw [Global.surfaceHarnack, LaplaceBeltrami.lap_eq g hd, hs]
  rfl

end Published3.Links.SurfaceHarnack
