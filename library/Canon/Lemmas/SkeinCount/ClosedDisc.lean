/-
Lemmas only: the closed unit disc as a part of the plane.
-/
import Canon.Lemmas.SkeinCount.DiscMaps
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The closed disc in the plane

`SkeinsOnBranes.Disc.ofBall` is the identity of the closed unit disc, as a map from the plane to the
surface.  It is smooth and preserves orientation, while complex conjugation reverses it.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Filter Topology Metric
open Canon.Models.CayleyDisc EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes.Disc

open Classical in
/-- The closed unit disc of the plane as the surface. -/
def ofBall (z : ℂ) : Surface :=
  if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else middle

theorem val_ofBall {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) : val (ofBall z) = z :=
  congrArg val (dif_pos h)

theorem ofBall_val (p : Surface) : ofBall (val p) = p :=
  val_injective (val_ofBall (mem_closedBall_zero_iff.2 (norm_val_le p)))

theorem contMDiffOn_ofBall : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ofBall (closedBall 0 1) := fun _ hz =>
  contMDiffWithinAt_of_val contDiffAt_id (eventually_nhdsWithin_of_forall fun _ => val_ofBall)
    (val_ofBall hz)

theorem det_ofBall_pos {z : ℂ} (hz : z ∈ interior (closedBall (0 : ℂ) 1)) :
    0 < LinearMap.det ((fderiv ℝ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ofBall z) ∘ ofBall) z : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) :=
  det_chartAt_pos (hasFDerivAt_id z) (by simp) <| by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with y hy using val_ofBall hy

/-- Complex conjugation reverses orientation. -/
theorem det_neg_of_conj {f : ℂ → Surface} (h : ∀ᶠ y in 𝓝 0, val (f y) = conj y) :
    LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f 0) ∘ f) 0 :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) < 0 := by
  have hc : Tendsto Complex.conjCLE (𝓝 0) (𝓝 0) :=
    Complex.conjCLE.continuous.tendsto' 0 0 (map_zero _)
  have h1 := det_chartAt_pos (f := f ∘ Complex.conjCLE) (hasFDerivAt_id (0 : ℂ)) (by simp)
    ((hc.eventually h).mono fun y hy => hy.trans (Complex.conj_conj y))
  have h2 := Complex.conjCLE.comp_right_fderiv (f := toComplex ∘ chartAt (EuclideanHalfSpace 2)
    (f (Complex.conjCLE 0)) ∘ f) (x := 0)
  have h3 := h1.trans_eq (congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h2)
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, map_zero] at h3
  have h4 : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
  rw [h4] at h3
  linarith

end SkeinsOnBranes.Disc
