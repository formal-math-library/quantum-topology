/-
Maps from the plane to the closed disc.
-/
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# Maps to the closed disc

A map to the closed unit disc is smooth, and preserves orientation, where it is so as a map to the
plane.

## Main results

* `SkeinsOnBranes.Disc.contMDiffWithinAt_of_val`: smoothness.
* `SkeinsOnBranes.Disc.det_chartAt_pos`: orientation.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc EuclideanHalfSpace
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Disc

theorem hasDerivAt_cayley {b : Bool} {w : ℂ} (hw : w ≠ centre b) :
    HasDerivAt (cayley b) (2 * Complex.I * centre b / (centre b - w) ^ 2) w := by
  refine ((((hasDerivAt_id w).const_add (centre b)).const_mul Complex.I).div
    ((hasDerivAt_id w).const_sub (centre b)) ?_).congr_deriv ?_
  · simpa [sub_eq_zero] using hw.symm
  · simp only [id_eq]
    ring

theorem scale_ne_zero (p : Surface) : scale (index p) (val p) ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    (pow_ne_zero 2 (sub_ne_zero.2 (val_ne_centre p).symm)))
      (mul_ne_zero two_ne_zero (centre_ne_zero _))

/-- A map to the disc is smooth within a set where it is so as a map to the plane. -/
theorem contMDiffWithinAt_of_contDiffWithinAt {f : ℂ → Surface} {G : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hG : ContDiffWithinAt ℝ ∞ G D z) (h : ∀ᶠ y in 𝓝[D] z, val (f y) = G y)
    (h0 : val (f z) = G z) : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ f D z := by
  refine contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩
  · refine (Topology.IsInducing.continuousWithinAt_iff
      (show Topology.IsInducing val from Topology.IsInducing.subtypeVal)).2 ?_
    exact hG.continuousWithinAt.congr_of_eventuallyEq h h0
  set b := index (f z) with hb
  have ho : IsOpen {v : ℂ | v ≠ centre b} := isOpen_ne
  have hcay : ContDiffAt ℝ ∞ (cayley b) (G z) :=
    ((DifferentiableOn.contDiffOn (fun v hv =>
      (hasDerivAt_cayley hv).differentiableAt.differentiableWithinAt) ho).restrict_scalars
        ℝ).contDiffAt (ho.mem_nhds (h0 ▸ val_ne_centre (f z)))
  have hE (y : ℂ) (hy : val (f y) = G y) : extChartAt (𝓡∂ 2) (f z) (f y) =
      planeEquiv.symm (cayley b (G y)) := by
    show (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (f z) (f y)) = _
    rw [← hy, ← toComplex_chart, hb, ← chartAt_eq, planeEquiv_symm_apply]
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact (((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff.contDiffAt.comp_contDiffWithinAt
    z (hcay.comp_contDiffWithinAt z hG)).congr_of_eventuallyEq (h.mono fun y hy => hE y hy)
      (hE z h0)).contMDiffWithinAt

/-- A map to the disc is smooth where it is smooth as a map to the plane. -/
theorem contMDiffWithinAt_of_val {f : ℂ → Surface} {G : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ ∞ G z) (h : ∀ᶠ y in 𝓝[D] z, val (f y) = G y) (h0 : val (f z) = G z) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ f D z :=
  contMDiffWithinAt_of_contDiffWithinAt hG.contDiffWithinAt h h0

/-- A map to the disc preserves orientation exactly where it does as a map to the plane. -/
theorem det_chartAt_pos_iff {f : ℂ → Surface} {G : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hG : HasFDerivAt G A z) (h : ∀ᶠ y in 𝓝 z, val (f y) = G y) :
    0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f z) ∘ f) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ↔ 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) := by
  set b := index (f z)
  have he : toComplex ∘ chartAt (EuclideanHalfSpace 2) (f z) ∘ f =ᶠ[𝓝 z] cayley b ∘ G := by
    filter_upwards [h] with y hy
    simp only [Function.comp_apply, chartAt_eq, toComplex_chart, hy, b]
  have hne : G z ≠ centre b := h.self_of_nhds ▸ val_ne_centre (f z)
  rw [he.fderiv_eq, (((hasDerivAt_cayley hne).hasFDerivAt.restrictScalars ℝ).comp z hG).fderiv,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_mul_complex]
  refine mul_pos_iff_of_pos_left (Complex.normSq_pos.2 ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact div_ne_zero (mul_ne_zero (by simp) (centre_ne_zero b)) (pow_ne_zero 2 (sub_ne_zero.2 hne.symm))

/-- A map to the disc preserves orientation where it does as a map to the plane. -/
theorem det_chartAt_pos {f : ℂ → Surface} {G : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hG : HasFDerivAt G A z)
    (hA : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) (h : ∀ᶠ y in 𝓝 z, val (f y) = G y) :
    0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f z) ∘ f) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
  (det_chartAt_pos_iff hG h).2 hA

end SkeinsOnBranes.Disc
