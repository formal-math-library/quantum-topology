import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Round circles in the plane

The circle about the origin of the complex plane as a graph with one loop and no vertex, and the
dilations `z ↦ e^{ta} z` of the plane, taken together over all times `t`, which carry the circles
about the origin onto one another.
-/

open Set
open scoped Manifold ContDiff

namespace ManifoldGraph

open Skein.PlaneMarkedCurve

/-- The circle about the origin of the plane with radius `|r|`, as a graph with a single loop
`t ↦ r e^{2πit}` and no vertex. -/
noncomputable def circleGraph (r : ℝ) (hr : r ≠ 0) : ManifoldGraph 𝓘(ℝ, ℂ) ℂ where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 1
  edge i := i.elim0
  loop _ := circlePath 0 r
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop _ := contMDiff_iff_contDiff.2 (contDiff_circlePath 0 r)
  mfderiv_loop_ne_zero _ t h := by
    rw [mfderiv_eq_fderiv] at h
    refine deriv_circlePath_ne_zero 0 hr t ?_
    change fderiv ℝ (circlePath 0 r) t 1 = 0
    rw [h]
    rfl
  periodic_loop _ := periodic_circlePath 0 r
  edge_end_mem i := i.elim0
  cell_notMem c s _ := by
    rcases c with i | j
    · exact i.elim0
    · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · exact i.elim0
    · rcases c' with i' | j'
      · exact i'.elim0
      · simp only [Sum.elim_inr] at hs hs' h
        exact ⟨congrArg Sum.inr (Subsingleton.elim j j'), injOn_circlePath 0 hr hs hs' h⟩
  valence_ne_two v hv := by simp at hv
  valence_ext v hv := by simp at hv

/-- The points of the circle graph are the points of the circle of radius `|r|` about the
origin. -/
theorem support_circleGraph (r : ℝ) (hr : r ≠ 0) :
    (circleGraph r hr).support = Metric.sphere 0 |r| := by
  rw [← range_circlePath 0 hr]
  ext x
  simp only [support, path, dom, mem_union, mem_iUnion, Sum.exists, Sum.elim_inr, image_univ,
    mem_range]
  constructor
  · rintro (h | ⟨i, -⟩ | ⟨-, t, rfl⟩)
    · exact h.elim
    · exact i.elim0
    · exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact Or.inr (Or.inr ⟨(0 : Fin 1), t, rfl⟩)

end ManifoldGraph

namespace Complex

/-- The dilations `z ↦ e^{ta} z` of the plane, taken together over all times `t`, as a
homeomorphism of `ℝ × ℂ` which keeps the time: an isotopy of the plane from the identity to the
dilation of ratio `e^a`. -/
noncomputable def dilationIsotopy (a : ℝ) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (p.1, Real.exp (p.1 * a) • p.2)
  invFun p := (p.1, Real.exp (-(p.1 * a)) • p.2)
  left_inv p := Prod.ext rfl (by
    change Real.exp (-(p.1 * a)) • Real.exp (p.1 * a) • p.2 = p.2
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul])
  right_inv p := Prod.ext rfl (by
    change Real.exp (p.1 * a) • Real.exp (-(p.1 * a)) • p.2 = p.2
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul])
  continuous_toFun := continuous_fst.prodMk
    ((Real.continuous_exp.comp (continuous_fst.mul continuous_const)).smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((Real.continuous_exp.comp (continuous_fst.mul continuous_const).neg).smul continuous_snd)

/-- The value of the isotopy of dilations. -/
theorem dilationIsotopy_apply (a : ℝ) (p : ℝ × ℂ) :
    dilationIsotopy a p = (p.1, Real.exp (p.1 * a) • p.2) :=
  rfl

/-- The dilation of positive ratio `c` carries the circle of radius `r` about the origin onto the
circle of radius `c * r`. -/
theorem image_smul_sphere_zero {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun z : ℂ => c • z) '' Metric.sphere 0 r = Metric.sphere 0 (c * r) := by
  ext y
  simp only [mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le, hx]
  · intro hy
    refine ⟨c⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, hy, inv_mul_cancel_left₀ hc.ne']

end Complex
