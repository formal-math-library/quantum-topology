/-
Charts onto a whole inner product space around the interior points of a manifold.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Charts onto the whole model around interior points

Around an interior point of a smooth manifold with boundary or corners, and inside any given
neighbourhood of it, there is a chart onto a whole inner product space `V` linearly isomorphic
to the model vector space: the preferred chart, restricted to a small open ellipsoid around the
image of the point, followed by the inverse of a smooth compression of `V` onto the ellipsoid.
All points of its domain are interior points.

## Main definitions and statements

* `Manifold.ellipsoidChart L c ha`: the compression `q ↦ c + a • L (q / √(1 + ‖q‖²))` of `V`
  onto an open ellipsoid with centre `c`, as an open partial homeomorphism.
* `Manifold.exists_openPartialHomeomorph_of_isInteriorPoint`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The compression `q ↦ c + a • L (q / √(1 + ‖q‖²))` of the inner product space `V` onto an open
ellipsoid with centre `c` of the normed space `E`, as an open partial homeomorphism defined on
all of `V`. -/
def ellipsoidChart (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) : OpenPartialHomeomorph V E :=
  OpenPartialHomeomorph.univUnitBall.transHomeomorph
    ((L.toHomeomorph.trans (Homeomorph.smulOfNeZero a ha)).trans (Homeomorph.addLeft c))

/-- The formula for the compression. -/
theorem ellipsoidChart_apply (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) (q : V) :
    ellipsoidChart L c ha q = c + a • L (OpenPartialHomeomorph.univUnitBall q) :=
  rfl

/-- The formula for the inverse of the compression. -/
theorem ellipsoidChart_symm_apply (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) (y : E) :
    (ellipsoidChart L c ha).symm y =
      OpenPartialHomeomorph.univUnitBall.symm (L.symm (a⁻¹ • (-c + y))) :=
  rfl

/-- The compression is defined on the whole space. -/
@[simp] theorem ellipsoidChart_source (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) :
    (ellipsoidChart L c ha).source = univ :=
  rfl

/-- The compression sends the origin to the centre of the ellipsoid. -/
theorem ellipsoidChart_zero (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) :
    ellipsoidChart L c ha 0 = c := by
  rw [ellipsoidChart_apply, OpenPartialHomeomorph.univUnitBall_apply_zero, map_zero, smul_zero,
    add_zero]

/-- The ellipsoid lies in the ball of radius `|a| * ‖L‖` about its centre. -/
theorem dist_ellipsoidChart_le (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) (q : V) :
    dist (ellipsoidChart L c ha q) c ≤ |a| * ‖(L : V →L[ℝ] E)‖ := by
  have h1 : ‖(OpenPartialHomeomorph.univUnitBall q : V)‖ ≤ 1 :=
    (mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q))).le
  rw [ellipsoidChart_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  calc ‖L (OpenPartialHomeomorph.univUnitBall q)‖
      = ‖(L : V →L[ℝ] E) (OpenPartialHomeomorph.univUnitBall q)‖ := rfl
    _ ≤ ‖(L : V →L[ℝ] E)‖ * ‖(OpenPartialHomeomorph.univUnitBall q : V)‖ :=
        (L : V →L[ℝ] E).le_opNorm _
    _ ≤ ‖(L : V →L[ℝ] E)‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖(L : V →L[ℝ] E)‖ := mul_one _

/-- The compression is smooth. -/
theorem contDiff_ellipsoidChart (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) :
    ContDiff ℝ ∞ (ellipsoidChart L c ha) :=
  contDiff_const.add
    ((L.contDiff.comp OpenPartialHomeomorph.contDiff_univUnitBall).const_smul a)

/-- The inverse of the compression is smooth on the ellipsoid. -/
theorem contDiffOn_ellipsoidChart_symm (L : V ≃L[ℝ] E) (c : E) {a : ℝ} (ha : a ≠ 0) :
    ContDiffOn ℝ ∞ (ellipsoidChart L c ha).symm (ellipsoidChart L c ha).target := by
  have h1 : ContDiff ℝ ∞ fun y : E => L.symm (a⁻¹ • (-c + y)) :=
    L.symm.contDiff.comp ((contDiff_const.add contDiff_id).const_smul a⁻¹)
  refine OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp h1.contDiffOn ?_
  intro y hy
  exact hy

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Charts onto the whole model around interior points.**  Around an interior point `x` of a
smooth manifold, and inside any neighbourhood `U` of `x`, there is a chart onto the whole of an
inner product space `V` linearly isomorphic to the model vector space which sends `x` to the
origin, is smooth with smooth inverse, and whose domain consists of interior points. -/
theorem exists_openPartialHomeomorph_of_isInteriorPoint (L : V ≃L[ℝ] E) {x : M}
    (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph M V, x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U ∧ e.target = univ ∧
      ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source ∧ ContMDiff 𝓘(ℝ, V) I ∞ e.symm ∧
      ∀ y ∈ e.source, I.IsInteriorPoint y := by
  have hxt : extChartAt I x x ∈ interior (extChartAt I x).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hx
  have hV : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_interior.mem_nhds hxt) hV)
  set c : E := extChartAt I x x with hc
  set a : ℝ := r / (‖(L : V →L[ℝ] E)‖ + 1) with ha_def
  have hLpos : 0 < ‖(L : V →L[ℝ] E)‖ + 1 := by positivity
  have ha : 0 < a := div_pos hr hLpos
  have har : |a| * ‖(L : V →L[ℝ] E)‖ < r := by
    rw [abs_of_pos ha, ha_def, div_mul_eq_mul_div, div_lt_iff₀ hLpos]
    nlinarith [norm_nonneg (L : V →L[ℝ] E)]
  set β : OpenPartialHomeomorph V E := ellipsoidChart L c ha.ne' with hβ
  have hβball : ∀ q, β q ∈ ball c r := fun q =>
    mem_ball.2 ((dist_ellipsoidChart_le L c ha.ne' q).trans_lt har)
  have hβtarget : β.target ⊆ ball c r := fun y hy => by
    rw [← β.right_inv hy]
    exact hβball _
  have hβint : β.target ⊆ interior (extChartAt I x).target := fun y hy =>
    (hball (hβtarget hy)).1
  have hβt : β.target ⊆ (extChartAt I x).target := fun y hy => interior_subset (hβint hy)
  have hβmem : ∀ q, β q ∈ β.target := fun q => β.map_source (mem_univ q)
  let e : OpenPartialHomeomorph M V :=
    { toFun := fun y => β.symm (extChartAt I x y)
      invFun := fun q => (extChartAt I x).symm (β q)
      source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' β.target
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun q _ => ⟨(extChartAt I x).map_target (hβt (hβmem q)), by
        rw [mem_preimage, (extChartAt I x).right_inv (hβt (hβmem q))]
        exact hβmem q⟩
      left_inv' := fun y hy => by
        rw [β.right_inv hy.2, (extChartAt I x).left_inv hy.1]
      right_inv' := fun q _ => by
        rw [(extChartAt I x).right_inv (hβt (hβmem q)), β.left_inv (mem_univ q)]
      open_source := (continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) β.open_target
      open_target := isOpen_univ
      continuousOn_toFun := β.symm.continuousOn.comp
        ((continuousOn_extChartAt x).mono inter_subset_left) fun y hy => hy.2
      continuousOn_invFun := (continuousOn_extChartAt_symm x).comp
        (β.continuousOn.mono (subset_univ _)) fun q _ => hβt (hβmem q) }
  have hes : e.source = (extChartAt I x).source ∩ extChartAt I x ⁻¹' β.target := rfl
  have hxs : x ∈ e.source := by
    refine ⟨mem_extChartAt_source x, ?_⟩
    rw [mem_preimage, ← hc, ← ellipsoidChart_zero L c ha.ne']
    exact hβmem 0
  refine ⟨e, hxs, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change β.symm (extChartAt I x x) = 0
    rw [← hc, ← ellipsoidChart_zero L c ha.ne']
    exact β.left_inv (mem_univ 0)
  · intro y hy
    have h := (hball (hβtarget hy.2)).2
    rwa [mem_preimage, (extChartAt I x).left_inv hy.1] at h
  · have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) e.source :=
      contMDiffOn_extChartAt.mono fun y hy => by
        rw [← extChartAt_source I]
        exact hy.1
    exact (contDiffOn_ellipsoidChart_symm L c ha.ne').contMDiffOn.comp h1 fun y hy => hy.2
  · exact (contMDiffOn_extChartAt_symm x).comp_contMDiff
      (contDiff_ellipsoidChart L c ha.ne').contMDiff fun q => hβt (hβmem q)
  · intro y hy
    have hy1 : y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact hy.1
    exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H x) hy1).2 (hβint hy.2)

end Manifold
