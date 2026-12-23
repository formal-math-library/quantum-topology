/-
The end chart of the half-plane at a boundary point.
-/
import Canon.Lemmas.MixedLemmas.Skein.BoundarySlide
import Canon.Lemmas.MixedLemmas.Skein.ChartFlow

/-!
# The half-plane with one marked point

The half-plane `{x₀ ≥ 0}` with the marked point `(0, b)` has the end chart
`(x₀, x₁) ↦ (x₀, b - x₁)`.

## Main results

* `MixedLemmas.Skein.isEndCharts_edgeChart`: it is an end chart.
* `MixedLemmas.Skein.eq_slideFlow`: a translation in this chart slides the half-plane down.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.HalfPlaneBoundary
  _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- Sliding the half-plane for a given time is smooth. -/
theorem contMDiff_slideFlow_apply (v t : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (slideFlow v t) :=
  (contMDiff_slideFlow v).comp (contMDiff_const.prodMk contMDiff_id)

/-- The coordinates `(x₀, b - x₁)` of the half-plane. -/
def edgeChart (b : ℝ) : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
  (Homeomorph.toOpenPartialHomeomorph
    { toFun := slideFlow (-1) b
      invFun := slideFlow (-1) (-b)
      left_inv := fun x => by rw [← slideFlow_add, neg_add_cancel, slideFlow_zero]
      right_inv := fun x => by rw [← slideFlow_add, add_neg_cancel, slideFlow_zero]
      continuous_toFun := (contMDiff_slideFlow_apply (-1) b).continuous
      continuous_invFun := (contMDiff_slideFlow_apply (-1) (-b)).continuous }).trans flipChart

/-- The point with given coordinates. -/
theorem edgeChart_symm_halfPoint (b x y : ℝ) :
    (edgeChart b).symm (halfPoint x y) = halfPoint x (b - y) := by
  show slideFlow (-1) (-b) (flipChart.symm (halfPoint x y)) = _
  rw [show flipChart.symm (halfPoint x y) = halfPoint x (-y) from
    flipChart_symm_pt (max x 0) y (le_max_right x 0)]
  refine halfPlane_ext ?_ ?_
  · rw [slideFlow_val_zero]
    rfl
  · rw [slideFlow_val_one, halfPoint_val_one, halfPoint_val_one]
    ring

/-- These coordinates are an end chart of the half-plane with the marked point `(0, b)`. -/
theorem isEndCharts_edgeChart (b : ℝ) :
    IsEndCharts _root_.Skein.halfPlaneOrientation {bpt b} fun _ : Fin 1 => edgeChart b where
  isSmoothChart _ := IsSmoothChart.trans
    ⟨(contMDiff_slideFlow_apply (-1) b).contMDiffOn,
      (contMDiff_slideFlow_apply (-1) (-b)).contMDiffOn⟩
    isSmoothChart_flipChart.1 isSmoothChart_flipChart.2
  target_eq _ := eq_univ_of_forall fun z => ⟨mem_univ _, mem_univ _⟩
  disjoint i j h := absurd (Subsingleton.elim i j) h
  range_eq := by
    rw [range_const, edgeChart_symm_halfPoint, sub_zero]
    exact congrArg _ (halfPlane_ext (by simp [bpt_val_zero, halfPoint]) (by rw [bpt_val_one]; rfl))
  source_subset _ := ⟨0, fun _ _ => mem_univ _⟩
  preservesAt _ x _ := by
    have h : slideFlow (-1) b = stretch 1 (-b) := funext fun x => halfPlane_ext
      (by rw [slideFlow_val_zero, stretch_val_zero])
      (by rw [slideFlow_val_one, stretch_val_one, one_mul, mul_neg_one])
    have hs := (isOrientedHalfDisc_stretch one_pos (-b)).2.1 x
    rw [← h] at hs
    exact Manifold.Orientation.PreservesAt.comp (g := flipChart) (preservesAt_neg_flipChart _) hs
      ((isSmoothChart_flipChart.1.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
      ((contMDiff_slideFlow_apply (-1) b).mdifferentiableAt (by simp))

/-- A flow which in this end chart moves the points near the origin with speed one slides the
half-plane down near `(0, b)`. -/
theorem eq_slideFlow {b R : ℝ} {φ : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (h : ∀ (_ : Fin 1) (t x y : ℝ), t ∈ Icc 0 R → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
      φ t ((edgeChart b).symm (halfPoint x y)) = (edgeChart b).symm (halfPoint x (y + t)))
    {t : ℝ} (ht : t ∈ Icc 0 R) {x : EuclideanHalfSpace 2} (h0 : x.1 0 ≤ 2) (h1 : |b - x.1 1| ≤ 2) :
    φ t x = slideFlow (-1) t x := by
  have h2 := h 0 t (x.1 0) (b - x.1 1) ht ⟨x.2, h0⟩ h1
  rw [edgeChart_symm_halfPoint, edgeChart_symm_halfPoint, sub_sub_cancel, halfPoint_eta] at h2
  rw [h2]
  refine halfPlane_ext ?_ ?_
  · rw [slideFlow_val_zero]
    exact max_eq_left x.2
  · rw [slideFlow_val_one, halfPoint_val_one]
    ring

end MixedLemmas.Skein
