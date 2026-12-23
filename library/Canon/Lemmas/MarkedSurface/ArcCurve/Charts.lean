/-
Planar and half-planar charts of a surface modelled on the Euclidean half-plane.
-/
import Canon.Lemmas.MarkedSurface.Moves.ConeIsotopy
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Charts of a surface with boundary, with values in the plane and in the half-plane

A surface modelled on `EuclideanHalfSpace 2` has a planar chart centred at each interior point
and a half-planar chart centred at each boundary point, in the sense of
`MarkedSurface.PlanarAt` and `MarkedSurface.HalfPlanarAt`.  In a half-planar chart the interior
points lie off the bounding line.

## Main results

* `MarkedSurface.exists_planarChart_of_notMem_boundary`: planar charts at interior points.
* `MarkedSurface.exists_halfPlanarChart_of_mem_boundary`: half-planar charts at boundary points.
* `MarkedSurface.im_pos_of_notMem_boundary`: interior points in a half-planar chart.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace MarkedSurface

/-- The Euclidean half-plane as the closed upper half-plane of `ℂ`: the first coordinate is the
imaginary part. -/
def halfSpaceToHalfPlane : EuclideanHalfSpace 2 ≃ₜ halfPlane where
  toFun x := ⟨(x.1 1 : ℂ) + (x.1 0 : ℂ) * Complex.I, by
    show 0 ≤ ((x.1 1 : ℂ) + (x.1 0 : ℂ) * Complex.I).im
    simpa using x.2⟩
  invFun z := ⟨!₂[(z : ℂ).im, (z : ℂ).re], by
    show 0 ≤ (!₂[(z : ℂ).im, (z : ℂ).re] : EuclideanSpace ℝ (Fin 2)) 0
    simp only [Matrix.cons_val_zero]
    exact z.2⟩
  left_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

/-- The imaginary part of the point of the half-plane of a point of the Euclidean half-plane is
its first coordinate. -/
theorem im_halfSpaceToHalfPlane (x : EuclideanHalfSpace 2) :
    (halfSpaceToHalfPlane x : ℂ).im = x.1 0 := by
  simp [halfSpaceToHalfPlane]

variable {S : Type*} [TopologicalSpace S]

/-- A half-planar chart gives a planar chart, with any centre, at each of its points off the
bounding line. -/
theorem exists_planarChart_of_im_pos (e : OpenPartialHomeomorph S halfPlane) {x : S}
    (hx : x ∈ e.source) (him : 0 < (e x : ℂ).im) :
    ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source ∧ f x = 0 := by
  classical
  have hpos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let ι : OpenPartialHomeomorph halfPlane ℂ :=
    { toFun := fun z => (z : ℂ)
      invFun := fun z => if h : 0 ≤ z.im then ⟨z, h⟩ else ⟨0, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
      source := {z | 0 < (z : ℂ).im}
      target := {z | 0 < z.im}
      map_source' := fun _ h => h
      map_target' := fun z (h : 0 < z.im) => by
        simp only [dif_pos h.le]
        exact h
      left_inv' := fun z (h : 0 < (z : ℂ).im) => by simp only [dif_pos h.le]
      right_inv' := fun z (h : 0 < z.im) => by simp only [dif_pos h.le]
      open_source := hpos.preimage continuous_subtype_val
      open_target := hpos
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hc : Continuous fun z : {z : ℂ | 0 < z.im} =>
            (⟨(z : ℂ), show (0 : ℝ) ≤ (z : ℂ).im from le_of_lt z.2⟩ : halfPlane) :=
          Continuous.subtype_mk continuous_subtype_val _
        refine hc.congr fun z => ?_
        rw [domRestrict_apply, dif_pos (show (0 : ℝ) ≤ (z : ℂ).im from le_of_lt z.2)] }
  refine ⟨(e.trans ι).transHomeomorph (Homeomorph.addRight (-(e x : ℂ))), ⟨hx, him⟩, ?_⟩
  show ((e x : ℂ)) + -(e x : ℂ) = 0
  exact add_neg_cancel _

/-- A point with a planar chart is off the bounding line in every half-planar chart. -/
theorem im_pos_of_planarChart (e : OpenPartialHomeomorph S halfPlane)
    (f : OpenPartialHomeomorph S ℂ) {x : S} (hxe : x ∈ e.source) (hxf : x ∈ f.source) :
    0 < (e x : ℂ).im := by
  refine lt_of_le_of_ne (e x).2 fun h0 => ?_
  refine not_subset_halfPlane_of_isOpen_of_im_eq_zero (isOpen_image_halfPlane_of_charts f e)
    ⟨x, ⟨hxe, hxf⟩, rfl⟩ h0.symm ?_
  rintro _ ⟨y, -, rfl⟩
  exact (e y).2

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- An interior point of a surface has a planar chart centred at it. -/
theorem exists_planarChart_of_notMem_boundary {x : S} (hx : x ∉ (𝓡∂ 2).boundary S) :
    ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source ∧ f x = 0 := by
  refine exists_planarChart_of_im_pos
    ((chartAt (EuclideanHalfSpace 2) x).transHomeomorph halfSpaceToHalfPlane)
    (mem_chart_source _ x) ?_
  have hint : (𝓡∂ 2).IsInteriorPoint x :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have h : extChartAt (𝓡∂ 2) x x ∈ interior (Set.range (𝓡∂ 2)) := hint
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h' : 0 < (chartAt (EuclideanHalfSpace 2) x x).1 0 := h
  exact (im_halfSpaceToHalfPlane _).symm ▸ h'

/-- A boundary point of a surface has a half-planar chart centred at it. -/
theorem exists_halfPlanarChart_of_mem_boundary {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source ∧ (e x : ℂ) = 0 := by
  set e₀ : OpenPartialHomeomorph S halfPlane :=
    (chartAt (EuclideanHalfSpace 2) x).transHomeomorph halfSpaceToHalfPlane with he₀
  have hx₀ : x ∈ e₀.source := mem_chart_source _ x
  have him : (e₀ x : ℂ).im = 0 := by
    by_contra h
    have h0 : 0 < (chartAt (EuclideanHalfSpace 2) x x).1 0 := by
      have h' : 0 < (e₀ x : ℂ).im := lt_of_le_of_ne (e₀ x).2 (Ne.symm h)
      exact (im_halfSpaceToHalfPlane _) ▸ h'
    refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint (x := x)).1 hx ?_
    show extChartAt (𝓡∂ 2) x x ∈ interior (Set.range (𝓡∂ 2))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  have hτ : ∀ z : ℂ, z ∈ halfPlane ↔ Homeomorph.addRight (-(e₀ x : ℂ)) z ∈ halfPlane := fun z => by
    show 0 ≤ z.im ↔ 0 ≤ (z + -(e₀ x : ℂ)).im
    simp [him]
  refine ⟨e₀.transHomeomorph ((Homeomorph.addRight (-(e₀ x : ℂ))).subtype hτ), hx₀, ?_⟩
  show (e₀ x : ℂ) + -(e₀ x : ℂ) = 0
  exact add_neg_cancel _

/-- In a half-planar chart of a surface the interior points are off the bounding line. -/
theorem im_pos_of_notMem_boundary (e : OpenPartialHomeomorph S halfPlane) {x : S}
    (hxe : x ∈ e.source) (hx : x ∉ (𝓡∂ 2).boundary S) : 0 < (e x : ℂ).im := by
  obtain ⟨f, hxf, -⟩ := exists_planarChart_of_notMem_boundary hx
  exact im_pos_of_planarChart e f hxe hxf

end MarkedSurface
