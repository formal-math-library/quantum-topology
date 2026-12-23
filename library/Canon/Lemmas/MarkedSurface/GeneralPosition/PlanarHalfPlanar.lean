import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.MarkedSurface.CurveDiagram

/-!
# A point has no planar chart and half-planar chart at once

A point of a space which a half-planar chart sends to the origin, a point of the bounding line of
the closed upper half-plane, has no planar chart: the change of charts would be a continuous
injective map from an open subset of the plane into the plane whose image lies in the closed
upper half-plane and contains the origin, and by the invariance of domain that image is open.

* `MarkedSurface.not_planarAt_of_halfPlanarAt`: no point has both a planar and a half-planar
  chart.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- An open subset of the plane that contains the origin is not contained in the closed upper
half-plane. -/
theorem not_subset_halfPlane_of_isOpen {W : Set ℂ} (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W) :
    ¬ W ⊆ halfPlane := by
  intro hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  have hz : (⟨0, -(r / 2)⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_mk,
      Real.sqrt_lt' hr]
    nlinarith
  have him : 0 ≤ (⟨0, -(r / 2)⟩ : ℂ).im := hsub (hball hz)
  simp only at him
  linarith

/-- The change of charts between two open partial homeomorphisms of `S` into the plane and into
the closed upper half-plane sends the image of the common domain onto an open subset of the
plane. -/
theorem isOpen_image_halfPlane_of_charts (f : OpenPartialHomeomorph S ℂ)
    (e : OpenPartialHomeomorph S halfPlane) :
    IsOpen ((fun x : S => ((e x : halfPlane) : ℂ)) '' (e.source ∩ f.source)) := by
  have hU : IsOpen (f '' (e.source ∩ f.source)) :=
    f.isOpen_image_of_subset_source (e.open_source.inter f.open_source) inter_subset_right
  have hcont : ContinuousOn (fun z : ℂ => ((e (f.symm z) : halfPlane) : ℂ))
      (f '' (e.source ∩ f.source)) := by
    refine continuous_subtype_val.comp_continuousOn ?_
    refine e.continuousOn.comp (f.continuousOn_symm.mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact f.map_source hx.2
    · rintro _ ⟨x, hx, rfl⟩
      show f.symm (f x) ∈ e.source
      rw [f.left_inv hx.2]
      exact hx.1
  have hinj : InjOn (fun z : ℂ => ((e (f.symm z) : halfPlane) : ℂ))
      (f '' (e.source ∩ f.source)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [f.left_inv hx.2, f.left_inv hy.2] at hxy
    rw [e.injOn hx.1 hy.1 (Subtype.ext hxy)]
  have himage : (fun z : ℂ => ((e (f.symm z) : halfPlane) : ℂ)) '' (f '' (e.source ∩ f.source))
      = (fun x : S => ((e x : halfPlane) : ℂ)) '' (e.source ∩ f.source) := by
    rw [image_image]
    refine image_congr fun x hx => ?_
    simp only [f.left_inv hx.2]
  rw [← himage]
  exact Brouwer.isOpen_image_of_injOn hU hcont hinj

/-- No point has both a planar and a half-planar chart: a point sent to the origin by a chart
into the closed upper half-plane is not in the domain of a chart into the plane. -/
theorem not_planarAt_of_halfPlanarAt {K L : Set S} {p : S} {A B : Set ℂ}
    (h : HalfPlanarAt L p B) : ¬ PlanarAt K p A := by
  rintro ⟨f, hpf, -, -⟩
  obtain ⟨e, hpe, hp0, -⟩ := h
  refine not_subset_halfPlane_of_isOpen (isOpen_image_halfPlane_of_charts f e) ?_ ?_
  · exact ⟨p, ⟨hpe, hpf⟩, hp0⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (e x).2

end MarkedSurface
