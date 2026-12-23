/-
Smooth multicurves in the twice-punctured half-plane: a multicurve with two curves, and two
curves that differ by a diffeomorphism of the surface and by no isotopy.
-/
import Canon.Lemmas.Surface.SmoothMulticurveExamples
import Canon.Lemmas.SurfaceDiagram.TwoPunctures

/-!
# Smooth multicurves: the twice-punctured half-plane

The surface `Skein.SurfaceDiagram.TwoPunctures.surface` is the half-plane without the points
`(2, 0)` and `(2, 3)`, the centres of the round circles `Circle.circle 0` and `Circle.circle 3`.
The geometry is in `Canon.Lemmas.SurfaceDiagram.TwoPunctures`, stated without the notions of
`Canon.Surface.SmoothMulticurve`; this file names them.

## Main results

* `Surface.TwoPunctures.isSmoothMulticurve_cores`: the two circles together are a smooth
  multicurve.
* `Surface.TwoPunctures.mk_core_zero_ne_mk_cores`: its class is not the class of one circle.
* `Surface.TwoPunctures.exists_diffeomorph_image_core_zero`,
  `Surface.TwoPunctures.not_smoothIsotopic_cores`: a diffeomorphism of the surface carries one
  circle onto the other, and no isotopy of the surface does.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

namespace TwoPunctures

open Skein.SurfaceDiagram.TwoPunctures

/-- The circle about the first puncture is a smooth simple closed curve of the twice-punctured
half-plane. -/
theorem isSmoothSimpleClosedCurve_core_zero :
    IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' Circle.circle 0 : Set surface) :=
  isSmoothSimpleClosedCurve_preimage_circle circle_zero_subset_surface

/-- The circle about the second puncture is a smooth simple closed curve of the twice-punctured
half-plane. -/
theorem isSmoothSimpleClosedCurve_core_three :
    IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' Circle.circle 3 : Set surface) :=
  isSmoothSimpleClosedCurve_preimage_circle circle_three_subset_surface

/-- The circle about the first puncture does not bound a smooth disc in the twice-punctured
half-plane. -/
theorem not_boundsSmoothDisk_core_zero :
    ¬ BoundsSmoothDisk (Subtype.val ⁻¹' Circle.circle 0 : Set surface) :=
  not_boundsSmoothDisk_preimage_circle circle_zero_subset_surface apply_one_ne_zero

/-- The circle about the second puncture does not bound a smooth disc in the twice-punctured
half-plane. -/
theorem not_boundsSmoothDisk_core_three :
    ¬ BoundsSmoothDisk (Subtype.val ⁻¹' Circle.circle 3 : Set surface) :=
  not_boundsSmoothDisk_preimage_circle circle_three_subset_surface apply_one_ne_three

/-- The circles about the two punctures together are a smooth multicurve of the twice-punctured
half-plane, with two curves. -/
theorem isSmoothMulticurve_cores :
    IsSmoothMulticurve (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set surface) := by
  refine ⟨2, ![Subtype.val ⁻¹' Circle.circle 0, Subtype.val ⁻¹' Circle.circle 3], fun i => ?_,
    fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact ⟨isSmoothSimpleClosedCurve_core_zero, not_boundsSmoothDisk_core_zero⟩
    · exact ⟨isSmoothSimpleClosedCurve_core_three, not_boundsSmoothDisk_core_three⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_cores
    · exact disjoint_cores.symm
    · exact absurd rfl hij
  · ext x
    simp only [Set.preimage_union, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The union of the two circles about the punctures is not connected. -/
theorem not_isConnected_cores :
    ¬ IsConnected (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set surface) := by
  intro hconn
  have hcl0 : IsClosed (Subtype.val ⁻¹' Circle.circle 0 : Set surface) :=
    (Circle.isClosed_circle 0).preimage continuous_subtype_val
  have hcl3 : IsClosed (Subtype.val ⁻¹' Circle.circle 3 : Set surface) :=
    (Circle.isClosed_circle 3).preimage continuous_subtype_val
  have h0 : (Subtype.val ⁻¹' Circle.circle 0 : Set surface).Nonempty :=
    isSmoothSimpleClosedCurve_core_zero.nonempty
  have h3 : (Subtype.val ⁻¹' Circle.circle 3 : Set surface).Nonempty :=
    isSmoothSimpleClosedCurve_core_three.nonempty
  have hd := Set.disjoint_left.1 disjoint_cores
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected _ _ hcl0 hcl3
      (by rw [Set.preimage_union]) (by
        rw [Set.disjoint_iff_inter_eq_empty.1 disjoint_cores, Set.inter_empty]) with h | h
  · obtain ⟨p, hp⟩ := h3
    exact hd (h (Or.inr hp)) hp
  · obtain ⟨p, hp⟩ := h0
    exact hd hp (h (Or.inl hp))

/-- The class of the two circles about the punctures is not the class of one of them. -/
theorem mk_core_zero_ne_mk_cores
    (h : IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 0 : Set surface))
    (h' : IsSmoothMulticurve (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set surface)) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' := by
  intro heq
  obtain ⟨φ, hφ⟩ := ((SmoothMulticurveClass.mk_eq_mk_iff h h').1 heq).exists_diffeomorph
  refine not_isConnected_cores ?_
  rw [← hφ]
  exact isSmoothSimpleClosedCurve_core_zero.isConnected.image _ φ.continuous.continuousOn

/-- A diffeomorphism of the twice-punctured half-plane carries the circle about the first
puncture onto the circle about the second. -/
theorem exists_diffeomorph_image_core_zero :
    ∃ φ : surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ surface,
      φ '' (Subtype.val ⁻¹' Circle.circle 0) = Subtype.val ⁻¹' Circle.circle 3 :=
  ⟨reflectDiffeomorph, image_reflectDiffeomorph_core⟩

/-- No isotopy of the twice-punctured half-plane carries the circle about the first puncture
onto the circle about the second: the first circle goes once round the first puncture, the
second does not. -/
theorem not_smoothIsotopic_cores :
    ¬ SmoothIsotopic (Subtype.val ⁻¹' Circle.circle 0 : Set surface)
      (Subtype.val ⁻¹' Circle.circle 3) :=
  not_exists_isotopy_cores

/-- The circles about the two punctures have different classes. -/
theorem mk_core_zero_ne_mk_core_three
    (h : IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 0 : Set surface))
    (h' : IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 3 : Set surface)) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' := fun heq =>
  not_smoothIsotopic_cores ((SmoothMulticurveClass.mk_eq_mk_iff h h').1 heq)

end TwoPunctures

end Surface
