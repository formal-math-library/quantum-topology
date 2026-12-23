/-
Examples of smooth multicurves: round circles in the half-plane and in the punctured half-plane.
-/
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.SurfaceDiagram.RoundCircle

/-!
# Smooth multicurves: round circles

Examples for the notions of `Canon.Surface.SmoothMulticurve` on two surfaces with boundary: the
closed half-plane `EuclideanHalfSpace 2` and the half-plane without the point `(2, 0)`,
`Skein.SurfaceDiagram.PuncturedPlane.surface`.  The curves are the round circles
`Skein.SurfaceDiagram.Circle.circle a` of radius `1` about `(2, a)`.  The geometry is in
`Canon.Lemmas.SurfaceDiagram.RoundCircle`, stated without the notions; this file names them.

## Main results

* `Surface.boundsSmoothDisk_circle`, `Surface.isSmoothSimpleClosedCurve_circle`,
  `Surface.not_isSmoothMulticurve_circle`, `Surface.smoothIsotopic_circle`: in the half-plane
  each round circle bounds a smooth disc, so it is a smooth simple closed curve and not a smooth
  multicurve, and any two of them are smoothly isotopic.
* `Surface.isSmoothSimpleClosedCurve_preimage_circle`,
  `Surface.not_boundsSmoothDisk_preimage_circle`: a round circle is a smooth simple closed curve
  of each open subset of the half-plane that contains it, and it does not bound a smooth disc
  there if the open subset misses its centre.
* `Surface.isSmoothSimpleClosedCurve_core`, `Surface.not_boundsSmoothDisk_core`,
  `Surface.isSmoothMulticurve_core`: in the punctured half-plane the circle about the puncture is
  a smooth multicurve.
* `Surface.mk_empty_ne_mk_core`: its class is not the class of the empty multicurve.
* `Surface.not_smoothIsotopic_core_circle_three`: it is not smoothly isotopic to a round circle
  that does not go round the puncture.
* `Surface.isSmoothSimpleClosedCurve_halfCircle`, `Surface.not_boundsSmoothDisk_halfCircle`,
  `Surface.isSmoothMulticurve_core_union_halfCircle`: the circle of radius `1 / 2` about the
  puncture is a second smooth simple closed curve that does not bound a smooth disc, and the two
  concentric circles together are a smooth multicurve, with two parallel curves.
* `Surface.mk_core_ne_mk_core_union_halfCircle`: its class is not the class of one circle.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

/-! ### The half-plane -/

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- Each round circle `Circle.circle a` of the half-plane bounds a smooth disc. -/
theorem boundsSmoothDisk_circle (a : ℝ) : BoundsSmoothDisk (Circle.circle a) :=
  exists_chart_circle a

/-- Each round circle `Circle.circle a` of the half-plane is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_circle (a : ℝ) : IsSmoothSimpleClosedCurve (Circle.circle a) :=
  exists_param_circle a

/-- A round circle of the half-plane is not a smooth multicurve: it bounds a smooth disc. -/
theorem not_isSmoothMulticurve_circle (a : ℝ) : ¬ IsSmoothMulticurve (Circle.circle a) :=
  (boundsSmoothDisk_circle a).not_isSmoothMulticurve

/-- Any two of the round circles `Circle.circle a` of the half-plane are smoothly isotopic: the
translations along the boundary slide one onto the other. -/
theorem smoothIsotopic_circle (a a' : ℝ) : SmoothIsotopic (Circle.circle a) (Circle.circle a') :=
  exists_isotopy_circle a a'

/-- The round circle of radius `1` about `(1, 0)`, which touches the boundary of the half-plane
at the origin, is not a smooth simple closed curve: it does not lie in the interior. -/
theorem not_isSmoothSimpleClosedCurve_tangent_circle :
    ¬ IsSmoothSimpleClosedCurve
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} := by
  rintro ⟨γ, -, -, -, -, hint, hr⟩
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} := by
    change ((0 : EuclideanSpace ℝ (Fin 2)) 0 - 1) ^ 2 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1
    simp
  rw [← hr] at h0
  obtain ⟨t, ht⟩ := h0
  have h1 := hint t
  rw [ht] at h1
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
    ((isBoundaryPoint_halfSpace_iff _).2 rfl) h1

/-- Two disjoint round circles of the half-plane are not one smooth simple closed curve: their
union is not connected. -/
theorem not_isSmoothSimpleClosedCurve_two_circles :
    ¬ IsSmoothSimpleClosedCurve (Circle.circle 0 ∪ Circle.circle 3) := by
  intro h
  have hp := Circle.loop_one_mem_circle 0
  have hq := Circle.loop_one_mem_circle 3
  have h1 := h.isConnected.isPreconnected.connectedComponentIn
    (Set.mem_union_left (Circle.circle 3) hp)
  rw [Circle.connectedComponentIn_twoCircles hp] at h1
  have h2 : Circle.loop 3 1 ∈ Circle.circle 0 := by
    rw [h1]
    exact Set.mem_union_right _ hq
  exact Set.disjoint_left.1 Circle.disjoint_circle_zero_three h2 hq

end HalfPlane

/-! ### Round circles in an open subset of the half-plane -/

section OpenSubset

variable {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)} {a : ℝ}

/-- The round circle about a point that an open subset of the half-plane misses does not bound a
smooth disc of the open subset. -/
theorem not_boundsSmoothDisk_preimage_circle [T2Space U]
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2)))
    (hU' : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) :
    ¬ BoundsSmoothDisk (Subtype.val ⁻¹' Circle.circle a : Set U) :=
  fun ⟨e, _, _, hball, hC⟩ => not_exists_chart_preimage_circle hU hU' ⟨e, hball, hC⟩

/-- A round circle of the half-plane is a smooth simple closed curve of each open subset of the
half-plane that contains it. -/
theorem isSmoothSimpleClosedCurve_preimage_circle [T2Space U]
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) :
    IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' Circle.circle a : Set U) :=
  exists_param_preimage_circle hU

end OpenSubset

/-! ### The punctured half-plane -/

/-- The round circle about the puncture is a smooth simple closed curve of the punctured
half-plane. -/
theorem isSmoothSimpleClosedCurve_core :
    IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface) :=
  isSmoothSimpleClosedCurve_preimage_circle PuncturedPlane.circle_subset_surface

/-- The round circle about the puncture does not bound a smooth disc in the punctured
half-plane: it is not contractible. -/
theorem not_boundsSmoothDisk_core :
    ¬ BoundsSmoothDisk (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface) :=
  not_boundsSmoothDisk_preimage_circle PuncturedPlane.circle_subset_surface
    PuncturedPlane.apply_one_ne_zero

/-- The round circle about the puncture is a smooth multicurve of the punctured half-plane. -/
theorem isSmoothMulticurve_core :
    IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface) :=
  isSmoothSimpleClosedCurve_core.isSmoothMulticurve not_boundsSmoothDisk_core

/-- In the punctured half-plane the class of the round circle about the puncture is not the
class of the empty multicurve. -/
theorem mk_empty_ne_mk_core (h : IsSmoothMulticurve (∅ : Set PuncturedPlane.surface))
    (h' : IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface)) :
    SmoothMulticurveClass.mk ∅ h ≠ SmoothMulticurveClass.mk _ h' := by
  intro heq
  have h2 := (SmoothMulticurveClass.mk_empty_eq_mk_iff h h').1 heq
  rw [← PuncturedPlane.range_loop] at h2
  exact (Set.range_nonempty _).ne_empty h2

/-- A round circle of the punctured half-plane that does not go round the puncture bounds a
smooth disc. -/
theorem boundsSmoothDisk_preimage_circle_three :
    BoundsSmoothDisk (Subtype.val ⁻¹' Circle.circle 3 : Set PuncturedPlane.surface) :=
  PuncturedPlane.exists_chart_preimage_circle_three

/-- In the punctured half-plane the round circle about the puncture is not smoothly isotopic to
a round circle that does not go round the puncture. -/
theorem not_smoothIsotopic_core_circle_three :
    ¬ SmoothIsotopic (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface)
      (Subtype.val ⁻¹' Circle.circle 3) := fun h =>
  not_boundsSmoothDisk_core (h.symm.boundsSmoothDisk boundsSmoothDisk_preimage_circle_three)

/-! ### Two parallel curves of the punctured half-plane -/

/-- The round circle of radius `1 / 2` about the puncture is a smooth simple closed curve of the
punctured half-plane. -/
theorem isSmoothSimpleClosedCurve_halfCircle :
    IsSmoothSimpleClosedCurve
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  have h := PuncturedPlane.exists_param_round (r := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h
  exact h

/-- The round circle of radius `1 / 2` about the puncture does not bound a smooth disc in the
punctured half-plane: it is not contractible. -/
theorem not_boundsSmoothDisk_halfCircle :
    ¬ BoundsSmoothDisk
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  rintro ⟨e, -, -, hball, hC⟩
  have h := PuncturedPlane.not_exists_chart_round (r := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h
  exact h ⟨e, hball, hC⟩

/-- The round circles of radii `1` and `1 / 2` about the puncture are disjoint. -/
theorem disjoint_core_halfCircle :
    Disjoint (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface)
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1 := hx
  have h2 : (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4 := hx'
  rw [sub_zero] at h1
  linarith

/-- The round circles of radii `1` and `1 / 2` about the puncture together are a smooth
multicurve of the punctured half-plane, with two parallel curves. -/
theorem isSmoothMulticurve_core_union_halfCircle :
    IsSmoothMulticurve ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}) :=
  isSmoothMulticurve_core.union
    (isSmoothSimpleClosedCurve_halfCircle.isSmoothMulticurve not_boundsSmoothDisk_halfCircle)
    disjoint_core_halfCircle

/-- The union of the round circles of radii `1` and `1 / 2` about the puncture is not
connected. -/
theorem not_isConnected_core_union_halfCircle :
    ¬ IsConnected ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}) := by
  intro hconn
  have hd := Set.disjoint_left.1 disjoint_core_halfCircle
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected _ _
      isSmoothSimpleClosedCurve_core.isCompact.isClosed
      isSmoothSimpleClosedCurve_halfCircle.isCompact.isClosed subset_rfl (by
        rw [Set.disjoint_iff_inter_eq_empty.1 disjoint_core_halfCircle, Set.inter_empty])
    with h | h
  · obtain ⟨p, hp⟩ := isSmoothSimpleClosedCurve_halfCircle.nonempty
    exact hd (h (Or.inr hp)) hp
  · obtain ⟨p, hp⟩ := isSmoothSimpleClosedCurve_core.nonempty
    exact hd hp (h (Or.inl hp))

/-- In the punctured half-plane the class of the two concentric circles about the puncture is
not the class of one of them. -/
theorem mk_core_ne_mk_core_union_halfCircle
    (h : IsSmoothMulticurve (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface))
    (h' : IsSmoothMulticurve ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4})) :
    SmoothMulticurveClass.mk _ h ≠ SmoothMulticurveClass.mk _ h' := by
  intro heq
  obtain ⟨φ, hφ⟩ := ((SmoothMulticurveClass.mk_eq_mk_iff h h').1 heq).exists_diffeomorph
  refine not_isConnected_core_union_halfCircle ?_
  rw [← hφ]
  exact isSmoothSimpleClosedCurve_core.isConnected.image _ φ.continuous.continuousOn

end Surface
