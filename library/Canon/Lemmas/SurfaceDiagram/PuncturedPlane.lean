/-
A loop around a puncture: the round circle about a point removed from the half-plane.
-/
import Canon.Lemmas.SurfaceDiagram.Circle

/-!
# A loop around a puncture

The half-plane without the point `(2, 0)` is a surface which is not simply connected.  The round
circle of radius `1` about the puncture is a link diagram on it, and this loop is essential: it
is not homotopic to a constant map, because the radial projection from the puncture retracts the
surface onto it.  In the whole half-plane the same circle is a contractible loop.

## Main definitions and results

* `Skein.SurfaceDiagram.isArcAt_preimage_val`: an arc of a surface is an arc of each open subset.
* `Skein.SurfaceDiagram.PuncturedPlane.surface`: the half-plane without the point `(2, 0)`.
* `Skein.SurfaceDiagram.PuncturedPlane.loop`, `not_nullhomotopic_loop`: the circle about the
  puncture as a map of the circle, which is not homotopic to a constant map.
* `Skein.SurfaceDiagram.PuncturedPlane.core`: the diagram of the circle about the puncture.
* `Skein.SurfaceDiagram.PuncturedPlane.not_isotopic_core_empty`: it is not isotopic to the empty
  diagram.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram

/-! ### Open subsets of a surface -/

section OpenSubset

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Smooth local coordinates of a surface restrict to smooth local coordinates of each of its
open subsets. -/
theorem IsSmoothChart.subtypeRestr {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {e : OpenPartialHomeomorph F H'}
    (he : IsSmoothChart J e) {U : TopologicalSpace.Opens F} (hU : Nonempty U) :
    IsSmoothChart J (e.subtypeRestr hU) := by
  constructor
  · exact he.1.comp contMDiff_subtype_val.contMDiffOn fun x hx => by
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      exact hx
  · intro y hy
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact (he.2.mono (e.subtypeRestr_target_subset hU) y hy).congr
      (fun z hz => e.subtypeRestr_symm_apply hU hz) (e.subtypeRestr_symm_apply hU hy)

/-- An arc of a surface is an arc of each open subset of the surface that contains the point. -/
theorem isArcAt_preimage_val {U : TopologicalSpace.Opens F} {K : Set F} {p : U}
    (h : IsArcAt K p.1) : IsArcAt (Subtype.val ⁻¹' K : Set U) p := by
  obtain ⟨e, he, hp, hp0, hK⟩ := isArcAt_iff.1 h
  refine isArcAt_iff.2 ⟨e.subtypeRestr ⟨p⟩, he.subtypeRestr ⟨p⟩, ?_, hp0, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hp
  · rw [OpenPartialHomeomorph.subtypeRestr_source] at hq
    exact hK q.1 hq

end OpenSubset

namespace PuncturedPlane

/-- The half-plane is a Hausdorff space. -/
theorem t2Space_halfSpace : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The point `(2, 0)` of the half-plane, the centre of the circle `Circle.circle 0`. -/
def centre : EuclideanHalfSpace 2 :=
  ⟨!₂[2, 0], by simp⟩

/-- The half-plane without the point `(2, 0)`, an open subset of the half-plane and so a surface
with boundary. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{z | z ≠ centre}, haveI := t2Space_halfSpace; isOpen_ne⟩

/-- The punctured half-plane is a Hausdorff space. -/
instance : T2Space surface :=
  haveI := t2Space_halfSpace
  inferInstance

/-- A point of the half-plane lies in the punctured half-plane when it is not the centre. -/
theorem mem_surface_iff {z : EuclideanHalfSpace 2} : z ∈ surface ↔ z ≠ centre :=
  Iff.rfl

/-- The circle about the puncture misses the puncture. -/
theorem circle_subset_surface : Circle.circle 0 ⊆ (surface : Set (EuclideanHalfSpace 2)) := by
  rintro z hz rfl
  have h := Circle.mem_circle_iff.1 hz
  simp [centre] at h

/-- The parametrisation of the circle about the puncture by the unit complex numbers, as a loop
of the punctured half-plane. -/
def loop : C(Circle, surface) where
  toFun z := ⟨Circle.loop 0 z, circle_subset_surface (by
    rw [← Circle.range_loop]
    exact mem_range_self z)⟩
  continuous_toFun := (Circle.loop 0).continuous.subtype_mk _

/-- The loop about the puncture, read in the half-plane, is the parametrised circle. -/
theorem loop_apply_val (z : Circle) : (loop z).1 = Circle.loop 0 z :=
  rfl

/-- The loop about the puncture is an embedding of the circle. -/
theorem isEmbedding_loop : Topology.IsEmbedding loop :=
  (loop.continuous.isClosedEmbedding fun _ _ h =>
    Circle.loop_injective 0 (congrArg Subtype.val h)).isEmbedding

/-- The loop about the puncture covers exactly the circle. -/
theorem range_loop : range loop = Subtype.val ⁻¹' Circle.circle 0 := by
  ext x
  rw [mem_preimage, ← Circle.range_loop]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

/-- The complex number that points from the puncture to a point of the punctured half-plane. -/
def direction : C(surface, {w : ℂ // w ≠ 0}) where
  toFun x := ⟨⟨x.1.1 0 - 2, x.1.1 1⟩, fun h => x.2 (by
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h0 h1
    apply Subtype.ext
    ext i
    fin_cases i
    · show x.1.1 0 = 2
      linarith
    · exact h1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun x : surface => x.1.1 0 - 2 := by fun_prop
    have h1 : Continuous fun x : surface => x.1.1 1 := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1) :)

/-- The radial projection from the puncture is a retraction of the punctured half-plane onto the
loop about the puncture. -/
theorem ofNonzero_direction_loop (z : Circle) : Circle.ofNonzero (direction (loop z)) = z := by
  have h : direction (loop z) = Circle.toNonzero z := by
    apply Subtype.ext
    apply Complex.ext
    · show (Circle.loop 0 z).1 0 - 2 = (z : ℂ).re
      rw [Circle.loop_apply_val]
      simp
    · show (Circle.loop 0 z).1 1 = (z : ℂ).im
      rw [Circle.loop_apply_val]
      simp
  rw [h, Circle.ofNonzero_toNonzero]

/-- The loop about the puncture is essential: it is not homotopic to a constant map in the
punctured half-plane. -/
theorem not_nullhomotopic_loop : ¬ loop.Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id loop (Circle.ofNonzero.comp direction)
    ofNonzero_direction_loop

/-- The circle about the puncture is compact in the punctured half-plane. -/
theorem isCompact_preimage_circle :
    IsCompact (Subtype.val ⁻¹' Circle.circle 0 : Set surface) := by
  rw [← range_loop]
  exact isCompact_range loop.continuous

/-- The diagram of the circle about the puncture, on the punctured half-plane without marked
points. -/
def core : SurfaceDiagram (∅ : Set surface) :=
  ofArcs ∅ (Subtype.val ⁻¹' Circle.circle 0) isCompact_preimage_circle fun _ hp =>
    isArcAt_preimage_val (Circle.isArcAt_circle hp)

/-- The curve of the diagram about the puncture is the round circle of radius `1` about the
puncture. -/
theorem core_carrier : core.carrier = Subtype.val ⁻¹' Circle.circle 0 :=
  rfl

/-- The diagram about the puncture has no crossing. -/
theorem crossings_core : core.crossings = ∅ :=
  crossings_ofArcs _ _ _ _

/-- The circle about the puncture is not isotopic to a diagram without curves. -/
theorem not_isotopic_core_empty (D : SurfaceDiagram (∅ : Set surface)) (hD : D.carrier = ∅) :
    ¬ core.IsotopicB D := by
  rintro ⟨Φ, -, -, -, him, -⟩
  rw [hD, image_eq_empty, core_carrier, ← range_loop] at him
  exact (range_nonempty loop).ne_empty him

end PuncturedPlane

end Skein.SurfaceDiagram
