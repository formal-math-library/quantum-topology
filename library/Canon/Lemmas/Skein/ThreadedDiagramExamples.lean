/-
Threaded primitive diagrams of the half-plane and of the punctured half-planes.
-/
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Surface.SmoothPrimitiveExamples

/-!
# Primitive diagrams with integers on their components: examples

Diagrams of the punctured half-plane (one circle about the puncture) and of the twice-punctured
half-plane (the circles about the two punctures), what is not a diagram, and isotopy of these
diagrams.

## Main results

* `Skein.ThreadedDiagram.exists_core`, `Skein.ThreadedDiagram.exists_halfCircle`,
  `Skein.ThreadedDiagram.exists_cores`: the diagrams of the punctured half-planes.
* `Skein.ThreadedDiagram.not_exists_core_union_halfCircle`,
  `Skein.ThreadedDiagram.not_exists_core_union_circle_three`,
  `Skein.ThreadedDiagram.not_exists_circle`, `Skein.ThreadedDiagram.not_exists_tangent_circle`:
  two parallel circles, two circles one of which bounds a disc, a circle that bounds a disc, and
  a circle that touches the boundary are not the curves of a diagram.
* `Skein.ThreadedDiagram.not_isotopic_cores`: the circles about the two punctures give diagrams
  that are not isotopic.
-/

open scoped Manifold ContDiff

namespace Skein.ThreadedDiagram

open Skein.SurfaceDiagram

/-! ### The punctured half-plane -/

/-- The circle about the puncture of the punctured half-plane, with any integer, is a diagram
with one component. -/
theorem exists_core (k : ℕ) :
    ∃ w : ThreadedDiagram PuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = Subtype.val ⁻¹' Circle.circle 0 ∧ ∀ i, w.colour i = k :=
  exists_of_curve Surface.isSmoothSimpleClosedCurve_core Surface.not_boundsSmoothDisk_core k

/-- The circle of radius `1 / 2` about the puncture of the punctured half-plane, with any
integer, is a diagram with one component. -/
theorem exists_halfCircle (k : ℕ) :
    ∃ w : ThreadedDiagram PuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} ∧
        ∀ i, w.colour i = k :=
  exists_of_curve Surface.isSmoothSimpleClosedCurve_halfCircle
    Surface.not_boundsSmoothDisk_halfCircle k

/-- The two concentric circles about the puncture of the punctured half-plane are not the curves
of a diagram: they cobound a smooth annulus. -/
theorem not_exists_core_union_halfCircle :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface, w.curves.carrier =
      (Subtype.val ⁻¹' Circle.circle 0) ∪
        {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  rintro ⟨w, hw⟩
  exact Surface.PuncturedPlane.not_isSmoothPrimitiveDiagram_core_union_halfCircle
    (hw ▸ w.isPrimitive)

/-- A round circle of the punctured half-plane that does not go round the puncture is not the
curve of a diagram: it bounds a smooth disc. -/
theorem not_exists_circle_three :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface,
      w.curves.carrier = Subtype.val ⁻¹' Circle.circle 3 :=
  fun ⟨w, hw⟩ => w.carrier_ne_of_boundsSmoothDisk Surface.boundsSmoothDisk_preimage_circle_three hw

/-- The circle about the puncture of the punctured half-plane together with a round circle that
does not go round the puncture are not the curves of a diagram: the second circle bounds a smooth
disc. -/
theorem not_exists_core_union_circle_three :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface, w.curves.carrier =
      (Subtype.val ⁻¹' Circle.circle 0) ∪ (Subtype.val ⁻¹' Circle.circle 3) := by
  rintro ⟨w, hw⟩
  have h3 := Surface.boundsSmoothDisk_preimage_circle_three
  obtain ⟨i, hi⟩ := h3.isSmoothSimpleClosedCurve.exists_eq_of_subset_iUnion
    (fun i => w.isSmoothSimpleClosedCurve_range i) (fun i j hij => w.disjoint_range hij)
    (hw ▸ Set.subset_union_right : _ ⊆ w.curves.carrier)
  exact w.not_boundsSmoothDisk_range i (hi ▸ h3)

/-! ### The twice-punctured half-plane -/

/-- The circles about the two punctures of the twice-punctured half-plane, with any two
integers, form a diagram with two components. -/
theorem exists_cores (k : Fin 2 → ℕ) :
    ∃ w : ThreadedDiagram TwoPunctures.surface, ∃ h : w.n = 2,
      Set.range (w.curves (Fin.cast h.symm 0)) = Subtype.val ⁻¹' Circle.circle 0 ∧
      Set.range (w.curves (Fin.cast h.symm 1)) = Subtype.val ⁻¹' Circle.circle 3 ∧
      ∀ i, w.colour (Fin.cast h.symm i) = k i := by
  obtain ⟨w, h, hw⟩ := exists_of_family (F := TwoPunctures.surface) (n := 2)
    (c := ![Subtype.val ⁻¹' Circle.circle 0, Subtype.val ⁻¹' Circle.circle 3])
    (fun i => by
      fin_cases i
      · exact ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_zero,
          Surface.TwoPunctures.not_boundsSmoothDisk_core_zero⟩
      · exact ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_three,
          Surface.TwoPunctures.not_boundsSmoothDisk_core_three⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact TwoPunctures.disjoint_cores
      · exact TwoPunctures.disjoint_cores.symm
      · exact absurd rfl hij)
    (fun i j => by
      fin_cases i <;> fin_cases j
      · exact Surface.not_coboundSmoothAnnulus_self _
      · exact Surface.TwoPunctures.not_coboundSmoothAnnulus_cores
      · exact fun h => Surface.TwoPunctures.not_coboundSmoothAnnulus_cores h.symm
      · exact Surface.not_coboundSmoothAnnulus_self _) k
  exact ⟨w, h, (hw 0).1, (hw 1).1, fun i => (hw i).2⟩

/-- Two diagrams of the twice-punctured half-plane whose only curves are the circles about the
first and about the second puncture are not isotopic. -/
theorem not_isotopic_cores {w w' : ThreadedDiagram TwoPunctures.surface}
    (hc : w.curves.carrier = Subtype.val ⁻¹' Circle.circle 0)
    (hc' : w'.curves.carrier = Subtype.val ⁻¹' Circle.circle 3) : ¬ w.IsotopicB w' := fun h =>
  Surface.TwoPunctures.not_smoothIsotopic_cores (hc ▸ hc' ▸ h.smoothIsotopic)

/-! ### The half-plane -/

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A round circle of the half-plane is not the curve of a diagram: it bounds a smooth disc. -/
theorem not_exists_circle (a : ℝ) :
    ¬ ∃ w : ThreadedDiagram (EuclideanHalfSpace 2), w.curves.carrier = Circle.circle a :=
  fun ⟨w, hw⟩ => w.carrier_ne_of_boundsSmoothDisk (Surface.boundsSmoothDisk_circle a) hw

/-- The round circle of radius `1` about `(1, 0)`, which touches the boundary of the half-plane,
is not the curve of a diagram: the curves of a diagram lie in the interior. -/
theorem not_exists_tangent_circle :
    ¬ ∃ w : ThreadedDiagram (EuclideanHalfSpace 2),
      w.curves.carrier = {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} := by
  rintro ⟨w, hw⟩
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈ w.curves.carrier := by
    rw [hw]
    change ((0 : EuclideanSpace ℝ (Fin 2)) 0 - 1) ^ 2 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1
    simp
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h0
  have h1 := w.isInteriorPoint i t
  rw [ht] at h1
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
    ((isBoundaryPoint_halfSpace_iff _).2 rfl) h1

end HalfPlane

end Skein.ThreadedDiagram
