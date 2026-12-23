/-
The positively ordered tangles over one stated diagram are isotopic.
-/
import Canon.Skein.DiagramClass
import Canon.Lemmas.Skein.DiagramClass.HeightIsotopy

/-!
# The class of a stated diagram is unique

Let `T₁` and `T₂` be stated tangles of an oriented surface which have the stated diagram of one
stated tangle `D` (`Skein.StatedTangle.HasDiagramOf`): they are the images of `D` under two
changes of heights.  If both are positively ordered and any two points of one boundary edge are
comparable in the direction of the boundary, then the convex combinations of the two changes of
heights carry `D` to an isotopy from `T₁` to `T₂`
(`Skein.StatedTangle.isotopicB_of_heightChanges`).

## Main results

* `Skein.StatedTangle.HasDiagramOf.isotopicB`: two positively ordered stated tangles with the
  stated diagram of one stated tangle are isotopic.
* `Skein.StatedTangle.HasDiagramOf.mk_eq_mk`: they have the same class in the stated skein
  module.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- **The positively ordered tangles over one stated diagram are isotopic.**  Let the stated
tangles `T₁` and `T₂` of the oriented surface `S` have the stated diagram of the stated tangle
`D`, and let both be positively ordered.  If any two different boundary points of one boundary
edge are comparable in the direction of the boundary, then `T₁` and `T₂` are isotopic. -/
theorem StatedTangle.HasDiagramOf.isotopicB {o : Manifold.Orientation I S}
    {T₁ T₂ D : StatedSurfaceTangle I S} (h₁ : T₁.HasDiagramOf D) (h₂ : T₂.HasDiagramOf D)
    (hT₁ : T₁.IsPositivelyOrdered o) (hT₂ : T₂.IsPositivelyOrdered o)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v) :
    T₁.IsotopicB T₂ := by
  obtain ⟨f₁, hf₁, hp₁, e₁, s₁⟩ := h₁
  obtain ⟨f₂, hf₂, hp₂, e₂, s₂⟩ := h₂
  exact StatedTangle.isotopicB_of_heightChanges hf₁ hp₁ e₁ s₁ hf₂ hp₂ e₂ s₂ hT₁ hT₂ hcomp

/-- **The class of a stated diagram is unique.**  Two positively ordered stated tangles of the
oriented surface `S` with the stated diagram of one stated tangle have the same class in the
stated skein module, if any two different boundary points of one boundary edge are comparable in
the direction of the boundary. -/
theorem StatedTangle.HasDiagramOf.mk_eq_mk {o : Manifold.Orientation I S}
    {T₁ T₂ D : StatedSurfaceTangle I S} (h₁ : T₁.HasDiagramOf D) (h₂ : T₂.HasDiagramOf D)
    (hT₁ : T₁.IsPositivelyOrdered o) (hT₂ : T₂.IsPositivelyOrdered o)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk o R r T₁ = StatedSkein.mk o R r T₂ := by
  unfold StatedSkein.mk
  rw [Quot.sound (h₁.isotopicB h₂ hT₁ hT₂ hcomp)]

end Skein
