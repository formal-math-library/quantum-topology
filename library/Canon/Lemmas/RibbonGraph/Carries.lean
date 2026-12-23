/-
Maps that carry a ribbon graph onto another one: the points.
-/
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Points of a ribbon graph and maps that carry it onto another one

The points of the image of a figure under a map of space are the images of its points.  A map
that carries a ribbon graph of a manifold onto a ribbon graph of another manifold maps the
points of the first onto the points of the second.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The points of the image of a figure are the images of its points. -/
theorem Figure.image_fst_union_iUnion_range_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C) :
    Prod.fst '' (F.map h).1 ∪ ⋃ w ∈ (F.map h).2, range w.1 =
      h '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) := by
  ext p
  simp only [Figure.map, mem_union, mem_iUnion, mem_image, mem_range, exists_prop]
  constructor
  · rintro (⟨z, ⟨z', hz', rfl⟩, rfl⟩ | ⟨w, ⟨w', hw', rfl⟩, q, rfl⟩)
    · exact ⟨z'.1, Or.inl ⟨z', hz', rfl⟩, rfl⟩
    · exact ⟨w'.1 q, Or.inr ⟨w', hw', q, rfl⟩, rfl⟩
  · rintro ⟨p', (⟨z', hz', rfl⟩ | ⟨w', hw', q, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨z', hz', rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨w', hw', rfl⟩, q, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C]

namespace InManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- A map that carries a ribbon graph onto another one maps the points of the first onto the
points of the second. -/
theorem Carries.image_support {φ : M → M'} {T : InManifold C o} {T' : InManifold C o'}
    (h : T.Carries φ T') : φ '' T.support = T'.support := by
  obtain ⟨hs, hc⟩ := carries_iff.1 h
  rw [T.support_eq_figure, T'.support_eq_figure, hs, hc]
  ext p
  simp only [mem_image, mem_union, mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨p', (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩
  · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩
    · exact ⟨w.1 q, Or.inr ⟨w, hw, q, rfl⟩, rfl⟩

end InManifold

end RibbonGraphB
