/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# The points of a disjoint union of triangulations

A point of the realisation of a disjoint union of triangulations whose coordinates on the
vertices of one summand are those of a point of that summand gives the image of that point.

## Main results

* `TriangulationB.sum_toHomeomorph_of_castAdd`, `TriangulationB.sum_toHomeomorph_of_natAdd`
* `TriangulationB.mem_sum_faces`
-/

universe u

namespace TriangulationB

open AbstractSimplicialComplex

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (T₁ : TriangulationB X)
  (T₂ : TriangulationB Y)

/-- The faces of a disjoint union are the images of the faces of the summands. -/
theorem mem_sum_faces {s : Finset (Fin (T₁.numVertices + T₂.numVertices))} :
    s ∈ (T₁.sum T₂).faces ↔
      (∃ t ∈ T₁.faces, t.image (Fin.castAdd T₂.numVertices) = s) ∨
        ∃ t ∈ T₂.faces, t.image (Fin.natAdd T₁.numVertices) = s := by
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨t, ht, (Finset.map_eq_image (Fin.castAddEmb T₂.numVertices) t).symm⟩
    · exact Or.inr ⟨t, ht, (Finset.map_eq_image (Fin.natAddEmb T₁.numVertices) t).symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨t, ht, Finset.map_eq_image (Fin.castAddEmb T₂.numVertices) t⟩
    · exact Or.inr ⟨t, ht, Finset.map_eq_image (Fin.natAddEmb T₁.numVertices) t⟩

/-- A point with the coordinates of a point of the first summand on the first vertices gives the
image of that point. -/
theorem sum_toHomeomorph_of_castAdd (y : T₁.complex.stdRealization)
    (y' : (T₁.sum T₂).complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.castAdd T₂.numVertices v) = y.1 v) :
    (T₁.sum T₂).toHomeomorph y' = Sum.inl (T₁.toHomeomorph y) := by
  have key : ∀ z : Fin (T₁.numVertices + T₂.numVertices) → ℝ, z ∈ stdSimplex ℝ _ →
      (∀ v, z (Fin.castAdd _ v) = y.1 v) → z = Fin.append y.1 0 := fun z hz hzy => by
    obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
    have h1 : ∑ i, z i = 1 := hz.2
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun v _ => hzy v, hyt.1.2, add_eq_left] at h1
    funext i
    induction i using Fin.addCases with
    | left v => rw [Fin.append_left]; exact hzy v
    | right j =>
      rw [Fin.append_right]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz.1 _).1 h1 j (Finset.mem_univ j)
  obtain ⟨s, -, hys⟩ := Set.mem_iUnion₂.1 y'.2
  have hy : y' = T₁.sumRealizationMap T₂ (Sum.inl y) := Subtype.ext (key y'.1 hys.1 h)
  rw [hy]
  exact T₁.sum_toHomeomorph_inl T₂ y

/-- A point with the coordinates of a point of the second summand on the last vertices gives the
image of that point. -/
theorem sum_toHomeomorph_of_natAdd (y : T₂.complex.stdRealization)
    (y' : (T₁.sum T₂).complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.natAdd T₁.numVertices v) = y.1 v) :
    (T₁.sum T₂).toHomeomorph y' = Sum.inr (T₂.toHomeomorph y) := by
  have key : ∀ z : Fin (T₁.numVertices + T₂.numVertices) → ℝ, z ∈ stdSimplex ℝ _ →
      (∀ v, z (Fin.natAdd _ v) = y.1 v) → z = Fin.append 0 y.1 := fun z hz hzy => by
    obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
    have h1 : ∑ i, z i = 1 := hz.2
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun v _ => hzy v, hyt.1.2, add_eq_right] at h1
    funext i
    induction i using Fin.addCases with
    | left v =>
      rw [Fin.append_left]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz.1 _).1 h1 v (Finset.mem_univ v)
    | right j => rw [Fin.append_right]; exact hzy j
  obtain ⟨s, -, hys⟩ := Set.mem_iUnion₂.1 y'.2
  have hy : y' = T₁.sumRealizationMap T₂ (Sum.inr y) := Subtype.ext (key y'.1 hys.1 h)
  rw [hy]
  exact T₁.sum_toHomeomorph_inr T₂ y

end TriangulationB
