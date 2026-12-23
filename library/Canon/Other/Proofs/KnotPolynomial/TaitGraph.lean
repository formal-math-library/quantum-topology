import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Checkerboard shadings and Tait graphs

Slot `s` of a crossing stands for the corner between slots `s - 1` and `s`; the region holding
that corner is the face through the slot, a cycle of the map that follows an edge and then turns
anticlockwise. A shading colours the corners so that regions meeting along an edge differ. The
Tait graph has the shaded regions as vertices and joins them at the crossings.
-/

noncomputable section

open scoped Graph

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The region of the diagram that holds the corner just before slot `x`, as the set of the
slots of its corners.

-/
def face (x : Fin D.numCrossings × Fin 4) : Finset (Fin D.numCrossings × Fin 4) :=
  closureUnder (fun y => D.turn (D.edge y)) id x

/-- A checkerboard shading: the regions are shaded or not, and on the two sides of each edge
exactly one is shaded.

-/
structure Shading where
  /-- Whether the corner just before a slot is shaded. -/
  shaded : Fin D.numCrossings × Fin 4 → Bool
  shaded_edge : ∀ x, shaded (D.edge x) = !shaded x
  shaded_turn : ∀ x, shaded (D.turn x) = !shaded x

namespace Shading

variable {D} (s : D.Shading)

/-- A crossing is a positive edge of the Tait graph when its shaded corners are the two regions
that the `A`-smoothing joins, those swept by turning the upper strand anticlockwise.

-/
def IsPositiveEdge (c : Fin D.numCrossings) : Prop := s.shaded (c, 0) = true

lemma shaded_add_two (c : Fin D.numCrossings) (i : Fin 4) :
    s.shaded (c, i + 2) = s.shaded (c, i) := by
  have h₁ := s.shaded_turn (c, i)
  have h₂ := s.shaded_turn (c, i + 1)
  simp only [UnorientedDiagram.turn] at h₁ h₂
  rw [h₁, Bool.not_not, show i + 1 + 1 = i + 2 by omega] at h₂
  exact h₂

lemma exists_shaded (c : Fin D.numCrossings) : ∃ i, s.shaded (c, i) = true := by
  cases h : s.shaded (c, 0)
  · exact ⟨1, by simpa [UnorientedDiagram.turn, h] using s.shaded_turn (c, 0)⟩
  · exact ⟨0, h⟩

lemma eq_or_eq_add_two {c : Fin D.numCrossings} {i j : Fin 4} (hi : s.shaded (c, i) = true)
    (hj : s.shaded (c, j) = true) : j = i ∨ j = i + 2 := by
  by_contra h
  obtain rfl | rfl : j = i + 1 ∨ j = i + 1 + 2 := by omega
  · simpa [UnorientedDiagram.turn, hi, hj] using s.shaded_turn (c, i)
  · rw [s.shaded_add_two] at hj
    simpa [UnorientedDiagram.turn, hi, hj] using s.shaded_turn (c, i)

end Shading

/-- The Tait graph (checkerboard graph) of a shaded diagram: a vertex for each shaded region and,
at each crossing, an edge between the two shaded regions that meet there (a loop if they are one
region). The signs of its edges are given by `Shading.IsPositiveEdge`.

-/
def taitGraph (s : D.Shading) :
    Graph (Finset (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
      (Fin D.numCrossings) where
  vertexSet := {v | (∃ x, s.shaded x = true ∧ v = .inl (D.face x)) ∨ ∃ j, v = .inr j}
  edgeSet := Set.univ
  IsLink c u v := ∃ i, s.shaded (c, i) = true ∧
    u = .inl (D.face (c, i)) ∧ v = .inl (D.face (c, i + 2))
  isLink_symm c _ := ⟨fun u v ⟨i, hi, hu, hv⟩ => ⟨i + 2, (s.shaded_add_two c i).trans hi, hv,
    by rw [hu, show i + 2 + 2 = i by omega]⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro c u v u' v' ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
    obtain rfl | rfl := s.eq_or_eq_add_two hj hi
    · exact .inl rfl
    · exact .inr rfl
  edge_mem_iff_exists_isLink c := iff_of_true (Set.mem_univ c)
    (let ⟨i, hi⟩ := s.exists_shaded c; ⟨_, _, i, hi, rfl, rfl⟩)
  left_mem_of_isLink := fun c _ _ ⟨i, hi, hu, _⟩ => .inl ⟨(c, i), hi, hu⟩

end Canon.UnorientedDiagram
