import Canon.Lemmas.Links3.Proofs.SimplicialComplex.Coning

/-!
# Fans of triangles as cones

The triangles that join a vertex `v` to the members of a list of sides are the triangles of the
official cone over the graph with these sides, if its apex is placed at `v`.

## Main results

* `Published3.Links.Fan.mem_map_simplicialCone_iff_fanTriangles`: the simplices of the cone.
* `Published3.Links.Fan.mem_fanTriangles_iff_mem_map_simplicialCone`: its triangles.
-/

open Finset LowDimensionalTopology.Tower.Bundle

namespace Published3.Links.Fan

variable {V : Type*} [DecidableEq V] {v : V} {S : List (V × V)} {K : PreAbstractSimplicialComplex V}
  (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ e ∈ S, s ⊆ {e.1, e.2})
include hK

/-- **The cone over a graph.** If the sides in `S` generate the complex `K`, the simplices of the
official cone over `K`, with its apex placed at `v`, are `v` and the nonempty subsets of the
triangles of the fan. -/
theorem mem_map_simplicialCone_iff_fanTriangles (t : Finset V) :
    t ∈ (complexCone K).map (fun u => u.getD v) ↔
      t = {v} ∨ t.Nonempty ∧ ∃ σ ∈ fanTriangles v S, t ⊆ σ := by
  have hF : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ σ ∈ {σ | ∃ e ∈ S, σ = {e.1, e.2}}, s ⊆ σ := fun s => by
    simp [hK]
  have himage : ∀ e : V × V, (insertNone {e.1, e.2}).image (fun u => u.getD v) =
      {v, e.1, e.2} := fun e => by
    ext u
    simp [Option.exists, eq_comm]
  have hmem : t ∈ (complexCone K).map (fun u => u.getD v) ↔
      ∃ s ∈ complexCone K, s.image (fun u => u.getD v) = t := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (Coning.mem_simplicialCone_iff hF s).1 hs with rfl | ⟨h0, _, ⟨e, he, rfl⟩, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h0.image _, _, ⟨e, he, rfl⟩, himage e ▸ image_subset_image h⟩
  · rintro (rfl | ⟨h0, _, ⟨e, he, rfl⟩, h⟩)
    · exact ⟨{none}, (Coning.mem_simplicialCone_iff hF _).2 (Or.inl rfl), rfl⟩
    · rw [← himage] at h
      obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 h
      exact ⟨s, (Coning.mem_simplicialCone_iff hF s).2
        (Or.inr ⟨image_nonempty.1 h0, _, ⟨e, he, rfl⟩, hs⟩), rfl⟩

/-- **The triangles of a fan.** If the ends of each side and `v` are three different vertices, the
triangles of the fan are those of the cone. -/
theorem mem_fanTriangles_iff_mem_map_simplicialCone
    (hS : ∀ e ∈ S, v ≠ e.1 ∧ v ≠ e.2 ∧ e.1 ≠ e.2) (t : Finset V) :
    t ∈ fanTriangles v S ↔ t ∈ (complexCone K).map (fun u => u.getD v) ∧ t.card = 3 := by
  rw [mem_map_simplicialCone_iff_fanTriangles hK]
  have hcard : ∀ σ ∈ fanTriangles v S, σ.card = 3 := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hS e he
    exact card_eq_three.2 ⟨v, e.1, e.2, h₁, h₂, h₃, rfl⟩
  constructor
  · exact fun h => ⟨Or.inr ⟨card_pos.1 (by rw [hcard t h]; norm_num), t, h, subset_rfl⟩, hcard t h⟩
  · rintro ⟨rfl | ⟨-, σ, hσ, h⟩, h3⟩
    · simp at h3
    · rwa [eq_of_subset_of_card_le h (by rw [h3, hcard σ hσ])]

end Published3.Links.Fan
