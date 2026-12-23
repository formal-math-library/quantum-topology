/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Gluing
import Canon.Lemmas.Triangulation.SurfaceStar

/-!
# The vertex links of a triangulated surface

In a triangulation of a surface without boundary each edge is on two triangles and the triangles
at a vertex are joined across edges, so the link of a vertex on a triangle is a circle.

## Main results

* `TriangulationB.isCircle_link_singleton`: the link of a vertex is a circle.
-/

open Finset PreAbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (T : TriangulationB X)

/-- In a triangulated surface the link of a vertex of a triangle is a circle. -/
theorem isCircle_link_singleton {w : Fin T.numVertices} {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) (hs3 : s.card = 3) (hws : w ∈ s) :
    (T.complex.toPreAbstractSimplicialComplex.link {w}).IsCircle := by
  set L := T.complex.toPreAbstractSimplicialComplex.link {w} with hL
  have hmem : ∀ t, t ∈ L.faces ↔ t.Nonempty ∧ w ∉ t ∧ insert w t ∈ T.faces := fun t => by
    rw [hL, mem_faces_link, disjoint_singleton_right, union_comm, singleton_union]
  have hedge : ∀ v, ({v} : Finset _) ∈ L.faces →
      ∃ a b, a ≠ b ∧ ∀ u, (u ≠ v ∧ ({v, u} : Finset _) ∈ L.faces) ↔ (u = a ∨ u = b) := by
    intro v hv
    obtain ⟨-, hwv, hvf⟩ := (hmem _).1 hv
    obtain ⟨a, b, hab, h⟩ := T.exists_two_cofaces (v := v) (w := w) (by simpa [eq_comm] using hwv)
      (by rwa [pair_comm])
    refine ⟨a, b, hab, fun u => ?_⟩
    rw [← h u, hmem]
    simp only [mem_insert, mem_singleton, not_or] at hwv ⊢
    have he : insert w ({v, u} : Finset (Fin T.numVertices)) = {u, v, w} := by
      ext i
      simp only [mem_insert, mem_singleton]
      tauto
    rw [he]
    constructor
    · rintro ⟨huv, -, ⟨-, hwu⟩, hf⟩
      exact ⟨huv, Ne.symm hwu, hf⟩
    · rintro ⟨huv, huw, hf⟩
      exact ⟨huv, insert_nonempty _ _, ⟨hwv, Ne.symm huw⟩, hf⟩
  -- two vertices other than `w` of one triangle at `w` are neighbours
  have hadj : ∀ {r : Finset (Fin T.numVertices)}, r ∈ T.faces → w ∈ r → ∀ {x y}, x ∈ r → x ≠ w →
      y ∈ r → y ≠ w → ({x, y} : Finset _) ∈ L.faces := by
    intro r hr hwr x y hx hxw hy hyw
    refine (hmem _).2 ⟨insert_nonempty _ _, by simp [Ne.symm hxw, Ne.symm hyw],
      T.down_closed r hr _ ?_ (insert_nonempty _ _)⟩
    simp [insert_subset_iff, hwr, hx, hy]
  refine isCircle_of_two_neighbours (Set.toFinite _) ?_ (fun t ht => ?_) hedge fun a b ha hb => ?_
  · obtain ⟨x, hx, hxw⟩ := exists_mem_ne (s := s) (by omega) w
    exact ⟨_, hadj hs hws hx hxw hx hxw⟩
  · obtain ⟨-, hwt, hf⟩ := (hmem t).1 ht
    have := T.card_le_of_chartedSpace (n := 2) hf
    rw [card_insert_of_notMem hwt] at this
    omega
  -- reachability from `a` does not change from a triangle at `w` to its neighbour
  let F : Finset (Fin T.numVertices) → Prop := fun r => ∃ x ∈ r, x ≠ w ∧
    Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin T.numVertices)) ∈ L.faces) a x
  have hF : ∀ v, v ≠ w → ∀ {r}, r ∈ T.faces → v ∈ r → w ∈ r → (F r ↔
      Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin T.numVertices)) ∈ L.faces) a v) :=
    fun v hv r hr hvr hwr =>
      ⟨fun ⟨x, hx, hxw, hax⟩ => hax.tail (hadj hr hwr hx hxw hvr hv), fun h => ⟨v, hvr, hv, h⟩⟩
  have htri : ∀ v, ({v} : Finset _) ∈ L.faces →
      v ≠ w ∧ ∃ r ∈ T.faces, r.card = 3 ∧ v ∈ r ∧ w ∈ r := by
    intro v hv
    have hvw : v ≠ w := fun h => by simpa [h] using ((hmem _).1 hv).2.1
    obtain ⟨u, _, -, h⟩ := T.exists_two_cofaces hvw (by
      have := ((hmem _).1 hv).2.2
      rwa [pair_comm] at this)
    obtain ⟨huv, huw, hf⟩ := (h u).2 (Or.inl rfl)
    exact ⟨hvw, _, hf, card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩, by simp, by simp⟩
  obtain ⟨haw, r, hr, hr3, har, hwr⟩ := htri a ha
  obtain ⟨hbw, r', hr', hr'3, hbr', hwr'⟩ := htri b hb
  have heq : F r = F r' := T.eq_of_forall_edge_eq w F (fun v hv x y hx _ _ hy _ _ => propext <|
    (hF v hv hx (by simp) (by simp)).trans (hF v hv hy (by simp) (by simp)).symm)
    hr hr3 hwr hr' hr'3 hwr'
  exact (hF b hbw hr' hbr' hwr').1 (heq ▸ ⟨a, har, haw, Relation.ReflTransGen.refl⟩)

end TriangulationB
