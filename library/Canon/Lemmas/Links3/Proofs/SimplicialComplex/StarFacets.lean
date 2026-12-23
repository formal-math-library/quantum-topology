/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Basic
import Canon.SimplicialComplex.Stellar

/-!
# Starring an edge of a list of facets is stellar subdivision

A finite set `F` of vertex sets describes the complex of their nonempty subsets.  The proof that
the state sum of a closed 4-manifold does not depend on its triangulation stars an edge `uv` at
`w` directly on such a list, by `Canon.Pachner.starFacets`; the official stellar subdivision
`PreAbstractSimplicialComplex.stellarSubdivisionB` works on complexes.  Here the two are shown to
agree for every list of facets, every edge and every vertex `w`, with no condition on them; and
when all facets have the same number of vertices, the new list is exactly the list of the largest
faces of the subdivision.

## Main results

* `Published3.Links.StarFacets.mem_stellarSubdivision_iff`: the faces of the official subdivision
  are the nonempty subsets of the members of `starFacets`.
* `Published3.Links.StarFacets.mem_starFacets_iff`: `starFacets` is read off from the official
  subdivision as the set of its faces of the largest size.
-/

namespace Published3.Links.StarFacets

open Canon.Pachner

variable {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {K : PreAbstractSimplicialComplex V}

/-- If the faces of `K` are the nonempty subsets of the members of `F`, then the faces of the
stellar subdivision of `K` on `{u, v}` with new vertex `w` are the nonempty subsets of the members
of `starFacets F u v w`. -/
theorem mem_stellarSubdivision_iff (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ f ∈ F, s ⊆ f)
    (u v w : V) (s : Finset V) :
    s ∈ (K.stellarSubdivisionB {u, v} w).faces ↔
      s.Nonempty ∧ ∃ f ∈ starFacets F u v w, s ⊆ f := by
  have hpair : ∀ t : Finset V, ({u, v} : Finset V) ⊆ t ↔ u ∈ t ∧ v ∈ t := fun t => by
    simp [Finset.insert_subset_iff]
  -- a face lying in `f` and missing one end of the edge lies in one of the two new facets
  have hcover : ∀ t f : Finset V, f ∈ F → ({u, v} : Finset V) ⊆ f → t.erase w ⊆ f →
      ¬ ({u, v} : Finset V) ⊆ t.erase w → ∃ g ∈ starFacets F u v w, t ⊆ g := by
    intro t f hf huv htf ht
    rw [hpair, not_and_or] at ht
    rcases ht with h | h
    · refine ⟨insert w (f.erase u), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, huv⟩)))
      · rw [Finset.subset_insert_iff]
        exact fun x hx => Finset.mem_erase.2 ⟨fun hxu => h (hxu ▸ hx), htf hx⟩
    · refine ⟨insert w (f.erase v), ?_, ?_⟩
      · exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, huv⟩))
      · rw [Finset.subset_insert_iff]
        exact fun x hx => Finset.mem_erase.2 ⟨fun hxv => h (hxv ▸ hx), htf hx⟩
  -- a nonempty subset of a new facet is a face of the subdivision
  have hnew : ∀ t f : Finset V, ∀ a ∈ ({u, v} : Finset V), f ∈ F → ({u, v} : Finset V) ⊆ f →
      t.Nonempty → t ⊆ insert w (f.erase a) → t ∈ (K.stellarSubdivisionB {u, v} w).faces := by
    intro t f a ha hf huv hne ht
    have hsub : t.erase w ⊆ f.erase a := Finset.subset_insert_iff.1 ht
    have hmiss : ¬ ({u, v} : Finset V) ⊆ t.erase w := fun h =>
      Finset.notMem_erase a f (hsub (h ha))
    by_cases hw : w ∈ t
    · refine Set.mem_union_right _ ⟨hw, hmiss, (hK _).2 ⟨⟨a, Finset.mem_union_right _ ha⟩,
        f, hf, Finset.union_subset (hsub.trans (Finset.erase_subset _ _)) huv⟩⟩
    · rw [Finset.erase_eq_of_notMem hw] at hsub hmiss
      exact Set.mem_union_left _
        ⟨(hK _).2 ⟨hne, f, hf, hsub.trans (Finset.erase_subset _ _)⟩, hmiss⟩
  constructor
  · rintro (⟨hs, huv⟩ | ⟨hw, huv, hs⟩)
    · obtain ⟨hne, f, hf, hsf⟩ := (hK s).1 hs
      refine ⟨hne, ?_⟩
      by_cases h : ({u, v} : Finset V) ⊆ f
      · exact hcover s f hf h ((Finset.erase_subset _ _).trans hsf)
          fun h' => huv (h'.trans (Finset.erase_subset _ _))
      · exact ⟨f, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, h⟩)),
          hsf⟩
    · obtain ⟨-, f, hf, hsf⟩ := (hK _).1 hs
      exact ⟨⟨w, hw⟩, hcover s f hf (Finset.subset_union_right.trans hsf)
        (Finset.subset_union_left.trans hsf) huv⟩
  · rintro ⟨hne, g, hg, hsg⟩
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · obtain ⟨hg, huv⟩ := Finset.mem_filter.1 hg
        exact Set.mem_union_left _ ⟨(hK s).2 ⟨hne, g, hg, hsg⟩, fun h => huv (h.trans hsg)⟩
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
        obtain ⟨hf, huv⟩ := Finset.mem_filter.1 hf
        exact hnew s f u (by simp) hf huv hne hsg
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hf, huv⟩ := Finset.mem_filter.1 hf
      exact hnew s f v (by simp) hf huv hne hsg

/-- For facets with `n` vertices each, `n` positive, and a vertex `w` in none of them, the members
of `starFacets F u v w` are exactly the faces with `n` vertices of the stellar subdivision of the
complex of `F` on `{u, v}` with new vertex `w`. -/
theorem mem_starFacets_iff (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ f ∈ F, s ⊆ f) {n : ℕ}
    (hn : 0 < n) (hF : ∀ f ∈ F, f.card = n) (u v : V) {w : V} (hw : ∀ f ∈ F, w ∉ f)
    (s : Finset V) :
    s ∈ starFacets F u v w ↔ s ∈ (K.stellarSubdivisionB {u, v} w).faces ∧ s.card = n := by
  have hcard : ∀ g ∈ starFacets F u v w, g.card = n := by
    have hnew : ∀ f ∈ F, ∀ a ∈ f, (insert w (f.erase a)).card = n := fun f hf a ha => by
      rw [Finset.card_insert_of_notMem fun h => hw f hf (Finset.mem_of_mem_erase h),
        Finset.card_erase_add_one ha, hF f hf]
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · exact hF g (Finset.mem_filter.1 hg).1
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
        obtain ⟨hf, huv⟩ := Finset.mem_filter.1 hf
        exact hnew f hf u (huv (by simp))
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hf, huv⟩ := Finset.mem_filter.1 hf
      exact hnew f hf v (huv (by simp))
  rw [mem_stellarSubdivision_iff hK]
  constructor
  · exact fun hs => ⟨⟨Finset.card_pos.1 (hcard s hs ▸ hn), s, hs, subset_rfl⟩, hcard s hs⟩
  · rintro ⟨⟨-, g, hg, hsg⟩, hs⟩
    rwa [Finset.eq_of_subset_of_card_le hsg (by rw [hcard g hg, hs])]

end Published3.Links.StarFacets
