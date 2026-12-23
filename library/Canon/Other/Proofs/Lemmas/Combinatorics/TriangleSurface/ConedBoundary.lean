import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles
import Mathlib.Data.Finset.Option

/-!
# The cone on the boundary of a complex of tetrahedra

Adding one vertex and the tetrahedra from it to the boundary triangles of a three-manifold complex
gives a family in which every triangle of a member lies in exactly two members, and in which the
members at a face with a vertex of the complex are joined through triangles there.

## Main definitions

* `Canon.TriangleSurface.conedBoundary`

## Main results

* `Canon.TriangleSurface.degree_conedBoundary_erase`
* `Canon.TriangleSurface.reflTransGen_tetAdj_conedBoundary`
-/

namespace Canon.TriangleSurface

open Finset Function

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)} {c q : Finset (Option α)}

/-- The members with the cones on the boundary triangles from the vertex `none`. -/
def conedBoundary (Q : Finset (Finset α)) : Finset (Finset (Option α)) :=
  Q.image (·.map Embedding.some) ∪ (boundaryTriangles Q).image (fun u ↦ insertNone u)

theorem mem_conedBoundary : q ∈ conedBoundary Q ↔
    (∃ p ∈ Q, p.map Embedding.some = q) ∨ ∃ u ∈ boundaryTriangles Q, insertNone u = q := by
  simp [conedBoundary]

omit [DecidableEq α] in
theorem subset_map_some_iff {p : Finset α} :
    c ⊆ p.map Embedding.some ↔ none ∉ c ∧ eraseNone c ⊆ p := by
  simp only [subset_iff, Option.forall, mem_map, mem_eraseNone, Embedding.some_apply]
  simp

omit [DecidableEq α] in
theorem subset_insertNone_iff {u : Finset α} : c ⊆ insertNone u ↔ eraseNone c ⊆ u := by
  simp [subset_iff, Option.forall]

/-- The members are tetrahedra. -/
theorem card_of_mem_conedBoundary (hQ : IsThreeManifoldComplex Q) (hq : q ∈ conedBoundary Q) :
    q.card = 4 := by
  obtain ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
  · rw [card_map, hQ.card_eq p hp]
  · rw [card_insertNone, (mem_boundaryTriangles.1 hu).1]

/-- The members at a set are those of the complex, unless it has the new vertex, and the cones at
the rest of it. -/
theorem degree_conedBoundary (Q : Finset (Finset α)) (c : Finset (Option α)) :
    degree (conedBoundary Q) c =
      (if none ∈ c then 0 else degree Q (eraseNone c)) +
        degree (boundaryTriangles Q) (eraseNone c) := by
  rw [degree, conedBoundary, filter_union, card_union_of_disjoint, filter_image, filter_image,
    card_image_of_injective _ (map_injective _),
    card_image_of_injective _ insertNone.injective]
  · simp only [subset_map_some_iff, subset_insertNone_iff, degree]
    split_ifs with h <;> simp [h]
  · refine disjoint_left.2 fun s h h' ↦ ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 h).1
    obtain ⟨u, -, hu⟩ := mem_image.1 (mem_filter.1 h').1
    simpa using congrArg (none ∈ ·) hu

/-- Every triangle of a member lies in exactly two members. -/
theorem degree_conedBoundary_erase (hQ : IsThreeManifoldComplex Q) (hlink : HasVertexLinks Q)
    (hq : q ∈ conedBoundary Q) {w : Option α} (hw : w ∈ q) :
    degree (conedBoundary Q) (q.erase w) = 2 := by
  obtain ⟨hB, hB0⟩ := isSurface_boundaryTriangles hQ hlink
  set c := q.erase w
  have hc : c.card = 3 := by rw [card_erase_of_mem hw, card_of_mem_conedBoundary hQ hq]
  have hcq : c ⊆ q := erase_subset _ _
  rw [degree_conedBoundary]
  by_cases hn : none ∈ c
  · rw [if_pos hn, zero_add]
    obtain ⟨p, -, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
    · exact absurd hn (subset_map_some_iff.1 hcq).1
    have hd : (eraseNone c).card = 2 := by rw [card_eraseNone_of_mem hn, hc]
    have he := mem_edges.2 ⟨hd, u, hu, subset_insertNone_iff.1 hcq⟩
    have hne : degree (boundaryTriangles Q) (eraseNone c) ≠ 1 := fun h ↦
      (eq_empty_iff_forall_notMem.1 hB0) _ (mem_boundary.2 ⟨he, h⟩)
    have hpos : 0 < degree (boundaryTriangles Q) (eraseNone c) :=
      card_pos.2 ⟨u, mem_filter.2 ⟨hu, subset_insertNone_iff.1 hcq⟩⟩
    have := hB.degree_le _ he
    omega
  · rw [if_neg hn]
    have hd : (eraseNone c).card = 3 := by rw [card_eraseNone_of_not_mem hn, hc]
    have hpos : 0 < degree Q (eraseNone c) := by
      obtain ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
      · exact card_pos.2 ⟨p, mem_filter.2 ⟨hp, (subset_map_some_iff.1 hcq).2⟩⟩
      · refine ((mem_boundaryTriangles.1 hu).2.symm ▸ one_pos).trans_le (card_le_card ?_)
        exact fun p hp ↦ mem_filter.2 ⟨(mem_filter.1 hp).1,
          (subset_insertNone_iff.1 hcq).trans (mem_filter.1 hp).2⟩
    have hle := hQ.degree_le _ hd
    have hu : ∀ u ∈ boundaryTriangles Q, eraseNone c ⊆ u → eraseNone c = u := fun u hu h ↦
      eq_of_subset_of_card_le h (by rw [hd, (mem_boundaryTriangles.1 hu).1])
    by_cases h1 : degree Q (eraseNone c) = 1
    · have hone : (boundaryTriangles Q).filter (eraseNone c ⊆ ·) = {eraseNone c} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_boundaryTriangles.2 ⟨hd, h1⟩, subset_rfl⟩,
          fun u h ↦ (hu u (mem_filter.1 h).1 (mem_filter.1 h).2).symm⟩
      rw [h1, degree, hone, card_singleton]
    · have hzero : degree (boundaryTriangles Q) (eraseNone c) = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun u hu' h ↦ h1 ?_)
        rw [hu u hu' h]
        exact (mem_boundaryTriangles.1 hu').2
      omega

/-- The members at a face with a vertex of the complex are joined through triangles there. -/
theorem reflTransGen_tetAdj_conedBoundary (hQ : IsThreeManifoldComplex Q)
    (hlink : HasVertexLinks Q) (hc : (eraseNone c).Nonempty) {q' : Finset (Option α)}
    (hq : q ∈ conedBoundary Q) (hcq : c ⊆ q) (hq' : q' ∈ conedBoundary Q) (hcq' : c ⊆ q') :
    Relation.ReflTransGen (TetAdj (conedBoundary Q) c) q q' := by
  have hcone : ∀ u ∈ boundaryTriangles Q, insertNone u ∈ conedBoundary Q := fun u hu ↦
    mem_conedBoundary.2 (.inr ⟨u, hu, rfl⟩)
  by_cases hn : none ∈ c
  · have main : ∀ q ∈ conedBoundary Q, c ⊆ q →
        ∃ u ∈ boundaryTriangles Q, eraseNone c ⊆ u ∧ insertNone u = q := fun q hq h ↦ by
      obtain ⟨p, -, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
      · exact absurd hn (subset_map_some_iff.1 h).1
      · exact ⟨u, hu, subset_insertNone_iff.1 h, rfl⟩
    obtain ⟨u, hu, hcu, rfl⟩ := main q hq hcq
    obtain ⟨u', hu', hcu', rfl⟩ := main q' hq' hcq'
    have hstep : ∀ a ∈ boundaryTriangles Q, ∀ b ∈ boundaryTriangles Q, ∀ e : Finset α, e.card = 2 →
        eraseNone c ⊆ e → e ⊆ a → e ⊆ b →
        TetAdj (conedBoundary Q) c (insertNone a) (insertNone b) := fun a ha b hb e he hce hea heb ↦
      ⟨hcone a ha, hcone b hb, insertNone e, by rw [card_insertNone, he],
        subset_insertNone_iff.2 hce, insertNone.monotone hea, insertNone.monotone heb⟩
    have h3 := (mem_boundaryTriangles.1 hu).1
    rcases (show (eraseNone c).card = 1 ∨ (eraseNone c).card = 2 ∨ (eraseNone c).card = 3 by
      have := hc.card_pos; have := card_le_card hcu; omega) with h | h | h
    · obtain ⟨v, hv⟩ := card_eq_one.1 h
      refine Relation.ReflTransGen.lift (fun u : Finset α ↦ insertNone u) (fun a b hab ↦ ?_) _ _
        ((isSurface_boundaryTriangles hQ hlink).1.star_connected v u hu (hcu (by simp [hv])) u' hu'
          (hcu' (by simp [hv])))
      obtain ⟨ha, hb, e, he, hve, hea, heb⟩ := hab
      exact hstep a ha b hb e (mem_edges.1 he).1 (hv ▸ singleton_subset_iff.2 hve) hea heb
    · exact .single (hstep u hu u' hu' _ h subset_rfl hcu hcu')
    · rw [← eq_of_subset_of_card_le hcu (by omega),
        eq_of_subset_of_card_le hcu' (by rw [h, (mem_boundaryTriangles.1 hu').1])]
  · have hbase : ∀ p ∈ Q, p.map Embedding.some ∈ conedBoundary Q := fun p hp ↦
      mem_conedBoundary.2 (.inl ⟨p, hp, rfl⟩)
    have hsub : ∀ {p : Finset α}, eraseNone c ⊆ p → c ⊆ p.map Embedding.some := fun h ↦
      subset_map_some_iff.2 ⟨hn, h⟩
    -- a member is joined to one of the complex
    have main : ∀ q ∈ conedBoundary Q, c ⊆ q → ∃ p ∈ Q, eraseNone c ⊆ p ∧
        Relation.ReflTransGen (TetAdj (conedBoundary Q) c) q (p.map Embedding.some) ∧
        Relation.ReflTransGen (TetAdj (conedBoundary Q) c) (p.map Embedding.some) q := by
      intro q hq h
      obtain ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
      · exact ⟨p, hp, (subset_map_some_iff.1 h).2, .refl, .refl⟩
      obtain ⟨hu3, hu1⟩ := mem_boundaryTriangles.1 hu
      obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by
        rw [← degree, hu1]; exact one_pos)
      obtain ⟨hp, hup⟩ := mem_filter.1 hp
      have hcu := subset_insertNone_iff.1 h
      have hu' : (u.map Embedding.some).card = 3 ∧ c ⊆ u.map Embedding.some ∧
          u.map Embedding.some ⊆ p.map Embedding.some ∧ u.map Embedding.some ⊆ insertNone u :=
        ⟨by rw [card_map, hu3], hsub hcu, map_subset_map.2 hup, by simp [subset_iff]⟩
      exact ⟨p, hp, hcu.trans hup,
        .single ⟨hq, hbase p hp, _, hu'.1, hu'.2.1, hu'.2.2.2, hu'.2.2.1⟩,
        .single ⟨hbase p hp, hq, _, hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2⟩⟩
    obtain ⟨p, hp, hcp, h1, -⟩ := main q hq hcq
    obtain ⟨p', hp', hcp', -, h2⟩ := main q' hq' hcq'
    refine h1.trans (Relation.ReflTransGen.trans ?_ h2)
    by_cases hcard : (eraseNone c).card ≤ 2
    · refine Relation.ReflTransGen.lift (fun p : Finset α ↦ p.map Embedding.some)
        (fun a b hab ↦ ?_) _ _ (hQ.star_connected _ hc hcard p hp hcp p' hp' hcp')
      obtain ⟨ha, hb, u, hu, hcu, hua, hub⟩ := hab
      exact ⟨hbase a ha, hbase b hb, u.map Embedding.some, by rw [card_map, hu], hsub hcu,
        map_subset_map.2 hua, map_subset_map.2 hub⟩
    rcases (show (eraseNone c).card = 3 ∨ (eraseNone c).card = 4 by
      have := card_le_card hcp; have := hQ.card_eq p hp; omega) with h | h
    · exact .single ⟨hbase p hp, hbase p' hp', (eraseNone c).map Embedding.some,
        by rw [card_map, h], hsub subset_rfl, map_subset_map.2 hcp, map_subset_map.2 hcp'⟩
    · rw [← eq_of_subset_of_card_le hcp (by rw [h, hQ.card_eq p hp]),
        ← eq_of_subset_of_card_le hcp' (by rw [h, hQ.card_eq p' hp'])]

end Canon.TriangleSurface
