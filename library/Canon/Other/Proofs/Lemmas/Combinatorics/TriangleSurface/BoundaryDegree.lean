import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Two boundary edges at a boundary vertex of a surface

Round a vertex of a surface the triangles are joined through the edges there, so there are at most
one more edge than triangles, and two boundary edges at a boundary vertex.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- A vertex of the boundary of a surface lies on exactly two boundary edges. -/
theorem IsSurface.card_boundary_eq_two (hT : IsSurface T) {v : α}
    (hv : v ∈ vertices (boundary T)) : ((boundary T).filter (v ∈ ·)).card = 2 := by
  classical
  set St := T.filter (v ∈ ·) with hSt
  set Ed := (edges T).filter (v ∈ ·) with hEd
  -- the link of the vertex
  set Z := St.image (·.erase v)
  have hZ2 : ∀ e ∈ Z, e.card = 2 := fun e he => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    rw [card_erase_of_mem (mem_filter.1 ht).2, hT.card_eq t (mem_filter.1 ht).1]
  have hvert : vertices Z = Ed.biUnion (·.erase v) := by
    ext w
    simp only [mem_vertices, Z, mem_image, mem_biUnion, hEd, hSt, mem_filter]
    constructor
    · rintro ⟨_, ⟨t, ⟨ht, hvt⟩, rfl⟩, hw⟩
      obtain ⟨hwv, hwt⟩ := mem_erase.1 hw
      exact ⟨{v, w}, ⟨mem_edges.2
        ⟨card_pair hwv.symm, t, ht, by simp [insert_subset_iff, hvt, hwt]⟩,
        by simp⟩, by simp [hwv]⟩
    · rintro ⟨e, ⟨he, hve⟩, hw⟩
      obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
      exact ⟨t.erase v, ⟨t, ⟨ht, het hve⟩, rfl⟩, erase_subset_erase v het hw⟩
  have hEdcard : (vertices Z).card = Ed.card := by
    rw [hvert, card_biUnion]
    · refine (sum_congr rfl fun e he => ?_).trans (card_eq_sum_ones Ed).symm
      rw [card_erase_of_mem (mem_filter.1 he).2, (mem_edges.1 (mem_filter.1 he).1).1]
    · intro e he f hf hne
      rw [Function.onFun, disjoint_left]
      intro w hwe hwf
      obtain ⟨hwv, hwe⟩ := mem_erase.1 hwe
      obtain ⟨-, hwf⟩ := mem_erase.1 hwf
      refine hne ?_
      have key : ∀ g ∈ Ed, w ∈ g → g = {v, w} := fun g hg hwg =>
        (eq_of_subset_of_card_le (by simp [insert_subset_iff, (mem_filter.1 hg).2, hwg])
          (by rw [(mem_edges.1 (mem_filter.1 hg).1).1, card_pair hwv.symm])).symm
      rw [key e he hwe, key f hf hwf]
  have hZcard : Z.card = St.card := card_image_of_injOn fun s hs t ht h => by
    rw [← insert_erase (mem_filter.1 hs).2, ← insert_erase (mem_filter.1 ht).2]
    exact congrArg (insert v) h
  obtain ⟨e₀, he₀, hve₀⟩ := mem_vertices.1 hv
  obtain ⟨t₀, ht₀, het₀⟩ := (mem_edges.1 (boundary_subset_edges he₀)).2
  obtain ⟨w₀, hw₀⟩ := card_pos.1
    (by rw [card_erase_of_mem (het₀ hve₀), hT.card_eq t₀ ht₀]; norm_num :
      0 < (t₀.erase v).card)
  have hjoin : ∀ t, Relation.ReflTransGen (Adj T (v ∈ ·)) t₀ t → v ∈ t → t ∈ T →
      ∀ w ∈ t.erase v, Relation.ReflTransGen (EdgeLinked Z) w₀ w := by
    intro t hjt
    induction hjt with
    | refl =>
      intro hvt ht w hw
      exact Relation.ReflTransGen.single
        ⟨t₀.erase v, mem_image.2 ⟨t₀, mem_filter.2 ⟨ht, hvt⟩, rfl⟩, hw₀, hw⟩
    | @tail a b _ hab ih =>
      intro hvb hb w hw
      obtain ⟨ha, -, e, he, hve, hea, heb⟩ := hab
      obtain ⟨u, hu⟩ := card_pos.1
        (by rw [card_erase_of_mem hve, (mem_edges.1 he).1]; norm_num : 0 < (e.erase v).card)
      exact (ih (hea hve) ha u (erase_subset_erase v hea hu)).tail
        ⟨b.erase v, mem_image.2 ⟨b, mem_filter.2 ⟨hb, hvb⟩, rfl⟩, erase_subset_erase v heb hu, hw⟩
  have hle := card_vertices_le_card_add_one hZ2 (v := w₀) fun w hw => by
    obtain ⟨_, he, hwe⟩ := mem_vertices.1 hw
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    obtain ⟨ht, hvt⟩ := mem_filter.1 ht
    exact hjoin t (hT.star_connected v t₀ ht₀ (het₀ hve₀) t ht hvt) hvt ht w hwe
  rw [hEdcard, hZcard] at hle
  -- each triangle there has two edges there
  have hdeg : ∑ e ∈ Ed, degree T e = 2 * St.card := by
    simp only [degree, card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const, hSt, sum_filter]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_boole, Nat.cast_id]
    split_ifs with hvt
    · rw [← card_pairs_at (hT.card_eq t ht) hvt]
      congr 1
      ext e
      simp only [hEd, mem_filter, mem_powersetCard, mem_edges]
      exact ⟨fun h => ⟨⟨h.2, h.1.1.1⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.2, t, ht, h.1.1⟩, h.2⟩, h.1.1⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun e he het => hvt (het (mem_filter.1 he).2)
  have hsum : ∀ e ∈ Ed, degree T e + (if e ∈ boundary T then 1 else 0) = 2 := fun e he => by
    split_ifs with hb
    · rw [(mem_filter.1 hb).2]
    · rw [degree_eq_two hT.degree_le (mem_sdiff.2 ⟨(mem_filter.1 he).1, hb⟩)]
  have h2 := sum_congr rfl hsum
  rw [sum_add_distrib, hdeg, sum_boole, sum_const, smul_eq_mul, Nat.cast_id,
    show Ed.filter (· ∈ boundary T) = (boundary T).filter (v ∈ ·) by
      ext e
      simp only [hEd, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨boundary_subset_edges h.1, h.2⟩, h.1⟩⟩] at h2
  have := two_le_card_boundary_at hT.card_eq hT.degree_le hv
  omega

end Canon.TriangleSurface
