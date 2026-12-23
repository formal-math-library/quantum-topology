import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Sets of triangles with labelled vertices

When the vertices of each triangle carry one label, the triangles of the different labels share
neither edges nor vertices, so degrees and Euler characteristics are those of the pieces.

## Main results

* `Canon.TriangleSurface.sum_eulerChar_piece`: the Euler characteristic is the sum over the labels.
-/

namespace Canon.TriangleSurface

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {T : Finset (Finset α)} {f : α → ι}

/-- The triangles all of whose vertices carry one given label. -/
def piece (T : Finset (Finset α)) (f : α → ι) (r : ι) : Finset (Finset α) :=
  T.filter fun t => ∀ v ∈ t, f v = r

variable (h3 : ∀ t ∈ T, t.card = 3) (hf : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, f v = f w)

include hf in
omit [DecidableEq α] in
/-- A triangle lies in the piece of each of its vertices. -/
theorem mem_piece {t : Finset α} (ht : t ∈ T) {v : α} (hv : v ∈ t) : t ∈ piece T f (f v) :=
  mem_filter.2 ⟨ht, fun w hw => hf t ht w hw v hv⟩

include hf in
/-- A piece contains every triangle at its edges. -/
theorem degree_piece {r : ι} {e : Finset α} (he : e ∈ edges (piece T f r)) :
    degree (piece T f r) e = degree T e := by
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 he
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by omega)
  rw [degree, degree, piece, filter_filter]
  refine congrArg card (filter_congr fun t ht => ⟨And.right, fun het => ⟨fun w hw => ?_, het⟩⟩)
  rw [hf t ht w hw v (het hv)]
  exact (mem_filter.1 hs).2 v (hes hv)

include h3 hf in
/-- **The Euler characteristic is the sum over the labels.** -/
theorem sum_eulerChar_piece :
    ∑ r ∈ (vertices T).image f, eulerChar (piece T f r) = eulerChar T := by
  have hT : ((vertices T).image f).biUnion (piece T f) = T := by
    ext t
    simp only [mem_biUnion, mem_image]
    refine ⟨fun ⟨r, _, h⟩ => (mem_filter.1 h).1, fun ht => ?_⟩
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < t.card by rw [h3 t ht]; omega)
    exact ⟨f v, ⟨v, mem_vertices.2 ⟨t, ht, hv⟩, rfl⟩, mem_piece hf ht hv⟩
  have hlab : ∀ r, ∀ v ∈ vertices (piece T f r), f v = r := fun r v hv =>
    let ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    (mem_filter.1 ht).2 v hvt
  have hdV : Set.PairwiseDisjoint ↑((vertices T).image f) fun r => vertices (piece T f r) :=
    fun r _ r' _ hne => disjoint_left.2 fun v h h' => hne ((hlab r v h).symm.trans (hlab r' v h'))
  have hdE : Set.PairwiseDisjoint ↑((vertices T).image f) fun r => edges (piece T f r) := by
    refine fun r _ r' _ hne => disjoint_left.2 fun e h h' => ?_
    obtain ⟨he2, t, ht, het⟩ := mem_edges.1 h
    obtain ⟨-, t', ht', het'⟩ := mem_edges.1 h'
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.card by omega)
    exact hne (((mem_filter.1 ht).2 v (het hv)).symm.trans ((mem_filter.1 ht').2 v (het' hv)))
  have hdT : Set.PairwiseDisjoint ↑((vertices T).image f) (piece T f) := by
    refine fun r _ r' _ hne => disjoint_left.2 fun t h h' => ?_
    obtain ⟨ht, hr⟩ := mem_filter.1 h
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < t.card by rw [h3 t ht]; omega)
    exact hne ((hr v hv).symm.trans ((mem_filter.1 h').2 v hv))
  simp only [eulerChar, sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum]
  rw [← card_biUnion hdV, ← card_biUnion hdE, ← card_biUnion hdT]
  simp only [vertices, edges, ← biUnion_biUnion] at hT ⊢
  rw [hT]

end Canon.TriangleSurface
