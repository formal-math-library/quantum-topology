/-
The skew-adjacency matrix counts pairs of ends of edges.
-/
import Canon.Lemmas.Surface.HalfEdge
import Canon.Surface.IdealTriangulation.ClockwiseSign
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The skew-adjacency matrix as a count of ends

Muller defines the skew-adjacency matrix of a triangulation by the pairs of ends of edges that are
immediately clockwise of each other (muller-skein-cluster-marked-surfaces, page 23).

## Main result

* `Surface.IdealTriangulation.skewAdjacency_eq_card_sub_card_next`
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- When the vertices lie on the boundary, an end `b` is immediately clockwise of an end `a` if and
only if they are the two ends at a corner of a face, `b` on the clockwise side. -/
theorem immediatelyClockwise_iff_exists_corner (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    {a b : T.HalfEdge} :
    (b ≠ a ∧ T.IsClockwiseTo b a ∧
        ∀ c, T.IsClockwiseTo b c → T.IsClockwiseTo c a → c = a ∨ c = b) ↔
      ∃ f k, T.halfEdge f k true = a ∧ T.halfEdge f (k + 1) false = b := by
  have e : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 1 = k := by decide
  have hcyc (c : F × Fin 3) : ¬Relation.TransGen (fun p q => CornerGlued T.side q p) c c :=
    T.not_transGen_cornerGlued_self (hT _)
  constructor
  · rintro ⟨-, ⟨c, c', hcc, rfl, rfl⟩, hbetween⟩
    rcases Relation.ReflTransGen.cases_head hcc with rfl | ⟨x, hx, hxc⟩
    · exact ⟨c.1, c.2 + 2, rfl, by rw [(e c.2).2]⟩
    · have hh := T.halfEdge_false_eq_halfEdge_true_iff.2 hx
      rcases hbetween (T.halfEdge x.1 x.2 false) ⟨c, c, .refl, rfl, hh.symm⟩
          ⟨x, c', hxc, rfl, rfl⟩ with h | h
      · exact absurd (T.eq_of_halfEdge_true_eq (hh.symm.trans h)) fun h' =>
          hcyc c (.head' hx (h' ▸ hxc))
      · exact absurd (T.eq_of_halfEdge_false_eq h) fun h' => hcyc c (.single (h' ▸ hx))
  · rintro ⟨f, k, rfl, rfl⟩
    refine ⟨fun h => ?_, ⟨(f, k + 1), (f, k + 1), .refl, rfl, by rw [(e k).1]⟩, ?_⟩
    · refine hcyc (f, k + 1) (.single (T.halfEdge_false_eq_halfEdge_true_iff.1 ?_))
      rw [(e k).1]
      exact h
    · rintro x ⟨c, d, hcd, hc, rfl⟩ ⟨c₂, d₂, hcd₂, hc₂, hd₂⟩
      obtain rfl := T.eq_of_halfEdge_false_eq (d := (f, k + 1)) hc
      obtain rfl := T.eq_of_halfEdge_true_eq (d := (f, k + 1)) (by rw [hd₂, (e k).1])
      exact (hcyc _ (.trans_right hcd
        (.head' (T.halfEdge_false_eq_halfEdge_true_iff.1 hc₂) hcd₂))).elim

/-- **The skew-adjacency matrix counts pairs of ends.** On a marked surface, where all vertices lie
on the boundary, call an end `b` of an edge next to an end `a` if `b` is immediately clockwise of
`a`: it is clockwise of `a` at a common vertex, with no end between them. The entry at the edges `i`
and `j` is the number of pairs of an end of `i` and an end of `j` that is next to it, minus the
number of pairs of an end of `j` and an end of `i` that is next to it. -/
theorem skewAdjacency_eq_card_sub_card_next [Fintype F] [DecidableEq E]
    (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v) {next : T.HalfEdge → T.HalfEdge → Prop}
    (hn : ∀ a b, next a b ↔ b ≠ a ∧ T.IsClockwiseTo b a ∧
      ∀ c, T.IsClockwiseTo b c → T.IsClockwiseTo c a → c = a ∨ c = b) (i j : E) :
    T.skewAdjacency i j =
      (Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = i ∧ p.2.edge = j ∧ next p.1 p.2} : ℤ) -
        Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = j ∧ p.2.edge = i ∧ next p.1 p.2} := by
  have key (i j : E) :
      Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = i ∧ p.2.edge = j ∧ next p.1 p.2} =
        ∑ f, ∑ k : Fin 3, if T.side f k = i ∧ T.side f (k + 1) = j then 1 else 0 := by
    rw [← Fintype.sum_prod_type' fun f k => if T.side f k = i ∧ T.side f (k + 1) = j then 1 else 0,
      ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun p => ⟨(T.halfEdge p.1.1 p.1.2 true, T.halfEdge p.1.1 (p.1.2 + 1) false), p.2.1, p.2.2,
        (hn _ _).2 ((immediatelyClockwise_iff_exists_corner hT).2 ⟨p.1.1, p.1.2, rfl, rfl⟩)⟩)
      ⟨fun p q h => ?_, ?_⟩)).symm
    · have h' := T.eq_of_halfEdge_false_eq (c := (p.1.1, p.1.2 + 1)) (d := (q.1.1, q.1.2 + 1))
        (congrArg Prod.snd (congrArg Subtype.val h))
      exact Subtype.ext (Prod.ext (Prod.mk.inj h').1 (add_right_cancel (Prod.mk.inj h').2))
    · rintro ⟨⟨a, b⟩, ha, hb, hab⟩
      obtain ⟨f, k, rfl, rfl⟩ := (immediatelyClockwise_iff_exists_corner hT).1 ((hn _ _).1 hab)
      exact ⟨⟨(f, k), ha, hb⟩, rfl⟩
  rw [key, key]
  simp [skewAdjacency, Surface.skewAdjacency]

end Surface.IdealTriangulation
