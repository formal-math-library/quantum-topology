import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.SplitEdge

/-!
# Splitting an edge of a surface

Splitting an edge keeps the stars of the vertices connected: the triangles at the new vertex form
the star of the split edge, and adjacent triangles at an old vertex have adjacent pieces there.
So a surface stays a surface and a disc stays a disc.

## Main results

* `Canon.TriangleSurface.IsSplittable.isSurface`
* `Canon.TriangleSurface.IsSplittable.isDisc`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {a b w : α}

/-- `s` is `t` or one of its two halves. -/
private def IsPiece (a b w : α) (s t : Finset α) : Prop :=
  (¬(a ∈ t ∧ b ∈ t) ∧ s = t) ∨
    (a ∈ t ∧ b ∈ t ∧ (s = insert w (t.erase a) ∨ s = insert w (t.erase b)))

namespace IsSplittable

variable (h : IsSplittable T a b w)
include h

/-- The pieces of one triangle at a common vertex are joined there. -/
private theorem reflTransGen_of_pieces {t s s' : Finset α} (ht : t ∈ T) (hs : IsPiece a b w s t)
    (hs' : IsPiece a b w s' t) {v : α} (hv : v ∈ s) (hv' : v ∈ s') :
    Relation.ReflTransGen (Adj (splitEdge T a b w) (v ∈ ·)) s s' := by
  rcases eq_or_ne s s' with rfl | hne
  · rfl
  rcases hs with ⟨hn, rfl⟩ | ⟨ha, hb, hs⟩
  · rcases hs' with ⟨-, rfl⟩ | ⟨ha, hb, -⟩
    exacts [absurd rfl hne, absurd ⟨ha, hb⟩ hn]
  rcases hs' with ⟨hn, -⟩ | ⟨-, -, hs'⟩
  · exact absurd ⟨ha, hb⟩ hn
  obtain ⟨c, hca, hcb, hcw, -, e1, e2⟩ := h.exists_eq ht ha hb
  rw [e1, e2] at hs hs'
  have hm : ∀ x, x = insert w (t.erase a) ∨ x = insert w (t.erase b) →
      x ∈ splitEdge T a b w := fun x hx => mem_splitEdge.2 ⟨t, ht, .inr ⟨ha, hb, hx⟩⟩
  rw [e1, e2] at hm
  have hv₂ : v ∈ ({w, c} : Finset α) := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact absurd rfl hne
    · simp only [mem_insert, mem_singleton] at hv hv' ⊢
      grind [h.ne, h.ne_ends]
    · simp only [mem_insert, mem_singleton] at hv hv' ⊢
      grind [h.ne, h.ne_ends]
    · exact absurd rfl hne
  have hsub : ({w, c} : Finset α) ⊆ s ∧ ({w, c} : Finset α) ⊆ s' := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      exact ⟨by simp [insert_subset_iff], by simp [insert_subset_iff]⟩
  exact .single ⟨hm s hs, hm s' hs', _,
    TriangleSurface.mem_edges.2 ⟨card_pair hcw.symm, s, hm s hs, hsub.1⟩, hv₂, hsub⟩

/-- An old vertex of a triangle lies in a piece of it together with any other edge at it. -/
private theorem exists_piece {t e : Finset α} (ht : t ∈ T) (he : e.card = 2) (hne : e ≠ {a, b})
    (het : e ⊆ t) : ∃ s ∈ splitEdge T a b w, IsPiece a b w s t ∧ e ⊆ s := by
  by_cases hab : a ∈ t ∧ b ∈ t
  · by_cases hae : a ∈ e
    · refine ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inr rfl⟩⟩,
        .inr ⟨hab.1, hab.2, .inr rfl⟩, fun x hx => mem_insert_of_mem (mem_erase.2 ⟨?_, het hx⟩)⟩
      rintro rfl
      exact hne (eq_of_subset_of_card_le (by simp [insert_subset_iff, hae, hx])
        (by rw [he, card_pair h.ne])).symm
    · exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩,
        .inr ⟨hab.1, hab.2, .inl rfl⟩,
        fun x hx => mem_insert_of_mem (mem_erase.2 ⟨fun e => hae (e ▸ hx), het hx⟩)⟩
  · exact ⟨t, mem_splitEdge.2 ⟨t, ht, .inl ⟨hab, rfl⟩⟩, .inl ⟨hab, rfl⟩, het⟩

/-- A surface with an edge split is a surface. -/
theorem isSurface (hT : IsSurface T) : IsSurface (splitEdge T a b w) := by
  refine ⟨h.card_eq_three, h.degree_le hT.degree_le, fun v s hs hvs u hu hvu => ?_⟩
  obtain ⟨t, ht, hst⟩ := mem_splitEdge.1 hs
  obtain ⟨t', ht', hut⟩ := mem_splitEdge.1 hu
  have old : v ≠ w → ∀ {t s : Finset α}, IsPiece a b w s t → v ∈ s → v ∈ t := by
    intro hvw t s hst hvs
    rcases hst with ⟨-, rfl⟩ | ⟨-, -, rfl | rfl⟩
    · exact hvs
    all_goals exact mem_of_mem_erase ((mem_insert.1 hvs).resolve_left hvw)
  rcases eq_or_ne v w with rfl | hvw
  · -- the pieces at the new vertex go through the first end
    have split : ∀ {t s}, t ∈ T → IsPiece a b v s t → v ∈ s → a ∈ t ∧ b ∈ t ∧
        Relation.ReflTransGen (Adj (splitEdge T a b v) (v ∈ ·)) s (insert v (t.erase b)) := by
      intro t s ht hp hvs
      rcases hp with ⟨-, rfl⟩ | ⟨ha, hb, hp⟩
      · exact absurd hvs (h.notMem_of_mem ht)
      · exact ⟨ha, hb, h.reflTransGen_of_pieces ht (.inr ⟨ha, hb, hp⟩)
          (.inr ⟨ha, hb, .inr rfl⟩) hvs (mem_insert_self _ _)⟩
    obtain ⟨ha, hb, hp⟩ := split ht hst hvs
    obtain ⟨ha', hb', -⟩ := split ht' hut hvu
    have hm : ∀ {t}, t ∈ T → a ∈ t → b ∈ t → insert v (t.erase b) ∈ splitEdge T a b v ∧
        ({v, a} : Finset α) ⊆ insert v (t.erase b) := fun ht ha hb =>
      ⟨mem_splitEdge.2 ⟨_, ht, .inr ⟨ha, hb, .inr rfl⟩⟩,
        by simp [insert_subset_iff, ha, h.ne]⟩
    exact (hp.tail ⟨(hm ht ha hb).1, (hm ht' ha' hb').1, _,
      TriangleSurface.mem_edges.2 ⟨card_pair h.ne_ends.1, _, (hm ht ha hb).1, (hm ht ha hb).2⟩,
      mem_insert_self _ _, (hm ht ha hb).2, (hm ht' ha' hb').2⟩).trans
      (h.reflTransGen_of_pieces ht' (.inr ⟨ha', hb', .inr rfl⟩) hut (mem_insert_self _ _) hvu)
  · suffices key : ∀ {t t'}, Relation.ReflTransGen (Adj T (v ∈ ·)) t t' → t ∈ T → v ∈ t →
        ∀ s, IsPiece a b w s t → v ∈ s → ∀ u, IsPiece a b w u t' → v ∈ u →
          Relation.ReflTransGen (Adj (splitEdge T a b w) (v ∈ ·)) s u from
      key (hT.star_connected v t ht (old hvw hst hvs) t' ht' (old hvw hut hvu)) ht
        (old hvw hst hvs) s hst hvs u hut hvu
    intro t t' hp ht hvt
    induction hp with
    | refl => exact fun s hs hvs u hu hvu => h.reflTransGen_of_pieces ht hs hu hvs hvu
    | @tail x y _ hxy ih =>
      intro s hs hvs u hu hvu
      obtain ⟨hx, hy, e, he, hve, hex, hey⟩ := hxy
      obtain ⟨he2, -⟩ := TriangleSurface.mem_edges.1 he
      -- pieces of neighbours share an edge at the vertex
      obtain ⟨f, hf2, hvf, p, hp, hpx, hfp, q, hq, hqy, hfq⟩ : ∃ f : Finset α, f.card = 2 ∧
          v ∈ f ∧ ∃ p ∈ splitEdge T a b w, IsPiece a b w p x ∧ f ⊆ p ∧
            ∃ q ∈ splitEdge T a b w, IsPiece a b w q y ∧ f ⊆ q := by
        by_cases hab : e = {a, b}
        · subst hab
          have hxa : a ∈ x := hex (by simp)
          have hxb : b ∈ x := hex (by simp)
          have hya : a ∈ y := hey (by simp)
          have hyb : b ∈ y := hey (by simp)
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨{w, v}, card_pair h.ne_ends.1, by simp, _,
              mem_splitEdge.2 ⟨x, hx, .inr ⟨hxa, hxb, .inr rfl⟩⟩, .inr ⟨hxa, hxb, .inr rfl⟩,
              by simp [insert_subset_iff, hxa, h.ne], _,
              mem_splitEdge.2 ⟨y, hy, .inr ⟨hya, hyb, .inr rfl⟩⟩, .inr ⟨hya, hyb, .inr rfl⟩,
              by simp [insert_subset_iff, hya, h.ne]⟩
          · exact ⟨{w, v}, card_pair h.ne_ends.2, by simp, _,
              mem_splitEdge.2 ⟨x, hx, .inr ⟨hxa, hxb, .inl rfl⟩⟩, .inr ⟨hxa, hxb, .inl rfl⟩,
              by simp [insert_subset_iff, hxb, h.ne.symm], _,
              mem_splitEdge.2 ⟨y, hy, .inr ⟨hya, hyb, .inl rfl⟩⟩, .inr ⟨hya, hyb, .inl rfl⟩,
              by simp [insert_subset_iff, hyb, h.ne.symm]⟩
        · obtain ⟨p, hp, hpx, hfp⟩ := h.exists_piece hx he2 hab hex
          obtain ⟨q, hq, hqy, hfq⟩ := h.exists_piece hy he2 hab hey
          exact ⟨e, he2, hve, p, hp, hpx, hfp, q, hq, hqy, hfq⟩
      exact ((ih s hs hvs p hpx (hfp hvf)).tail
        ⟨hp, hq, f, TriangleSurface.mem_edges.2 ⟨hf2, p, hp, hfp⟩, hvf, hfp, hfq⟩).trans
        (h.reflTransGen_of_pieces hy hqy hu (hfq hvf) hvu)

/-- A disc with an edge split is a disc. -/
theorem isDisc (hT : IsDisc T) : IsDisc (splitEdge T a b w) := by
  refine ⟨h.isSurface hT.toIsSurface, h.isConnected hT.connected, ?_,
    h.eulerChar_splitEdge.trans hT.eulerChar_eq⟩
  rw [h.boundary_splitEdge]
  split_ifs
  exacts [⟨{w, a}, by simp⟩, hT.boundary_nonempty]

end IsSplittable

end Canon.TriangleSurface
