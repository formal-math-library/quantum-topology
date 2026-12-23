import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# A sphere of triangles less one triangle

A connected closed surface of triangles of Euler characteristic two stays connected when a triangle
is taken away, since the triangles across its three sides are pairwise joined around its corners;
what is left is a disc whose boundary consists of those sides, as is the triangle by itself.

## Main results

* `Canon.TriangleSurface.isDisc_singleton`
* `Canon.TriangleSurface.IsSurface.isDisc_erase`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {t : Finset α}

/-- A single triangle is a disc bounded by its sides. -/
theorem isDisc_singleton (ht : t.card = 3) :
    IsDisc {t} ∧ boundary {t} = t.powersetCard 2 := by
  have he : edges {t} = t.powersetCard 2 := singleton_biUnion
  have hd : ∀ e ∈ edges {t}, degree {t} e = 1 := fun e h => by
    rw [he, mem_powersetCard] at h
    simp [degree, filter_singleton, h.1]
  have hb : boundary {t} = t.powersetCard 2 := by
    rw [boundary, filter_true_of_mem hd, he]
  refine ⟨isDisc_of_eulerChar_eq_one (by simpa using ht) (fun e h => (hd e h).le.trans one_le_two)
    ⟨singleton_nonempty t, fun s hs u hu => ?_⟩ ?_ ?_, hb⟩
  · rw [mem_singleton.1 hs, mem_singleton.1 hu]
  · rw [hb, powersetCard_nonempty, ht]; norm_num
  · rw [eulerChar, he, show vertices {t} = t from singleton_biUnion, card_powersetCard, ht]
    rfl

/-- In a closed surface the triangles that are left when one is taken away are connected. -/
theorem IsSurface.isConnected_erase (hS : IsSurface T) (hT : IsConnected T)
    (hb : boundary T = ∅) (ht : t ∈ T) (hne : (T.erase t).Nonempty) :
    IsConnected (T.erase t) := by
  classical
  refine ⟨hne, fun s hs u hu => ?_⟩
  by_contra hsu
  let R : Finset α → ZMod 2 := fun x =>
    if x ≠ t ∧ Relation.ReflTransGen (Adj (T.erase t) fun _ => True) s x then 1 else 0
  have htwo : ∀ e ∈ edges T, degree T e = 2 := fun e he =>
    degree_eq_two hS.degree_le (mem_sdiff.2 ⟨he, by simp [hb]⟩)
  -- off the sides of `t` there is no coboundary
  have hoff : ∀ e ∈ edges T, ¬ e ⊆ t → coboundary T R e = 0 := by
    intro e he het
    obtain ⟨x, y, hxy, hf⟩ := card_eq_two.1 (htwo e he)
    rw [coboundary, hf, sum_pair hxy]
    have hx : x ∈ T ∧ e ⊆ x := mem_filter.1 (hf ▸ mem_insert_self x {y})
    have hy : y ∈ T ∧ e ⊆ y := mem_filter.1 (hf ▸ mem_insert_of_mem (mem_singleton_self y))
    have hxt : x ≠ t := fun h => het (h ▸ hx.2)
    have hyt : y ≠ t := fun h => het (h ▸ hy.2)
    have hx' := mem_erase.2 ⟨hxt, hx.1⟩
    have hy' := mem_erase.2 ⟨hyt, hy.1⟩
    have he' := mem_edges_of_subset hx' (mem_edges.1 he).1 hx.2
    have hiff : (Relation.ReflTransGen (Adj (T.erase t) fun _ => True) s x) ↔
        Relation.ReflTransGen (Adj (T.erase t) fun _ => True) s y :=
      ⟨fun h => h.tail ⟨hx', hy', e, he', trivial, hx.2, hy.2⟩,
        fun h => h.tail ⟨hy', hx', e, he', trivial, hy.2, hx.2⟩⟩
    simp only [R, ne_eq, hxt, hyt, not_false_eq_true, true_and, hiff]
    exact CharTwo.add_self_eq_zero _
  -- the three values on the sides of `t` agree, so `t` can be given their common value
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (hS.card_eq t ht)
  have side : ∀ {p q : α}, p ∈ ({a, b, c} : Finset α) → q ∈ ({a, b, c} : Finset α) → p ≠ q →
      ({p, q} : Finset α) ∈ edges T := fun hp hq hpq =>
    mem_edges_of_subset ht (card_pair hpq) (by simp [insert_subset_iff, hp, hq])
  have corner : ∀ p q r : α, ({a, b, c} : Finset α) = {p, q, r} → p ≠ q → p ≠ r → q ≠ r →
      coboundary T R {p, q} = coboundary T R {p, r} := by
    intro p q r h hpq hpr hqr
    have h0 := edgeSum_coboundary hS.card_eq R p
    rw [edgeSum, ← sum_subset (s₁ := ({{p, q}, {p, r}} : Finset (Finset α))), sum_pair] at h0
    · exact CharTwo.add_eq_zero.1 h0
    · intro he
      have : q ∈ ({p, r} : Finset α) := he ▸ by simp
      simp [hpq.symm, hqr] at this
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.2 ⟨side (by simp [h]) (by simp [h]) hpq, by simp⟩
      · exact mem_filter.2 ⟨side (by simp [h]) (by simp [h]) hpr, by simp⟩
    · intro e he hne
      obtain ⟨he, hpe⟩ := mem_filter.1 he
      refine hoff e he fun het => hne ?_
      obtain ⟨w, hwe⟩ := card_eq_one.1 (show (e.erase p).card = 1 by
        rw [card_erase_of_mem hpe, (mem_edges.1 he).1])
      have hw : w ∈ e ∧ w ≠ p := by
        have := mem_erase.1 (hwe.symm ▸ mem_singleton_self w : w ∈ e.erase p)
        exact ⟨this.2, this.1⟩
      have hepw : e = {p, w} := by rw [← insert_erase hpe, hwe]
      have hwt := h ▸ het hw.1
      simp only [mem_insert, mem_singleton] at hwt
      rcases hwt with rfl | rfl | rfl
      · exact absurd rfl hw.2
      · simp [hepw]
      · simp [hepw]
  let R' : Finset α → ZMod 2 := Function.update R {a, b, c} (coboundary T R {a, b})
  have hR' : ∀ e ∈ edges T, coboundary T R' e = 0 := by
    intro e he
    by_cases het : e ⊆ {a, b, c}
    · have hmem : ({a, b, c} : Finset α) ∈ T.filter (e ⊆ ·) := mem_filter.2 ⟨ht, het⟩
      have hval : coboundary T R e = coboundary T R {a, b} := by
        obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at het
        have h1 := corner a b c rfl hab hac hbc
        have h2 := corner b a c (by ext; simp; tauto) hab.symm hbc hac
        rw [pair_comm b a] at h2
        rcases het with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
        all_goals first
          | exact absurd rfl hpq
          | rfl
          | exact h1.symm
          | exact h2.symm
          | (rw [pair_comm]; done)
          | (rw [pair_comm]; exact h1.symm)
          | (rw [pair_comm]; exact h2.symm)
      rw [coboundary] at hval ⊢
      rw [← add_sum_erase _ _ hmem] at hval ⊢
      simp only [R', Function.update_self,
        sum_congr rfl fun x hx => Function.update_of_ne (f := R) (mem_erase.1 hx).1 _]
      simp only [R, ne_eq, not_true_eq_false, false_and, if_false, zero_add] at hval
      simp only [R, ne_eq] at hval ⊢
      rw [hval]
      exact CharTwo.add_self_eq_zero _
    · refine (sum_congr rfl fun x hx => ?_).trans (hoff e he het)
      exact Function.update_of_ne (fun h => het (subset_trans (mem_filter.1 hx).2 h.le)) _ _
  have hconst := eq_of_coboundary_eq_zero hS.degree_le hT (R := R')
    (fun e he => hR' e (mem_sdiff.1 he).1) (mem_erase.1 hs).2 (mem_erase.1 hu).2
  simp only [R', Function.update_of_ne (mem_erase.1 hs).1,
    Function.update_of_ne (mem_erase.1 hu).1] at hconst
  simp [R, (mem_erase.1 hs).1, (mem_erase.1 hu).1, hsu, Relation.ReflTransGen.refl] at hconst

/-- A sphere of triangles less one triangle is a disc, bounded by the sides of that triangle. -/
theorem IsSurface.isDisc_erase (hS : IsSurface T) (hT : IsConnected T) (hb : boundary T = ∅)
    (hχ : eulerChar T = 2) (ht : t ∈ T) :
    IsDisc (T.erase t) ∧ boundary (T.erase t) = t.powersetCard 2 := by
  classical
  have htwo : ∀ e ∈ edges T, degree T e = 2 := fun e he =>
    degree_eq_two hS.degree_le (mem_sdiff.2 ⟨he, by simp [hb]⟩)
  have hother : ∀ e ∈ edges T, ∃ x ∈ T.erase t, e ⊆ x := fun e he => by
    have hlt : 1 < (T.filter (e ⊆ ·)).card := by rw [← degree, htwo e he]; norm_num
    obtain ⟨x, hx, hxt⟩ := exists_mem_ne hlt t
    exact ⟨x, mem_erase.2 ⟨hxt, (mem_filter.1 hx).1⟩, (mem_filter.1 hx).2⟩
  have hE : edges (T.erase t) = edges T := by
    refine Subset.antisymm (fun e he => ?_) fun e he => ?_
    · obtain ⟨hc, x, hx, hex⟩ := mem_edges.1 he
      exact mem_edges.2 ⟨hc, x, mem_of_mem_erase hx, hex⟩
    · obtain ⟨x, hx, hex⟩ := hother e he
      exact mem_edges_of_subset hx (mem_edges.1 he).1 hex
  have hV : vertices (T.erase t) = vertices T := by
    refine Subset.antisymm (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨x, hx, hvx⟩ := mem_vertices.1 hv
      exact mem_vertices.2 ⟨x, mem_of_mem_erase hx, hvx⟩
    · obtain ⟨x, hx, hvx⟩ := mem_vertices.1 hv
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by rw [hS.card_eq x hx]; norm_num : 1 < x.card) v
      obtain ⟨y, hy, hey⟩ := hother _ (mem_edges_of_subset hx (card_pair hwv)
        (by simp [insert_subset_iff, hvx, hw]))
      exact mem_vertices.2 ⟨y, hy, hey (by simp)⟩
  have hdeg : ∀ e, degree (T.erase t) e = degree T e - if e ⊆ t then 1 else 0 := fun e => by
    rw [degree, degree, filter_erase]
    split_ifs with h
    · rw [card_erase_of_mem (mem_filter.2 ⟨ht, h⟩)]
    · rw [erase_eq_of_notMem fun hm => h (mem_filter.1 hm).2, Nat.sub_zero]
  have hbd : boundary (T.erase t) = t.powersetCard 2 := by
    ext e
    rw [boundary, mem_filter, hE, mem_powersetCard, hdeg]
    refine ⟨fun ⟨he, h⟩ => ⟨?_, (mem_edges.1 he).1⟩, fun ⟨het, hc⟩ => ?_⟩
    · by_contra het
      simp [het, htwo e he] at h
    · have he := mem_edges_of_subset ht hc het
      exact ⟨he, by simp [het, htwo e he]⟩
  have hcard := hS.card_eq t ht
  have hne : (T.erase t).Nonempty := by
    obtain ⟨e, het, hc⟩ := exists_subset_card_eq (show 2 ≤ t.card by omega)
    obtain ⟨x, hx, -⟩ := hother e (mem_edges_of_subset ht hc het)
    exact ⟨x, hx⟩
  have hb' : (boundary (T.erase t)).Nonempty := hbd ▸ powersetCard_nonempty.2 (by omega)
  refine ⟨isDisc_of_eulerChar_eq_one (fun x hx => hS.card_eq x (mem_of_mem_erase hx))
    (fun e _ => ?_) (hS.isConnected_erase hT hb ht hne) hb' ?_, hbd⟩
  · rw [hdeg]
    by_cases he : e ∈ edges T
    · rw [htwo e he]; omega
    · rename_i h
      exact absurd (hE ▸ h) he
  · have h1 := card_erase_add_one ht
    simp only [eulerChar, hE, hV] at hχ ⊢
    omega

end Canon.TriangleSurface
