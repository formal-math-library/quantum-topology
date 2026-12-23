import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Frontier

/-!
# The frontier of a disc in a set of tetrahedra

Let the tetrahedra have the local structure of a three-manifold and let a disc of triangles contain
every simplex on its vertices, lying either in the boundary or meeting it in its rim only. Then
some component of the frontier of its vertices is a disc whose rim runs over the rim of the given
disc, each edge of which is covered once.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {Q T : Finset (Finset α)} {A q q' e u c : Finset α}

/-- Two tetrahedra share a mixed triangle. -/
def Linked (Q : Finset (Finset α)) (A q q' : Finset α) : Prop :=
  q ∈ Q ∧ q' ∈ Q ∧ ∃ u, u.card = 3 ∧ IsMixed A u ∧ u ⊆ q ∧ u ⊆ q'

/-- A triangle of a single tetrahedron is mixed and contains the given set. -/
def IsMixedBoundaryTriangle (Q : Finset (Finset α)) (A c u : Finset α) : Prop :=
  u.card = 3 ∧ IsMixed A u ∧ c ⊆ u ∧ degree Q u = 1

/-- Triangles with a given pair of vertices in the cuts through one tetrahedron are joined through
edges at it. -/
theorem reflTransGen_adj_cells (h4 : ∀ q ∈ Q, q.card = 4) {P : Finset (α × α) → Prop}
    (hq : q ∈ Q) {Y Y' : Finset (α × α)} (hY : Y ∈ cells A q) (hY' : Y' ∈ cells A q)
    (hP : Y ≠ Y' → P (diagonal A q)) :
    Relation.ReflTransGen (Adj (frontier Q A) P) Y Y' := by
  rcases eq_or_ne Y Y' with rfl | hne
  · exact .refl
  have h2 : (cells A q).card = 2 := by
    have h1 : 1 < (cells A q).card := one_lt_card.2 ⟨Y, hY, Y', hY', hne⟩
    rcases card_cells (h4 q hq) (mem_cells hY).2.2 with h | h <;> omega
  obtain ⟨-, -, hsub⟩ := diagonal_spec (h4 q hq) h2
  exact .single ⟨mem_frontier.2 ⟨q, hq, hY⟩, mem_frontier.2 ⟨q, hq, hY'⟩, diagonal A q,
    (mem_edges_frontier h4).2 (.inr ⟨q, hq, h2, rfl⟩), hP hne, hsub Y hY, hsub Y' hY'⟩

/-- The cuts through tetrahedra with a common mixed triangle meet along the cut through it. -/
theorem exists_adj_of_mixed (h4 : ∀ q ∈ Q, q.card = 4) {P : Finset (α × α) → Prop}
    (hq : q ∈ Q) (hq' : q' ∈ Q) (hu : u.card = 3) (hm : IsMixed A u) (huq : u ⊆ q) (huq' : u ⊆ q')
    (hP : P (grid A u)) :
    ∃ Y ∈ cells A q, ∃ Y' ∈ cells A q', grid A u ⊆ Y ∧ grid A u ⊆ Y' ∧
      Adj (frontier Q A) P Y Y' := by
  obtain ⟨Y, ⟨hY, hsub⟩, -⟩ := existsUnique_cell_superset (h4 q hq) hu huq hm
  obtain ⟨Y', ⟨hY', hsub'⟩, -⟩ := existsUnique_cell_superset (h4 q' hq') hu huq' hm
  exact ⟨Y, hY, Y', hY', hsub, hsub', mem_frontier.2 ⟨q, hq, hY⟩, mem_frontier.2 ⟨q', hq', hY'⟩,
    grid A u, (mem_edges_frontier h4).2 (.inl ⟨u, hu, hm, ⟨q, hq, huq⟩, rfl⟩), hP, hsub, hsub'⟩

/-- The cuts through linked tetrahedra lie in one component of the frontier. -/
theorem reflTransGen_adj_of_linked (h4 : ∀ q ∈ Q, q.card = 4) (hq : q ∈ Q)
    (h : Relation.ReflTransGen (Linked Q A) q q') {Y Y' : Finset (α × α)} (hY : Y ∈ cells A q)
    (hY' : Y' ∈ cells A q') :
    Relation.ReflTransGen (Adj (frontier Q A) fun _ => True) Y Y' := by
  induction h generalizing Y' with
  | refl => exact reflTransGen_adj_cells h4 hq hY hY' fun _ => trivial
  | @tail r r' _ hr ih =>
    obtain ⟨hrQ, hrQ', u, hu, hm, hur, hur'⟩ := hr
    obtain ⟨Z, hZ, Z', hZ', -, -, hadj⟩ :=
      exists_adj_of_mixed h4 hrQ hrQ' hu hm hur hur' (P := fun _ => True) trivial
    exact ((ih hZ).tail hadj).trans (reflTransGen_adj_cells h4 hrQ' hZ' hY' fun _ => trivial)

/-- The frontier is a surface. -/
theorem isSurface_frontier (hQ : IsThreeManifoldComplex Q) : IsSurface (frontier Q A) := by
  have h4 := hQ.card_eq
  refine ⟨fun Y hY => card_of_mem_frontier hY, fun X hX => ?_, ?_⟩
  · rcases (mem_edges_frontier h4).1 hX with ⟨u, hu, hm, -, rfl⟩ | ⟨q, hq, h2, rfl⟩
    · exact (degree_grid h4 hu hm).trans_le (hQ.degree_le u hu)
    · exact (degree_diagonal h4 hq h2).le
  intro p Y hY hpY Y' hY' hpY'
  obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
  obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
  have hp := mem_product.1 ((mem_cells hYq).1 hpY)
  have hp' := mem_product.1 ((mem_cells hYq').1 hpY')
  simp only [mem_inter, mem_sdiff] at hp hp'
  have inCell : ∀ r ∈ Q, ∀ Z ∈ cells A r, ∀ Z' ∈ cells A r, p ∈ Z → p ∈ Z' →
      Relation.ReflTransGen (Adj (frontier Q A) (p ∈ ·)) Z Z' := fun r hr Z hZ Z' hZ' hpZ hpZ' =>
    reflTransGen_adj_cells h4 hr hZ hZ' fun hne => mem_filter.2 ⟨(mem_cells hZ).1 hpZ,
      fun W hW => by
        have h2 : ({Z, Z'} : Finset _) = cells A r := by
          refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hZ, hZ']) ?_
          rw [card_pair hne]
          rcases card_cells (h4 r hr) (mem_cells hZ).2.2 with h | h <;> omega
        rw [← h2, mem_insert, mem_singleton] at hW
        rcases hW with rfl | rfl <;> assumption⟩
  have hc : ({p.1, p.2} : Finset α).card = 2 := card_pair fun h => hp.2.2 (h ▸ hp.1.2)
  have key : ∀ r, Relation.ReflTransGen (TetAdj Q {p.1, p.2}) q r →
      ∀ Z ∈ cells A r, p ∈ Z → Relation.ReflTransGen (Adj (frontier Q A) (p ∈ ·)) Y Z := by
    intro r hr
    induction hr with
    | refl => exact fun Z hZ hpZ => inCell q hq Y hYq Z hZ hpY hpZ
    | @tail r r' _ hrr ih =>
      obtain ⟨hrQ, hrQ', u, hu, hcu, hur, hur'⟩ := hrr
      simp only [insert_subset_iff, singleton_subset_iff] at hcu
      have hm : IsMixed A u :=
        ⟨⟨p.1, mem_inter.2 ⟨hcu.1, hp.1.2⟩⟩, ⟨p.2, mem_sdiff.2 ⟨hcu.2, hp.2.2⟩⟩⟩
      have hpu : p ∈ grid A u :=
        mem_product.2 ⟨mem_inter.2 ⟨hcu.1, hp.1.2⟩, mem_sdiff.2 ⟨hcu.2, hp.2.2⟩⟩
      obtain ⟨W, hW, W', hW', hsub, hsub', hadj⟩ :=
        exists_adj_of_mixed h4 hrQ hrQ' hu hm hur hur' (P := (p ∈ ·)) hpu
      exact fun Z hZ hpZ =>
        ((ih W hW (hsub hpu)).tail hadj).trans (inCell r' hrQ' W' hW' Z hZ (hsub' hpu) hpZ)
  exact key q' (hQ.star_connected _ (card_pos.1 (by omega)) hc.le q hq
    (by simp [insert_subset_iff, hp.1.1, hp.2.1]) q' hq'
    (by simp [insert_subset_iff, hp'.1.1, hp'.2.1])) Y' hYq' hpY'

section Disc

variable (hQ : IsThreeManifoldComplex Q) (hT : IsDisc T) (hTQ : ∀ t ∈ T, t ∈ simplices Q)
  (hfull : ∀ s ∈ simplices Q, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t)

include hQ hT hfull in
/-- A tetrahedron meets the vertices of the disc in a face of it. -/
theorem exists_triangle_of_mem (hq : q ∈ Q) (hne : (q ∩ vertices T).Nonempty) :
    (∃ t ∈ T, q ∩ vertices T ⊆ t) ∧ (q ∩ vertices T).card ≤ 3 ∧ IsMixed (vertices T) q ∧
      ((q ∩ vertices T).card = 3 → q ∩ vertices T ∈ T) := by
  obtain ⟨t, ht, hsub⟩ := hfull (q ∩ vertices T)
    (mem_simplices.2 ⟨hne, q, hq, inter_subset_left⟩) inter_subset_right
  have hle := (card_le_card hsub).trans (hT.card_eq t ht).le
  refine ⟨⟨t, ht, hsub⟩, hle, ⟨hne, card_pos.1 ?_⟩, fun h3 => ?_⟩
  · have := card_inter_add_card_sdiff' (vertices T) q
    have := hQ.card_eq q hq
    omega
  · rwa [eq_of_subset_of_card_le hsub (by rw [h3, hT.card_eq t ht])]

include hQ hT hTQ hfull in
/-- Every tetrahedron of the cut is linked to one with a triangle of the disc. -/
theorem exists_linked_top (hq : q ∈ Q) (hm : IsMixed (vertices T) q) :
    ∃ q' ∈ Q, Relation.ReflTransGen (Linked Q (vertices T)) q q' ∧ q' ∩ vertices T ∈ T := by
  generalize hk : 3 - (q ∩ vertices T).card = k
  induction k using Nat.strong_induction_on generalizing q with
  | _ k ih =>
    obtain ⟨⟨t, ht, hPt⟩, hle, -, htop⟩ := exists_triangle_of_mem hQ hT hfull hq hm.1
    by_cases h3 : (q ∩ vertices T).card = 3
    · exact ⟨q, hq, .refl, htop h3⟩
    obtain ⟨-, q₁, hq₁, htq₁⟩ := mem_simplices.1 (hTQ t ht)
    set A := vertices T
    set P := q ∩ A with hPdef
    have hP₁ : P ⊂ q₁ ∩ A := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
      · exact subset_inter (hPt.trans htq₁) inter_subset_right
      · have := card_le_card (subset_inter htq₁ (subset_vertices ht))
        rw [← h, hT.card_eq t ht] at this
        omega
    have key : ∀ r, Relation.ReflTransGen (TetAdj Q P) q r →
        (∃ r' ∈ Q, Relation.ReflTransGen (Linked Q A) q r' ∧ P ⊂ r' ∩ A) ∨
          Relation.ReflTransGen (Linked Q A) q r ∧ r ∩ A = P := by
      intro r hr
      induction hr with
      | refl => exact .inr ⟨.refl, rfl⟩
      | @tail r r' _ hrr ih' =>
        rcases ih' with h | ⟨hqr, hrA⟩
        · exact .inl h
        obtain ⟨hrQ, hrQ', u, hu, hPu, hur, hur'⟩ := hrr
        have huA : u ∩ A = P := (inter_subset_inter hur subset_rfl |>.trans hrA.le).antisymm
          (subset_inter hPu inter_subset_right)
        have hmu : IsMixed A u := by
          refine ⟨huA ▸ hm.1, card_pos.1 ?_⟩
          have := card_inter_add_card_sdiff' A u
          rw [huA] at this
          omega
        have hstep := hqr.tail ⟨hrQ, hrQ', u, hu, hmu, hur, hur'⟩
        have hsub : P ⊆ r' ∩ A := subset_inter (hPu.trans hur') inter_subset_right
        rcases eq_or_ne (r' ∩ A) P with he | he
        · exact .inr ⟨hstep, he⟩
        · exact .inl ⟨r', hrQ', hstep, Finset.ssubset_iff_subset_ne.2 ⟨hsub, he.symm⟩⟩
    obtain ⟨r', hr', hqr', hlt⟩ : ∃ r' ∈ Q, Relation.ReflTransGen (Linked Q A) q r' ∧
        P ⊂ r' ∩ A := by
      rcases key q₁ (hQ.star_connected P hm.1 (by omega) q hq inter_subset_left q₁ hq₁
        (hPt.trans htq₁)) with h | ⟨-, h⟩
      · exact h
      · exact absurd h.symm hP₁.ne
    have hlt' := card_lt_card hlt
    obtain ⟨-, -, hm', -⟩ := exists_triangle_of_mem hQ hT hfull hr' (hm.1.mono hlt.subset)
    obtain ⟨q', hq', hr'q', htop'⟩ := ih _ (by omega) hr' hm' rfl
    exact ⟨q', hq', hqr'.trans hr'q', htop'⟩

include hQ hT hTQ hfull in
/-- A tetrahedron on a triangle of the disc is linked, at an edge of that triangle, either to one
with a mixed boundary triangle there or to tetrahedra on all triangles of the disc there; the
second cannot occur at a boundary edge of the disc which is a boundary face. -/
theorem exists_linked_across (hq : q ∈ Q) (he : e ∈ edges T) (hqT : q ∩ vertices T ∈ T)
    (heq : e ⊆ q) :
    (∃ u, IsMixedBoundaryTriangle Q (vertices T) e u ∧
        ∃ r ∈ Q, u ⊆ r ∧ Relation.ReflTransGen (Linked Q (vertices T)) q r) ∨
      (∀ t ∈ T, e ⊆ t →
          ∃ r ∈ Q, r ∩ vertices T = t ∧ Relation.ReflTransGen (Linked Q (vertices T)) q r) ∧
        (degree T e = 1 → ¬ IsBoundaryFace Q e) := by
  classical
  set A := vertices T with hA
  set L : Finset α → Finset α → Prop := fun r r' =>
    r ∈ Q ∧ r' ∈ Q ∧ ∃ u, u.card = 3 ∧ e ⊆ u ∧ ¬ u ⊆ A ∧ u ⊆ r ∧ u ⊆ r' with hL
  set R := (Q.filter (e ⊆ ·)).filter fun r => Relation.ReflTransGen L q r with hR
  have hec := (mem_edges.1 he).1
  have heA : e ⊆ A := edge_subset_vertices he
  have hmem : ∀ {r : Finset α}, r ∈ R ↔ r ∈ Q ∧ e ⊆ r ∧ Relation.ReflTransGen L q r := by
    intro r
    simp [hR, and_assoc]
  have hlink : ∀ r, Relation.ReflTransGen L q r → Relation.ReflTransGen (Linked Q A) q r := by
    refine fun r h => Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
    obtain ⟨ha, hb, u, hu, heu, hnA, hua, hub⟩ := hab
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < e.card)
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hnA
    exact ⟨ha, hb, u, hu, ⟨⟨x, mem_inter.2 ⟨heu hx, heA hx⟩⟩, ⟨y, mem_sdiff.2 ⟨hy, hyA⟩⟩⟩,
      hua, hub⟩
  have hqR : q ∈ R := hmem.2 ⟨hq, heq, .refl⟩
  by_cases hbad : ∃ u, IsMixedBoundaryTriangle Q A e u ∧ ∃ r ∈ R, u ⊆ r
  · obtain ⟨u, hu, r, hr, hur⟩ := hbad
    exact .inl ⟨u, hu, r, (hmem.1 hr).1, hur, hlink r (hmem.1 hr).2.2⟩
  -- the triangles of the disc at the edge are met evenly
  have hsum := two_mul_card_eq_sum_degree (R := R)
    (fun r hr => hQ.card_eq r (hmem.1 hr).1) hec fun r hr => (hmem.1 hr).2.1
  set U := (R.biUnion fun r => r.powersetCard 3).filter (e ⊆ ·) with hU
  have hout : ∀ u ∈ U, ¬ u ⊆ A → degree R u = 2 := by
    intro u hu hnA
    simp only [hU, mem_filter, mem_biUnion, mem_powersetCard] at hu
    obtain ⟨⟨r, hr, hur, hc⟩, heu⟩ := hu
    have heq' : degree R u = degree Q u := by
      refine congrArg card ?_
      ext r'
      simp only [mem_filter]
      refine ⟨fun h => ⟨(hmem.1 h.1).1, h.2⟩, fun h => ⟨hmem.2 ⟨h.1, heu.trans h.2, ?_⟩, h.2⟩⟩
      exact (hmem.1 hr).2.2.tail ⟨(hmem.1 hr).1, h.1, u, hc, heu, hnA, hur, h.2⟩
    have hpos : 0 < degree Q u := card_pos.2 ⟨r, mem_filter.2 ⟨(hmem.1 hr).1, hur⟩⟩
    have := hQ.degree_le u hc
    have h1 : degree Q u ≠ 1 := fun h1 => by
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < e.card)
      obtain ⟨y, hy, hyA⟩ := not_subset.1 hnA
      exact hbad ⟨u, ⟨hc, ⟨⟨x, mem_inter.2 ⟨heu hx, heA hx⟩⟩, ⟨y, mem_sdiff.2 ⟨hy, hyA⟩⟩⟩, heu, h1⟩,
        r, hr, hur⟩
    omega
  have hin : ∑ u ∈ U.filter (· ⊆ A), degree R u = ∑ t ∈ T.filter (e ⊆ ·), degree R t := by
    refine sum_subset_zero_on_sdiff ?_ (fun t ht => ?_) fun _ _ => rfl
    · intro u hu
      simp only [hU, mem_filter, mem_biUnion, mem_powersetCard] at hu
      obtain ⟨⟨⟨r, hr, hur, hc⟩, heu⟩, huA⟩ := hu
      obtain ⟨t, ht, hut⟩ :=
        hfull u (mem_simplices.2 ⟨card_pos.1 (by omega), r, (hmem.1 hr).1, hur⟩) huA
      obtain rfl := eq_of_subset_of_card_le hut (by rw [hT.card_eq t ht, hc])
      exact mem_filter.2 ⟨ht, heu⟩
    · simp only [mem_sdiff, mem_filter] at ht
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr htr => ht.2 ⟨?_,
        subset_vertices ht.1.1⟩)
      simp only [hU, mem_filter, mem_biUnion, mem_powersetCard]
      exact ⟨⟨r, hr, htr, hT.card_eq t ht.1.1⟩, ht.1.2⟩
  have heven : Even (∑ t ∈ T.filter (e ⊆ ·), degree R t) := by
    rw [← hin]
    rw [← sum_filter_add_sum_filter_not U (· ⊆ A) (degree R),
      sum_congr rfl (s₁ := U.filter fun u => ¬ u ⊆ A) (g := fun _ => 2) fun u hu =>
        hout u (mem_filter.1 hu).1 (mem_filter.1 hu).2, sum_const, smul_eq_mul] at hsum
    exact ⟨R.card - (U.filter fun u => ¬ u ⊆ A).card, by omega⟩
  have htq : q ∩ A ⊆ q := inter_subset_left
  have het : e ⊆ q ∩ A := subset_inter heq heA
  have hdR : ∀ t ∈ T, degree R t ≤ degree Q t ∧ degree Q t ≤ 2 := fun t ht =>
    ⟨card_le_card (filter_subset_filter _ fun r hr => (hmem.1 hr).1),
      hQ.degree_le t (hT.card_eq t ht)⟩
  have hpos : 0 < degree R (q ∩ A) := card_pos.2 ⟨q, mem_filter.2 ⟨hqR, htq⟩⟩
  -- if no other triangle of the disc is met, the class is the whole star
  have hwhole : (∀ t ∈ T, e ⊆ t → t ≠ q ∩ A → degree R t = 0) →
      degree R (q ∩ A) = degree Q (q ∩ A) ∧ degree Q (q ∩ A) = 2 ∧
        ∀ r ∈ Q, e ⊆ r → r ∈ R := by
    intro hz
    rw [sum_eq_single (q ∩ A) (fun t ht hne => hz t (mem_filter.1 ht).1 (mem_filter.1 ht).2 hne)
      (fun h => absurd (mem_filter.2 ⟨hqT, het⟩) h)] at heven
    obtain ⟨k, hk⟩ := heven
    have h2 := hdR _ hqT
    have hd : degree R (q ∩ A) = degree Q (q ∩ A) := by omega
    refine ⟨hd, by omega, fun r hr her => ?_⟩
    have hall : R.filter (q ∩ A ⊆ ·) = Q.filter (q ∩ A ⊆ ·) :=
      eq_of_subset_of_card_le (filter_subset_filter _ fun r hr => (hmem.1 hr).1) hd.ge
    have h := hQ.star_connected e (card_pos.1 (by omega)) hec.le q hq heq r hr her
    clear hr her
    induction h with
    | refl => exact hqR
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, u, hu, heu, hua, hub⟩ := hab
      by_cases huA : u ⊆ A
      · obtain ⟨t, ht, hut⟩ := hfull u (mem_simplices.2 ⟨card_pos.1 (by omega), a, ha, hua⟩) huA
        obtain rfl := eq_of_subset_of_card_le hut (by rw [hT.card_eq t ht, hu])
        by_cases htt : u = q ∩ A
        · subst htt
          exact (mem_filter.1 (hall.symm ▸ mem_filter.2 ⟨hb, hub⟩)).1
        · exact absurd (hz u ht heu htt)
            (card_pos.2 ⟨a, mem_filter.2 ⟨ih, hua⟩⟩ : 0 < degree R u).ne'
      · exact hmem.2 ⟨hb, heu.trans hub, (hmem.1 ih).2.2.tail ⟨ha, hb, u, hu, heu, huA, hua, hub⟩⟩
  refine .inr ⟨fun t ht het' => ?_, fun hd1 hb => ?_⟩
  · rcases eq_or_ne t (q ∩ A) with rfl | hne
    · exact ⟨q, hq, rfl, .refl⟩
    obtain ⟨r, hr, htr⟩ : ∃ r ∈ R, t ⊆ r := by
      by_contra h
      push Not at h
      have hz : ∀ s ∈ T, e ⊆ s → s ≠ q ∩ A → degree R s = 0 := fun s hs hes hsne => by
        obtain rfl :=
          (eq_or_eq_of_subset hT.degree_le hqT ht hs het het' hes hne.symm hec).resolve_left
          hsne
        exact card_eq_zero.2 (filter_eq_empty_iff.2 h)
      obtain ⟨-, r, hr, htr⟩ := mem_simplices.1 (hTQ t ht)
      exact h r ((hwhole hz).2.2 r hr (het'.trans htr)) htr
    obtain ⟨hrQ, her, hqr⟩ := hmem.1 hr
    refine ⟨r, hrQ, ?_, hlink r hqr⟩
    have hne' : (r ∩ A).Nonempty :=
      (card_pos.1 (by omega : 0 < e.card)).mono (subset_inter her heA)
    exact (eq_of_subset_of_card_le (subset_inter htr (subset_vertices ht))
      ((exists_triangle_of_mem hQ hT hfull hrQ hne').2.1.trans (hT.card_eq t ht).ge)).symm
  · have hsingle : ∀ t ∈ T, e ⊆ t → t = q ∩ A := fun t ht het' =>
      card_le_one.1 hd1.le t (mem_filter.2 ⟨ht, het'⟩) _ (mem_filter.2 ⟨hqT, het⟩)
    obtain ⟨-, hd2, hall⟩ := hwhole fun t ht het' hne => absurd (hsingle t ht het') hne
    obtain ⟨u, hu, heu, hdu⟩ := hb
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hdu]; simp)
    obtain ⟨hrQ, hur⟩ := mem_filter.1 hr
    have huA : u ⊆ A := by
      by_contra hnA
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < e.card)
      obtain ⟨y, hy, hyA⟩ := not_subset.1 hnA
      exact hbad ⟨u, ⟨hu, ⟨⟨x, mem_inter.2 ⟨heu hx, heA hx⟩⟩, ⟨y, mem_sdiff.2 ⟨hy, hyA⟩⟩⟩, heu,
        hdu⟩,
        r, hall r hrQ (heu.trans hur), hur⟩
    obtain ⟨t, ht, hut⟩ := hfull u (mem_simplices.2 ⟨card_pos.1 (by omega), r, hrQ, hur⟩) huA
    obtain rfl := eq_of_subset_of_card_le hut (by rw [hT.card_eq t ht, hu])
    rw [hsingle u ht heu, hd2] at hdu
    omega

include hQ hT hTQ hfull in
/-- The Euler characteristic of the frontier is one more than the signed number of interior faces
of the disc. -/
theorem eulerChar_frontier_disc :
    eulerChar (frontier Q (vertices T)) =
      (∑ c ∈ simplices T, (-1) ^ (c.card + 1) * starCount Q c) + 1 := by
  have hC : ∀ c, c ∈ simplices T ↔ c ∈ simplices Q ∧ c ⊆ vertices T := by
    refine fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨hne, t, ht, hct⟩ := mem_simplices.1 hc
      obtain ⟨-, q, hq, htq⟩ := mem_simplices.1 (hTQ t ht)
      exact ⟨mem_simplices.2 ⟨hne, q, hq, hct.trans htq⟩, hct.trans (subset_vertices ht)⟩
    · exact mem_simplices.2 ⟨(mem_simplices.1 hc.1).1, hfull c hc.1 hc.2⟩
  have hsplit : (simplices Q).filter (fun s => (s ∩ vertices T).Nonempty) =
      (simplices Q).filter (IsMixed (vertices T) ·) ∪ simplices T := by
    ext s
    simp only [mem_filter, mem_union, hC]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hs : (s \ vertices T).Nonempty
      · exact .inl ⟨h.1, h.2, hs⟩
      · exact .inr ⟨h.1, sdiff_eq_empty_iff_subset.1 (not_nonempty_iff_eq_empty.1 hs)⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, h'.1⟩
      · exact ⟨h, by rw [inter_eq_left.2 h']; exact (mem_simplices.1 h).1⟩
  have hdis : Disjoint ((simplices Q).filter (IsMixed (vertices T) ·)) (simplices T) :=
    disjoint_left.2 fun s hs hs' => by
      have := (mem_filter.1 hs).2.2
      rw [sdiff_eq_empty_iff_subset.2 ((hC s).1 hs').2] at this
      exact not_nonempty_empty this
  rw [sum_starCount hC, hsplit, eulerChar_frontier hQ.card_eq]
  simp only [alternatingCount, sum_union hdis]
  have h := alternatingCount_simplices_triangles hT.card_eq
  rw [alternatingCount, hT.eulerChar_eq] at h
  rw [h]
  ring

include hQ in
/-- At a boundary edge at most two triangles lie in a single tetrahedron. -/
theorem card_boundary_triangles_le (hec : e.card = 2) (hes : e ∈ simplices Q)
    (hb : IsBoundaryFace Q e)
    {B : Finset (Finset α)} (hB : ∀ u ∈ B, u.card = 3 ∧ e ⊆ u ∧ degree Q u = 1) :
    B.card ≤ 2 := by
  refine le_of_le_of_eq (card_le_card fun u hu => ?_)
    (hQ.card_boundary_triangles_at hec hes hb)
  obtain ⟨hc, heu, hd⟩ := hB u hu
  obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hd]; simp)
  simp only [mem_filter, mem_biUnion, mem_powersetCard]
  exact ⟨⟨⟨r, (mem_filter.1 hr).1, (mem_filter.1 hr).2, hc⟩, heu⟩, hd⟩

include hQ hT hTQ hfull in
/-- If the disc lies in the boundary or meets it in its rim only, a component of the frontier is a
disc which shares no vertex with the other components and whose rim runs over that of the given
disc, once over each edge. -/
theorem exists_isDisc_frontier
    (hbd : (∀ c ∈ simplices T, IsBoundaryFace Q c ↔ c ∈ simplices (boundary T)) ∨
      ∀ t ∈ T, degree Q t = 1) :
    ∃ D, IsSaturated (frontier Q (vertices T)) D ∧ IsDisc D ∧
      (∀ X ∈ boundary D, ∃ e ∈ boundary T, X.image Prod.fst ⊆ e) ∧
        ∀ e ∈ boundary T, ∃! X, X ∈ boundary D ∧ X.image Prod.fst = e := by
  have h4 := hQ.card_eq
  set A := vertices T with hA
  set S := frontier Q A with hS
  have hSurf : IsSurface S := isSurface_frontier hQ
  have hsimp : ∀ {c t : Finset α}, t ∈ T → c ⊆ t → c.Nonempty → c ∈ simplices Q :=
    fun {c t} ht hct hne => by
      obtain ⟨-, q, hq, htq⟩ := mem_simplices.1 (hTQ t ht)
      exact mem_simplices.2 ⟨hne, q, hq, hct.trans htq⟩
  have hedge : ∀ {e : Finset α}, e ∈ edges T → e ∈ simplices Q ∧ e ∈ simplices T ∧ e.card = 2 :=
    fun {e} he => by
      obtain ⟨hc, t, ht, het⟩ := mem_edges.1 he
      exact ⟨hsimp ht het (card_pos.1 (by omega)),
        mem_simplices.2 ⟨card_pos.1 (by omega), t, ht, het⟩, hc⟩
  have hnotA : ∀ {c u : Finset α}, IsMixedBoundaryTriangle Q A c u → ∀ t ∈ T, u ≠ t :=
    fun {c u} hu t ht he => by
      have := hu.2.1.2
      rw [sdiff_eq_empty_iff_subset.2 (he ▸ subset_vertices ht)] at this
      exact not_nonempty_empty this
  have hrimbd : ∀ e ∈ boundary T, IsBoundaryFace Q e := by
    intro e he
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    rcases hbd with h | h
    · exact (h e (hedge (boundary_subset_edges he)).2.1).2
        (mem_simplices.2 ⟨card_pos.1 (by omega), e, he, subset_rfl⟩)
    · exact ⟨t, hT.card_eq t ht, het, h t ht⟩
  -- no mixed boundary triangle at an interior edge of the disc
  have hint : ∀ e ∈ interior T, ∀ u, ¬ IsMixedBoundaryTriangle Q A e u := by
    intro e he u hu
    obtain ⟨heE, heB⟩ := mem_sdiff.1 he
    obtain ⟨hes, heT, hec⟩ := hedge heE
    rcases hbd with h | h
    · obtain ⟨-, e', he', hee'⟩ := mem_simplices.1 ((h e heT).1 ⟨u, hu.1, hu.2.2.1, hu.2.2.2⟩)
      rw [eq_of_subset_of_card_le hee'
        (by rw [hec, (mem_edges.1 (boundary_subset_edges he')).1])] at heB
      exact heB he'
    · have hle := card_boundary_triangles_le hQ hec hes ⟨u, hu.1, hu.2.2.1, hu.2.2.2⟩
        (B := insert u (T.filter (e ⊆ ·))) fun w hw => by
          rcases mem_insert.1 hw with rfl | hw
          · exact ⟨hu.1, hu.2.2.1, hu.2.2.2⟩
          · exact ⟨hT.card_eq w (mem_filter.1 hw).1, (mem_filter.1 hw).2, h w (mem_filter.1 hw).1⟩
      rw [card_insert_of_notMem fun hm => hnotA hu u (mem_filter.1 hm).1 rfl, ← degree,
        degree_eq_two hT.degree_le he] at hle
      omega
  -- moving along the disc
  have hmove : ∀ q ∈ Q, q ∩ A ∈ T → ∀ t ∈ T,
      ∃ r ∈ Q, r ∩ A = t ∧ Relation.ReflTransGen (Linked Q A) q r := by
    intro q hq hqT t ht
    have h := hT.connected.2 _ hqT t ht
    clear ht
    induction h with
    | refl => exact ⟨q, hq, rfl, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨r, hr, hra, hqr⟩ := ih
      obtain ⟨ha, hb, e, he, -, hea, heb⟩ := hab
      rcases eq_or_ne a b with rfl | hne
      · exact ⟨r, hr, hra, hqr⟩
      have hei := mem_interior_of_ne ha hb hea heb hne (mem_edges.1 he).1
      rcases exists_linked_across hQ hT hTQ hfull hr he (hra ▸ ha)
        (hea.trans (hra ▸ inter_subset_left)) with ⟨u, hu, -⟩ | ⟨h, -⟩
      · exact absurd hu (hint e hei u)
      · obtain ⟨r', hr', hr'b, hrr'⟩ := h b hb heb
        exact ⟨r', hr', hr'b, hqr.trans hrr'⟩
  have hreach : ∀ Y ∈ S, ∀ t ∈ T, ∃ q ∈ Q, q ∩ A = t ∧ ∀ Y' ∈ cells A q,
      Relation.ReflTransGen (Adj S fun _ => True) Y Y' := by
    intro Y hY t ht
    obtain ⟨p, hp, hYp⟩ := mem_frontier.1 hY
    obtain ⟨q, hq, hpq, hqT⟩ := exists_linked_top hQ hT hTQ hfull hp (mem_cells hYp).2.2
    obtain ⟨r, hr, hrt, hqr⟩ := hmove q hq hqT t ht
    exact ⟨r, hr, hrt,
      fun Y' hY' => reflTransGen_adj_of_linked h4 hp (hpq.trans hqr) hYp hY'⟩
  -- every component meets the cut over each rim edge
  have hrim : ∀ q ∈ Q, q ∩ A ∈ T → ∀ Y ∈ cells A q, ∀ e ∈ boundary T,
      ∃ u, IsMixedBoundaryTriangle Q A e u ∧ grid A u ∈ boundary (component S Y) := by
    intro q hq hqT Y hY e he
    have heE := boundary_subset_edges he
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 heE
    obtain ⟨r, hr, hrt, hqr⟩ := hmove q hq hqT t ht
    rcases exists_linked_across hQ hT hTQ hfull hr heE (hrt ▸ ht)
      (het.trans (hrt ▸ inter_subset_left)) with ⟨u, hu, r', hr', hur', hrr'⟩ | ⟨-, h⟩
    · refine ⟨u, hu, (hSurf.isSaturated_component Y).mem_boundary_iff.2
        ⟨(mem_boundary_frontier h4).2 ⟨u, hu.1, hu.2.1, hu.2.2.2, rfl⟩, ?_⟩⟩
      obtain ⟨Z, ⟨hZ, hsub⟩, -⟩ := existsUnique_cell_superset (h4 r' hr') hu.1 hur' hu.2.1
      exact mem_edges.2 ⟨(card_grid_of_card_three hu.1 hu.2.1).1, Z,
        mem_component.2 ⟨mem_frontier.2 ⟨r', hr', hZ⟩,
          reflTransGen_adj_of_linked h4 hq (hqr.trans hrr') hY hZ⟩, hsub⟩
    · exact absurd (hrimbd e he) (h (mem_boundary.1 he).2)
  have hfst : ∀ {u : Finset α}, IsMixed A u → (grid A u).image Prod.fst = u ∩ A :=
    fun {u} hu => product_image_fst hu.2
  have hfst_e : ∀ {e u : Finset α}, e ∈ edges T → IsMixedBoundaryTriangle Q A e u →
      u ∩ A = e := fun {e u} he hu => by
    refine (eq_of_subset_of_card_le (subset_inter hu.2.2.1 (edge_subset_vertices he)) ?_).symm
    have := card_inter_add_card_sdiff' A u
    have : 0 < (u \ A).card := hu.2.1.2.card_pos
    have : u.card = 3 := hu.1
    rw [(mem_edges.1 he).1, ← hA]
    omega
  -- a first component
  obtain ⟨t₀, ht₀⟩ := hT.connected.1
  obtain ⟨-, q₀, hq₀, ht₀q⟩ := mem_simplices.1 (hTQ t₀ ht₀)
  have hne₀ : (q₀ ∩ A).Nonempty :=
    (card_pos.1 (by rw [hT.card_eq t₀ ht₀]; norm_num)).mono
      (subset_inter ht₀q (subset_vertices ht₀))
  have htop : ∀ q ∈ Q, t₀ ⊆ q → q ∩ A = t₀ := fun q hq htq => by
    have hne : (q ∩ A).Nonempty :=
      (card_pos.1 (by rw [hT.card_eq t₀ ht₀]; norm_num)).mono
        (subset_inter htq (subset_vertices ht₀))
    exact (eq_of_subset_of_card_le (subset_inter htq (subset_vertices ht₀))
      ((exists_triangle_of_mem hQ hT hfull hq hne).2.1.trans (hT.card_eq t₀ ht₀).ge)).symm
  have hcell : ∀ q ∈ Q, t₀ ⊆ q → ∃ Y, Y ∈ cells A q := fun q hq htq => by
    have hm : IsMixed A q := by
      refine (exists_triangle_of_mem hQ hT hfull hq ?_).2.2.1
      exact htop q hq htq ▸ card_pos.1 (by rw [hT.card_eq t₀ ht₀]; norm_num)
    exact card_pos.1 (by rcases card_cells (h4 q hq) hm with h | h <;> omega)
  obtain ⟨Y₀, hY₀⟩ := hcell q₀ hq₀ ht₀q
  set D := component S Y₀ with hD
  have hDsat : IsSaturated S D := hSurf.isSaturated_component Y₀
  have hDconn : IsConnected D := isConnected_component (mem_frontier.2 ⟨q₀, hq₀, hY₀⟩)
  have hDsurf : IsSurface D := hDsat.isSurface hSurf
  have hrimD := hrim q₀ hq₀ (htop q₀ hq₀ ht₀q ▸ ht₀) Y₀ hY₀
  have hDbd : (boundary D).Nonempty := by
    obtain ⟨e, he⟩ := hT.boundary_nonempty
    obtain ⟨u, -, hu⟩ := hrimD e he
    exact ⟨_, hu⟩
  have hχS : eulerChar S = (∑ c ∈ simplices T, (-1) ^ (c.card + 1) * starCount Q c) + 1 :=
    eulerChar_frontier_disc hQ hT hTQ hfull
  have hc3 : ∀ c ∈ simplices T, c ∈ simplices Q ∧ c.card ≤ 3 := fun c hc => by
    obtain ⟨hne, t, ht, hct⟩ := mem_simplices.1 hc
    exact ⟨hsimp ht hct hne, hT.card_eq t ht ▸ card_le_card hct⟩
  -- every triangle of the frontier is joined to the cut through one of the tetrahedra at `t₀`
  have hjoin : ∀ Y ∈ S, ∃ q ∈ Q, t₀ ⊆ q ∧ ∀ Y' ∈ cells A q,
      Relation.ReflTransGen (Adj S fun _ => True) Y Y' := fun Y hY => by
    obtain ⟨q, hq, hqt, h⟩ := hreach Y hY t₀ ht₀
    exact ⟨q, hq, hqt ▸ inter_subset_left, h⟩
  obtain ⟨hDχ, huniq⟩ : eulerChar D = 1 ∧ ∀ e ∈ boundary T, ∀ u u',
      IsMixedBoundaryTriangle Q A e u → IsMixedBoundaryTriangle Q A e u' →
      grid A u ∈ boundary D → grid A u' ∈ boundary D → u = u' := by
    rcases hbd with h | h
    · -- the disc meets the boundary in its rim
      have hd₀ : degree Q t₀ = 2 := by
        have hpos : 0 < degree Q t₀ := card_pos.2 ⟨q₀, mem_filter.2 ⟨hq₀, ht₀q⟩⟩
        have := hQ.degree_le t₀ (hT.card_eq t₀ ht₀)
        have : degree Q t₀ ≠ 1 := fun h1 => by
          obtain ⟨-, e, he, hte⟩ := mem_simplices.1 ((h t₀ (mem_simplices.2
            ⟨card_pos.1 (by rw [hT.card_eq t₀ ht₀]; norm_num), t₀, ht₀, subset_rfl⟩)).1
              ⟨t₀, hT.card_eq t₀ ht₀, subset_rfl, h1⟩)
          have := card_le_card hte
          rw [hT.card_eq t₀ ht₀, (mem_edges.1 (boundary_subset_edges he)).1] at this
          omega
        omega
      obtain ⟨q₁, hq₁', hne⟩ := exists_mem_ne (s := Q.filter (t₀ ⊆ ·))
        (by rw [← degree, hd₀]; norm_num) q₀
      obtain ⟨hq₁, ht₁q⟩ := mem_filter.1 hq₁'
      obtain ⟨Y₁, hY₁⟩ := hcell q₁ hq₁ ht₁q
      have hcases : ∀ Y ∈ S, Y ∈ D ∨ Y ∈ component S Y₁ := by
        intro Y hY
        obtain ⟨q, hq, htq, hY'⟩ := hjoin Y hY
        have : ({q₀, q₁} : Finset (Finset α)) = Q.filter (t₀ ⊆ ·) :=
          eq_of_subset_of_card_le (by simp [insert_subset_iff, hq₀, ht₀q, hq₁, ht₁q])
            (by rw [← degree, hd₀, card_pair hne.symm])
        have hq' : q ∈ ({q₀, q₁} : Finset (Finset α)) := this ▸ mem_filter.2 ⟨hq, htq⟩
        simp only [mem_insert, mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact .inl (mem_component.2 ⟨hY, reflTransGen_adj_symm (hY' Y₀ hY₀)⟩)
        · exact .inr (mem_component.2 ⟨hY, reflTransGen_adj_symm (hY' Y₁ hY₁)⟩)
      have hsum : (∑ c ∈ simplices T, (-1) ^ (c.card + 1) * starCount Q c) = 1 := by
        have hterm : ∀ c ∈ simplices T, (-1) ^ (c.card + 1) * starCount Q c =
            (if c ∈ simplices (boundary T) then (-1 : ℤ) ^ c.card else 0) + -(-1) ^ c.card := by
          intro c hc
          obtain ⟨hcQ, hcc⟩ := hc3 c hc
          split_ifs with hcb
          · rw [hQ.starCount_eq_zero hcQ hcc ((h c hc).2 hcb)]
            ring
          · rw [hQ.starCount_eq_one hcQ hcc fun hb => hcb ((h c hc).1 hb)]
            ring
        have hsub : (simplices T).filter (· ∈ simplices (boundary T)) = simplices (boundary T) := by
          refine (filter_mem_eq_inter).trans (inter_eq_right.2 fun c hc => ?_)
          obtain ⟨hne, e, he, hce⟩ := mem_simplices.1 hc
          obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
          exact mem_simplices.2 ⟨hne, t, ht, hce.trans het⟩
        rw [sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib, ← sum_filter, hsub,
          ← alternatingCount, ← alternatingCount,
          alternatingCount_simplices_edges fun e he => (mem_edges.1 (boundary_subset_edges he)).1,
          alternatingCount_simplices_triangles hT.card_eq, hT.card_vertices_boundary_eq,
          hT.eulerChar_eq]
        ring
      have hle := eulerChar_le hDsurf.card_eq hDsurf.degree_le hDconn
      rw [if_pos hDbd] at hle
      have hY₁D : Y₁ ∉ D := fun h₁ => by
        have : D = S := hDsat.1.antisymm fun Y hY => (hcases Y hY).elim id fun h' =>
          mem_component.2 ⟨hY, (mem_component.1 h₁).2.trans (mem_component.1 h').2⟩
        rw [this, hχS, hsum] at hle
        omega
      have hdiff : S \ D = component S Y₁ := by
        ext Y
        rw [mem_sdiff]
        refine ⟨fun hY => (hcases Y hY.1).resolve_left hY.2, fun hY =>
          ⟨(mem_component.1 hY).1, fun hYD => hY₁D ?_⟩⟩
        exact mem_component.2 ⟨mem_frontier.2 ⟨q₁, hq₁, hY₁⟩,
          (mem_component.1 hYD).2.trans (reflTransGen_adj_symm (mem_component.1 hY).2)⟩
      have h1sat := hSurf.isSaturated_component Y₁
      have h1bd : (boundary (component S Y₁)).Nonempty := by
        obtain ⟨e, he⟩ := hT.boundary_nonempty
        obtain ⟨u, -, hu⟩ := hrim q₁ hq₁ (htop q₁ hq₁ ht₁q ▸ ht₀) Y₁ hY₁ e he
        exact ⟨_, hu⟩
      have h1 := h1sat.isSurface hSurf
      have hle₁ := eulerChar_le h1.card_eq h1.degree_le
        (isConnected_component (mem_frontier.2 ⟨q₁, hq₁, hY₁⟩))
      rw [if_pos h1bd] at hle₁
      have hadd := hDsat.eulerChar_add
      rw [hdiff, hχS, hsum] at hadd
      refine ⟨by omega, fun e he u u' hu hu' huD hu'D => by_contra fun huu => ?_⟩
      obtain ⟨v, hv, hvD⟩ := hrim q₁ hq₁ (htop q₁ hq₁ ht₁q ▸ ht₀) Y₁ hY₁ e he
      have hout : ∀ {w : Finset α}, grid A w ∈ boundary D → w ≠ v := by
        rintro w hwD rfl
        obtain ⟨-, Z, hZ, hsub⟩ := mem_edges.1 (h1sat.mem_boundary_iff.1 hvD).2
        exact (mem_sdiff.1 (hdiff ▸ hZ)).2
          (hDsat.mem_of_subset (hDsat.mem_boundary_iff.1 hwD).2 (h1sat.1 hZ) hsub)
      have hle := card_boundary_triangles_le hQ (hedge (boundary_subset_edges he)).2.2
        (hedge (boundary_subset_edges he)).1 (hrimbd e he) (B := {u, u', v}) fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [⟨hu.1, hu.2.2.1, hu.2.2.2⟩, ⟨hu'.1, hu'.2.2.1, hu'.2.2.2⟩,
            ⟨hv.1, hv.2.2.1, hv.2.2.2⟩]
      rw [card_eq_three.2 ⟨u, u', v, huu, hout huD, hout hu'D, rfl⟩] at hle
      omega
    · -- the disc lies in the boundary
      have hsum : (∑ c ∈ simplices T, (-1) ^ (c.card + 1) * starCount Q c) = 0 := by
        refine sum_eq_zero fun c hc => ?_
        obtain ⟨-, t, ht, hct⟩ := mem_simplices.1 hc
        rw [hQ.starCount_eq_zero (hc3 c hc).1 (hc3 c hc).2 ⟨t, hT.card_eq t ht, hct, h t ht⟩,
          mul_zero]
      have hDS : D = S := hDsat.1.antisymm fun Y hY => by
        obtain ⟨q, hq, htq, hY'⟩ := hjoin Y hY
        obtain rfl : q = q₀ := card_le_one.1 (h t₀ ht₀).le q (mem_filter.2 ⟨hq, htq⟩) q₀
          (mem_filter.2 ⟨hq₀, ht₀q⟩)
        exact mem_component.2 ⟨hY, reflTransGen_adj_symm (hY' Y₀ hY₀)⟩
      refine ⟨by rw [hDS, hχS, hsum]; ring, fun e he u u' hu hu' _ _ => by_contra fun huu => ?_⟩
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
      have hle := card_boundary_triangles_le hQ (hedge (boundary_subset_edges he)).2.2
        (hedge (boundary_subset_edges he)).1 (hrimbd e he) (B := {u, u', t}) fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [⟨hu.1, hu.2.2.1, hu.2.2.2⟩, ⟨hu'.1, hu'.2.2.1, hu'.2.2.2⟩,
            ⟨hT.card_eq w ht, het, h w ht⟩]
      rw [card_eq_three.2 ⟨u, u', t, huu, hnotA hu t ht, hnotA hu' t ht, rfl⟩] at hle
      omega
  have hdisc : IsDisc D := ⟨hDsurf, hDconn, hDbd, hDχ⟩
  have hform : ∀ X ∈ boundary D, ∃ u, u.card = 3 ∧ IsMixed A u ∧ degree Q u = 1 ∧ X = grid A u :=
    fun X hX => (mem_boundary_frontier h4).1 (hDsat.mem_boundary_iff.1 hX).1
  -- an edge of the rim lies over a vertex or over an edge of the rim
  have htwo : ∀ X ∈ boundary D, (X.image Prod.fst).card ≤ 1 ∨ X.image Prod.fst ∈ boundary T := by
    intro X hX
    obtain ⟨u, hu, hm, hdu, rfl⟩ := hform X hX
    rw [hfst hm]
    rcases Nat.lt_or_ge (u ∩ A).card 2 with h | h
    · exact .inl (by omega)
    have hc : (u ∩ A).card = 2 := by
      have := card_inter_add_card_sdiff' A u
      have := hm.2.card_pos
      omega
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hdu]; simp)
    obtain ⟨t, ht, hut⟩ := hfull (u ∩ A)
      (mem_simplices.2 ⟨hm.1, r, (mem_filter.1 hr).1, inter_subset_left.trans (mem_filter.1 hr).2⟩)
      inter_subset_right
    have heE : u ∩ A ∈ edges T := mem_edges.2 ⟨hc, t, ht, hut⟩
    refine .inr (by_contra fun hb => hint _ (mem_sdiff.2 ⟨heE, hb⟩) u ?_)
    exact ⟨hu, hm, inter_subset_left, hdu⟩
  refine ⟨D, hDsat, hdisc, fun X hX => ?_, fun e he => ?_⟩
  · set A₀ := (vertices (boundary D)).filter fun p => p.1 ∈ vertices (boundary T) with hA₀
    have hclosed : ∀ X ∈ boundary D, ∀ a ∈ X, ∀ b ∈ X, a ∈ A₀ → b ∈ A₀ := by
      intro X hX a ha b hb haA
      refine mem_filter.2 ⟨mem_vertices.2 ⟨X, hX, hb⟩, ?_⟩
      rcases htwo X hX with h | h
      · rw [card_le_one.1 h b.1 (mem_image_of_mem _ hb) a.1 (mem_image_of_mem _ ha)]
        exact (mem_filter.1 haA).2
      · exact mem_vertices.2 ⟨_, h, mem_image_of_mem _ hb⟩
    have hall : A₀ = vertices (boundary D) := by
      refine hdisc.eq_vertices_boundary (filter_subset _ _) hclosed ?_
      obtain ⟨e, he⟩ := hT.boundary_nonempty
      obtain ⟨u, hu, huD⟩ := hrimD e he
      obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (grid A u).card by
        rw [(card_grid_of_card_three hu.1 hu.2.1).1]; norm_num)
      refine ⟨p, mem_filter.2 ⟨mem_vertices.2 ⟨_, huD, hp⟩, mem_vertices.2 ⟨e, he, ?_⟩⟩⟩
      rw [← hfst_e (boundary_subset_edges he) hu, ← hfst hu.2.1]
      exact mem_image_of_mem _ hp
    rcases htwo X hX with h | h
    · obtain ⟨p, hp⟩ := card_pos.1
        (show 0 < X.card by rw [(mem_edges.1 (boundary_subset_edges hX)).1]; norm_num)
      have hpA : p ∈ A₀ := hall ▸ mem_vertices.2 ⟨X, hX, hp⟩
      obtain ⟨e, he, hpe⟩ := mem_vertices.1 (mem_filter.1 hpA).2
      refine ⟨e, he, fun a ha => ?_⟩
      rwa [card_le_one.1 h a ha p.1 (mem_image_of_mem _ hp)]
    · exact ⟨_, h, subset_rfl⟩
  · obtain ⟨u, hu, huD⟩ := hrimD e he
    refine ⟨grid A u, ⟨huD, (hfst hu.2.1).trans (hfst_e (boundary_subset_edges he) hu)⟩, ?_⟩
    rintro X ⟨hX, hXe⟩
    obtain ⟨w, hw, hm, hdw, rfl⟩ := hform X hX
    rw [hfst hm] at hXe
    rw [huniq e he w u ⟨hw, hm, hXe ▸ inter_subset_left, hdw⟩ hu hX huD]

end Disc

end Canon.TriangleSurface
