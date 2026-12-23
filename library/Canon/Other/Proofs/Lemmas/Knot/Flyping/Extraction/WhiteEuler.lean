import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface

/-!
# The Euler characteristic of the white surface

The vertical arcs of a reduced frame have no common points, and two white faces share just the
arcs of the crossings at both of them. Each face is a disc, so the Euler characteristic of the
white surface is the number of white faces less that of crossings.

## Main results

* `Canon.Flyping.FrameCells.eq_of_axis_eq`
* `Canon.Flyping.FrameCells.eulerChar_whiteTriangles`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {S : FrameCells F E}

/-- An edge of a vertical arc is on the boundary of the white faces at its crossing. -/
private theorem mem_boundary_of_axis {c : C} {e : Finset E}
    (he : e ∈ chainEdges (S.axis c) (S.axisLength c)) (b : Bool) :
    e ∈ boundary (S.white (c, b)) := by
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, b) e he).symm ▸ Nat.one_pos)
  obtain ⟨htw, het⟩ := mem_filter.1 ht
  exact mem_boundary.2 ⟨mem_edges.2 ⟨card_of_mem_chainEdges (S.axis_injOn c) he, t, htw, het⟩,
    S.card_white_axis (c, b) e he⟩

/-- Round an inner point of a vertical arc the boundary edges of a white face at the crossing are
those of the arc. -/
private theorem mem_axis_of_boundary {c : C} {i : ℕ} (h0 : 0 < i) (hn : i < S.axisLength c)
    {b : Bool} {e : Finset E} (he : e ∈ boundary (S.white (c, b))) (hv : S.axis c i ∈ e) :
    e ∈ chainEdges (S.axis c) (S.axisLength c) := by
  have m₁ : ({S.axis c (i - 1), S.axis c (i - 1 + 1)} : Finset E) ∈
      chainEdges (S.axis c) (S.axisLength c) := mem_image_of_mem _ (mem_range.2 (by omega))
  have m₂ : ({S.axis c i, S.axis c (i + 1)} : Finset E) ∈
      chainEdges (S.axis c) (S.axisLength c) := mem_image_of_mem _ (mem_range.2 hn)
  rw [show i - 1 + 1 = i by omega] at m₁
  have hne : ({S.axis c (i - 1), S.axis c i} : Finset E) ≠ {S.axis c i, S.axis c (i + 1)} := by
    intro h
    have hmem : S.axis c (i - 1) ∈ ({S.axis c i, S.axis c (i + 1)} : Finset E) :=
      h ▸ mem_insert_self _ _
    rcases mem_insert.1 hmem with h | h
    · have := S.axis_injOn c (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hn.le) h
      omega
    · have := S.axis_injOn c (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega))
        (mem_singleton.1 h)
      omega
  have h2 := (S.isDisc_white (c, b)).toIsSurface.card_boundary_eq_two (v := S.axis c i)
    (mem_vertices.2 ⟨e, he, hv⟩)
  have hsub : ({{S.axis c (i - 1), S.axis c i}, {S.axis c i, S.axis c (i + 1)}} :
      Finset (Finset E)) ⊆ (boundary (S.white (c, b))).filter (S.axis c i ∈ ·) := by
    simp [insert_subset_iff, mem_boundary_of_axis m₁, mem_boundary_of_axis m₂]
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hne])
  have := heq.symm ▸ mem_filter.2 ⟨he, hv⟩
  rcases mem_insert.1 this with h | h
  exacts [h ▸ m₁, mem_singleton.1 h ▸ m₂]

/-- Round an inner point of a vertical arc there are only the two white faces at the crossing. -/
private theorem exists_white_of_mem {c : C} {i : ℕ} (h0 : 0 < i) (hn : i < S.axisLength c)
    {t : Finset E} (ht : t ∈ S.whiteTriangles) (hv : S.axis c i ∈ t) :
    ∃ b, t ∈ S.white (c, b) := by
  obtain ⟨e, -, hve, htri⟩ := exists_white_at_axis (S := S) hn.le
  obtain ⟨s, hs, hes⟩ := htri false
  have hpath := isSurface_whiteTriangles.star_connected (S.axis c i) s
    (mem_whiteTriangles.2 ⟨_, hs⟩) (hes hve) t ht hv
  clear ht hv
  induction hpath with
  | refl => exact ⟨false, hs⟩
  | @tail a a' _ haa ih =>
    obtain ⟨b, ha⟩ := ih
    obtain ⟨-, ha', g, hg, hvg, hga, hga'⟩ := haa
    have hgb : g ∈ edges (S.white (c, b)) := mem_edges.2 ⟨(mem_edges.1 hg).1, a, ha, hga⟩
    by_cases hb : g ∈ boundary (S.white (c, b))
    · have hax := mem_axis_of_boundary h0 hn hb hvg
      obtain ⟨k, hk⟩ := mem_whiteTriangles.1 ha'
      obtain ⟨b', hb' | hb'⟩ :=
        S.exists_of_mem_axis c g hax a' ((S.mem_triangles a').2 (.inl ⟨k, hk⟩)) hga'
      exacts [⟨b', hb'⟩, absurd hb' (disjoint_left.1 (S.disjoint_white_black k _) hk)]
    · have h2 : degree (S.white (c, b)) g = 2 :=
        degree_eq_two (S.isDisc_white (c, b)).degree_le (mem_sdiff.2 ⟨hgb, hb⟩)
      have hsub : (S.white (c, b)).filter (g ⊆ ·) ⊆ S.whiteTriangles.filter (g ⊆ ·) := fun u hu =>
        mem_filter.2 ⟨mem_whiteTriangles.2 ⟨_, (mem_filter.1 hu).1⟩, (mem_filter.1 hu).2⟩
      have hle : degree S.whiteTriangles g ≤ 2 := isSurface_whiteTriangles.degree_le g hg
      have heq := eq_of_subset_of_card_le hsub (hle.trans h2.ge)
      exact ⟨b, (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨ha', hga'⟩ :
        a' ∈ (S.white (c, b)).filter (g ⊆ ·))).1⟩

/-- An inner point of a vertical arc is on no other one. -/
private theorem eq_of_inner_axis {c c' : C} {i j : ℕ} (h0 : 0 < i) (hn : i < S.axisLength c)
    (hj : j ≤ S.axisLength c') (h : S.axis c i = S.axis c' j) : c' = c := by
  obtain ⟨e, he, hje⟩ : ∃ e ∈ chainEdges (S.axis c') (S.axisLength c'), S.axis c' j ∈ e := by
    have := S.axisLength_pos c'
    rcases Nat.lt_or_ge j (S.axisLength c') with hlt | hge
    · exact ⟨_, mem_image_of_mem _ (mem_range.2 hlt), by simp⟩
    · exact ⟨_, mem_image_of_mem _ (mem_range.2 (Nat.sub_lt this one_pos)), by
        rw [show S.axisLength c' - 1 + 1 = j by omega]; simp⟩
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c', false) e he).symm ▸ Nat.one_pos)
  obtain ⟨ht, het⟩ := mem_filter.1 ht
  obtain ⟨b, hb⟩ := exists_white_of_mem h0 hn (mem_whiteTriangles.2 ⟨_, ht⟩) (h ▸ het hje)
  have hbd := mem_boundary_of_axis he false
  rw [white_eq (S.white_apart _ _ t ht hb)] at hbd
  exact S.eq_of_mem_axis c' c e he (mem_axis_of_boundary h0 hn hbd (h ▸ hje))

/-- The edge of the link of `k` at one of its ends. -/
private theorem exists_link_edge_at {k : C × Bool} {v : E}
    (h : v = S.link k 0 ∨ v = S.link k (S.linkLength k)) :
    ∃ e ∈ chainEdges (S.link k) (S.linkLength k), v ∈ e := by
  have := S.linkLength_pos k
  rcases h with rfl | rfl
  · exact ⟨_, mem_image_of_mem _ (mem_range.2 this), by simp⟩
  · exact ⟨_, mem_image_of_mem _ (mem_range.2 (Nat.sub_lt this one_pos)), by
      rw [show S.linkLength k - 1 + 1 = S.linkLength k by omega]; simp⟩

/-- **The vertical arcs** of a reduced frame have no common points. -/
theorem eq_of_axis_eq (hred : F.IsReduced) {c c' : C} {i j : ℕ} (hi : i ≤ S.axisLength c)
    (hj : j ≤ S.axisLength c') (h : S.axis c i = S.axis c' j) : c = c' := by
  rcases (show i = 0 ∨ i = S.axisLength c ∨ (0 < i ∧ i < S.axisLength c) by omega) with
    hi' | hi' | ⟨h0, hn⟩
  rotate_left 2
  · exact (eq_of_inner_axis h0 hn hj h).symm
  all_goals rcases (show j = 0 ∨ j = S.axisLength c' ∨ (0 < j ∧ j < S.axisLength c') by omega) with
    hj' | hj' | ⟨h0, hn⟩
  all_goals try exact eq_of_inner_axis h0 hn hi h.symm
  all_goals
    -- at an end there would be three edges of the link
    by_contra hne
    set v := S.axis c i with hv
    obtain ⟨k₁, k₂, k₃, h₁₂, h₁₃, h₂₃, hk₁, hk₂, hk₃⟩ : ∃ k₁ k₂ k₃ : C × Bool,
        k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ (v = S.link k₁ 0 ∨ v = S.link k₁ (S.linkLength k₁)) ∧
        (v = S.link k₂ 0 ∨ v = S.link k₂ (S.linkLength k₂)) ∧
        (v = S.link k₃ 0 ∨ v = S.link k₃ (S.linkLength k₃)) := by
      have hlen : ∀ {k}, S.link k 0 = v → S.link k (S.linkLength k) = v → False :=
        fun {k} h₀ hl => (S.linkLength_pos k).ne
          (S.link_injOn k (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl)
            (h₀.trans hl.symm))
      have first : ∀ {d : C} {l : ℕ}, l = 0 → S.axis d l = v → ∀ b, S.link (d, b) 0 = v :=
        fun hl hd b => by rw [S.link_zero, ← hl]; exact hd
      have last : ∀ {d : C} {l : ℕ}, l = S.axisLength d → S.axis d l = v →
          ∀ b, S.link (F.under.symm (d, b)) (S.linkLength (F.under.symm (d, b))) = v :=
        fun hl hd b => by rw [S.link_last, Equiv.apply_symm_apply, ← hl]; exact hd
      first
      | exact ⟨(c, false), (c, true), (c', false), by simp, by simp [hne], by simp [hne],
          .inl (first hi' rfl _).symm, .inl (first hi' rfl _).symm,
          .inl (first hj' h.symm _).symm⟩
      | exact ⟨(c, false), (c, true), F.under.symm (c', false), by simp,
          fun e => hlen (first hi' rfl false) (e ▸ last hj' h.symm false),
          fun e => hlen (first hi' rfl true) (e ▸ last hj' h.symm false),
          .inl (first hi' rfl _).symm, .inl (first hi' rfl _).symm,
          .inr (last hj' h.symm _).symm⟩
      | exact ⟨F.under.symm (c, false), F.under.symm (c, true), (c', false), by simp,
          fun e => hlen (first hj' h.symm false) (e ▸ last hi' rfl false),
          fun e => hlen (first hj' h.symm false) (e ▸ last hi' rfl true),
          .inr (last hi' rfl _).symm, .inr (last hi' rfl _).symm,
          .inl (first hj' h.symm _).symm⟩
      | exact ⟨F.under.symm (c, false), F.under.symm (c, true), F.under.symm (c', false), by simp,
          by simp [hne], by simp [hne],
          .inr (last hi' rfl _).symm, .inr (last hi' rfl _).symm,
          .inr (last hj' h.symm _).symm⟩
    obtain ⟨e₁, he₁, hv₁⟩ := exists_link_edge_at hk₁
    obtain ⟨e₂, he₂, hv₂⟩ := exists_link_edge_at hk₂
    obtain ⟨e₃, he₃, hv₃⟩ := exists_link_edge_at hk₃
    have hsub : ({e₁, e₂, e₃} : Finset (Finset E)) ⊆
        (boundary S.whiteTriangles).filter (v ∈ ·) := by
      simp [insert_subset_iff, mem_boundary_whiteTriangles hred, hv₁, hv₂, hv₃,
        show ∃ k, e₁ ∈ chainEdges (S.link k) (S.linkLength k) from ⟨_, he₁⟩,
        show ∃ k, e₂ ∈ chainEdges (S.link k) (S.linkLength k) from ⟨_, he₂⟩,
        show ∃ k, e₃ ∈ chainEdges (S.link k) (S.linkLength k) from ⟨_, he₃⟩]
    have hne₁ : e₁ ≠ e₂ := fun e => h₁₂ (S.eq_of_mem_link _ _ e₁ he₁ (e ▸ he₂))
    have hne₂ : e₁ ≠ e₃ := fun e => h₁₃ (S.eq_of_mem_link _ _ e₁ he₁ (e ▸ he₃))
    have hne₃ : e₂ ≠ e₃ := fun e => h₂₃ (S.eq_of_mem_link _ _ e₂ he₂ (e ▸ he₃))
    have := card_le_card hsub
    rw [isSurface_whiteTriangles.card_boundary_eq_two (mem_vertices.2 ⟨e₁,
      (mem_boundary_whiteTriangles hred).2 ⟨_, he₁⟩, hv₁⟩)] at this
    simp [hne₁, hne₂, hne₃] at this

/-- **The Euler characteristic of the white surface.** -/
theorem eulerChar_whiteTriangles [Fintype C] (hred : F.IsReduced) :
    eulerChar S.whiteTriangles = (F.numWhite : ℤ) - Fintype.card C := by
  classical
  let r : Setoid (C × Bool) := Relation.EqvGen.setoid fun a b => F.whiteNext a = b
  let P : Quotient r → Finset (Finset E) := fun q => S.white q.out
  have hP : ∀ k, P (Quotient.mk r k) = S.white k := fun k =>
    white_eq (Quotient.mk_out (s := r) k)
  have hclass : ∀ {k l}, Relation.EqvGen (fun a b => F.whiteNext a = b) k l →
      (Quotient.mk r k) = Quotient.mk r l := fun h => Quotient.sound h
  have hsub : ∀ q, P q ⊆ S.whiteTriangles := fun q t ht => mem_whiteTriangles.2 ⟨_, ht⟩
  have hne : ∀ c, Quotient.mk r (c, false) ≠ Quotient.mk r (c, true) := fun c h =>
    (hred (c, false)).2 (Quotient.exact h)
  -- double counting
  have count : ∀ {β : Type _} [DecidableEq β] (U A : Finset β) (f : Quotient r → Finset β),
      A ⊆ U → (∀ q, f q ⊆ U) →
      (∀ u ∈ U, (Finset.univ.filter (u ∈ f ·)).card = if u ∈ A then 2 else 1) →
      ∑ q, (f q).card = U.card + A.card := by
    intro β _ U A f hA hf hu
    calc ∑ q, (f q).card = ∑ q, ∑ u ∈ U, (if u ∈ f q then 1 else 0) := sum_congr rfl fun q _ => by
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hf q)]
      _ = ∑ u ∈ U, (if u ∈ A then 2 else 1) := by
          rw [sum_comm]
          exact sum_congr rfl fun u hu' => by rw [← card_filter, hu u hu']
      _ = ∑ u ∈ U, (1 + if u ∈ A then 1 else 0) :=
          sum_congr rfl fun u _ => by split_ifs <;> rfl
      _ = U.card + A.card := by
          rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 hA]
  let AV : Finset E := univ.biUnion fun c => (range (S.axisLength c + 1)).image (S.axis c)
  let AE : Finset (Finset E) := univ.biUnion fun c => chainEdges (S.axis c) (S.axisLength c)
  have hT : ∑ q, (P q).card = S.whiteTriangles.card := by
    refine (count S.whiteTriangles ∅ P (empty_subset _) hsub fun t ht => ?_).trans (by simp)
    obtain ⟨k, hk⟩ := mem_whiteTriangles.1 ht
    rw [if_neg (notMem_empty t), card_eq_one]
    refine ⟨Quotient.mk r k, ext fun q => ?_⟩
    rw [mem_filter, mem_singleton]
    refine ⟨fun ⟨_, hq⟩ => ?_, fun e => ⟨mem_univ _, by rw [e, hP]; exact hk⟩⟩
    rw [← Quotient.out_eq q]
    exact hclass (S.white_apart _ _ t hq hk)
  have hV : ∑ q, (vertices (P q)).card = (vertices S.whiteTriangles).card + AV.card := by
    refine count _ AV (fun q => vertices (P q)) (fun v hv => ?_) (fun q => vertices_mono (hsub q))
      fun v hv => ?_
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      obtain ⟨e, he, hve, -⟩ := exists_white_at_axis (S := S) (Nat.lt_succ_iff.1 (mem_range.1 hi))
      exact vertices_edges_subset (mem_vertices.2 ⟨e, he, hve⟩)
    obtain ⟨s, hs, hvs⟩ := mem_vertices.1 hv
    obtain ⟨k, hk⟩ := mem_whiteTriangles.1 hs
    split_ifs with hA
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 hA
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      have hi := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hat : ∀ b, S.axis c i ∈ vertices (S.white (c, b)) := fun b => by
        obtain ⟨e, -, hve, htri⟩ := exists_white_at_axis (S := S) hi
        obtain ⟨t, ht, het⟩ := htri b
        exact mem_vertices.2 ⟨t, ht, het hve⟩
      rw [← card_pair (hne c)]
      congr 1
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hq => ?_, fun hq => by rcases hq with rfl | rfl <;> simp [hP, hat]⟩
      rcases S.white_meet q.out (c, false) _ hq (hat false) with h | ⟨c', ⟨j, hj, hje⟩, ⟨b, hb⟩, -⟩
      · exact .inl ((Quotient.out_eq q).symm.trans (hclass h))
      · obtain rfl := eq_of_axis_eq hred hi hj hje
        rw [← Quotient.out_eq q, hclass hb]
        cases b <;> simp
    · rw [card_eq_one]
      refine ⟨Quotient.mk r k, ext fun q => ?_⟩
      rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, hq⟩ => ?_, fun e => ⟨mem_univ _, by
        rw [e, hP]; exact mem_vertices.2 ⟨s, hk, hvs⟩⟩⟩
      rw [← Quotient.out_eq q]
      rcases S.white_meet q.out k v hq (mem_vertices.2 ⟨s, hk, hvs⟩) with
        h | ⟨c, ⟨i, hi, rfl⟩, -, -⟩
      · exact hclass h
      · exact absurd (mem_biUnion.2 ⟨c, mem_univ c,
          mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_iff.2 hi))⟩) hA
  have hE : ∑ q, (edges (P q)).card = (edges S.whiteTriangles).card + AE.card := by
    refine count _ AE (fun q => edges (P q)) (fun e he => ?_) (fun q => edges_mono (hsub q))
      fun e he => ?_
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 he
      exact edges_mono (hP _ ▸ hsub _)
        (boundary_subset_edges (mem_boundary_of_axis hc false))
    obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 he
    obtain ⟨k, hk⟩ := mem_whiteTriangles.1 hs
    split_ifs with hA
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 hA
      rw [← card_pair (hne c)]
      congr 1
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hq => ?_, fun hq => by
        rcases hq with rfl | rfl <;> rw [hP] <;>
          exact boundary_subset_edges (mem_boundary_of_axis hc _)⟩
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 hq
      obtain ⟨b, hb | hb⟩ :=
        S.exists_of_mem_axis c e hc t ((S.mem_triangles t).2 (.inl ⟨_, ht⟩)) het
      · rw [← Quotient.out_eq q, hclass (S.white_apart _ _ t ht hb)]
        cases b <;> simp
      · exact absurd hb (disjoint_left.1 (S.disjoint_white_black _ _) ht)
    · rw [card_eq_one]
      refine ⟨Quotient.mk r k, ext fun q => ?_⟩
      rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, hq⟩ => ?_, fun e' => ⟨mem_univ _, by
        rw [e', hP]; exact mem_edges.2 ⟨he2, s, hk, hes⟩⟩⟩
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 hq
      have hst := (S.mem_triangles s).2 (.inl ⟨k, hk⟩)
      have htt := (S.mem_triangles t).2 (.inl ⟨_, ht⟩)
      rw [← Quotient.out_eq q]
      refine hclass ?_
      by_cases hl : ∃ l, e ∈ chainEdges (S.link l) (S.linkLength l)
      · obtain ⟨l, hl⟩ := hl
        have h₁ := (S.mem_of_mem_link l e hl s hst hes).resolve_right
          (disjoint_left.1 (S.disjoint_white_black k l) hk)
        have h₂ := (S.mem_of_mem_link l e hl t htt het).resolve_right
          (disjoint_left.1 (S.disjoint_white_black _ l) ht)
        exact (S.white_apart _ _ t ht h₂).trans _ _ _ (S.white_apart _ _ s hk h₁).symm
      · push Not at hl
        have ha : ∀ c, e ∉ chainEdges (S.axis c) (S.axisLength c) := fun c hc =>
          hA (mem_biUnion.2 ⟨c, mem_univ c, hc⟩)
        exact S.white_apart _ _ s
          ((S.same_face e (mem_edges.2 ⟨he2, s, hst, hes⟩) ha hl t htt s hst het hes _).1 ht) hk
  have hAV : AV.card = ∑ c, (S.axisLength c + 1) := by
    rw [card_biUnion]
    · refine sum_congr rfl fun c _ => ?_
      rw [card_image_of_injOn ((S.axis_injOn c).mono fun i hi =>
        Set.mem_Iic.2 (Nat.lt_succ_iff.1 (mem_range.1 hi))), card_range]
    · intro c _ c' _ hcc'
      refine disjoint_left.2 fun v hv hv' => hcc' ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      obtain ⟨j, hj, hje⟩ := mem_image.1 hv'
      exact eq_of_axis_eq hred (Nat.lt_succ_iff.1 (mem_range.1 hi))
        (Nat.lt_succ_iff.1 (mem_range.1 hj)) hje.symm
  have hAE : AE.card = ∑ c, S.axisLength c := by
    rw [card_biUnion]
    · refine sum_congr rfl fun c _ => ?_
      refine (card_image_of_injOn fun i hi j hj h => ?_).trans (card_range _)
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      have key : ∀ m ≤ S.axisLength c, S.axis c m ∈ ({S.axis c j, S.axis c (j + 1)} : Finset E) →
          m = j ∨ m = j + 1 := fun m hm hmem => (mem_insert.1 hmem).imp
        (S.axis_injOn c (Set.mem_Iic.2 hm) (Set.mem_Iic.2 hj'.le))
        (fun h => S.axis_injOn c (Set.mem_Iic.2 hm) (Set.mem_Iic.2 hj') (mem_singleton.1 h))
      have := key i hi'.le (h ▸ mem_insert_self _ _)
      have := key (i + 1) hi' (h ▸ mem_insert_of_mem (mem_singleton_self _))
      omega
    · exact fun c _ c' _ h => disjoint_left.2 fun e he he' => h (S.eq_of_mem_axis c c' e he he')
  have hsum : ∑ q, eulerChar (P q) = (F.numWhite : ℤ) := by
    rw [sum_congr rfl fun q _ => (S.isDisc_white q.out).eulerChar_eq, sum_const, nsmul_one,
      card_univ, Frame.numWhite, classCount, Nat.card_eq_fintype_card]
  simp only [eulerChar, sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, hT, hV, hE, hAV, hAE,
    sum_const, card_univ, smul_eq_mul, mul_one] at hsum
  rw [eulerChar]
  push_cast at hsum
  omega

end Canon.Flyping.FrameCells
