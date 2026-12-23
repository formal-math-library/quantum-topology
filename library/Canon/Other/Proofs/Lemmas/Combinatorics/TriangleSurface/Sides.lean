import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions

/-!
# The two sides of a graph in a surface of triangles

Let a graph `G` of edges contain the boundary of a surface and let the triangles be coloured by
two sides that change exactly across `G`. Round a vertex the triangles fall into fans between
edges of `G`, and each fan meets an even number of them. So where fewer than four edges of `G`
have a triangle of one side, all triangles of that side at the vertex lie in one fan.

## Main results

* `Canon.TriangleSurface.Sided.joined_at`
* `Canon.TriangleSurface.Sided.exists_of_run`: the sides do not change along a run.
* `Canon.TriangleSurface.Sided.joined_along`: along a path of two-valent vertices of the graph
  the triangles of one side are joined off the graph.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T G : Finset (Finset α)} {side : Finset α → Bool}

/-- A graph that contains the boundary and is crossed exactly where the side changes. -/
structure Sided (T G : Finset (Finset α)) (side : Finset α → Bool) : Prop extends IsSurface T where
  boundary_subset : boundary T ⊆ G
  subset_edges : G ⊆ edges T
  side_ne_iff : ∀ e ∈ edges T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
    (side s ≠ side t ↔ e ∈ G)

/-- Two edges follow each other in the graph at two-valent vertices. -/
def Run (G : Finset (Finset α)) : Finset α → Finset α → Prop :=
  Relation.ReflTransGen fun a b => ∃ x ∈ a, x ∈ b ∧ (G.filter (x ∈ ·)).card ≤ 2 ∧ b ∈ G

/-- A run may be reversed. -/
theorem Run.symm {a b : Finset α} (h : Run G a b) (ha : a ∈ G) : Run G b a := by
  induction h with
  | refl => exact .refl
  | @tail c d hac hcd ih =>
    obtain ⟨x, hxc, hxd, hx, -⟩ := hcd
    have hc : c ∈ G := by
      rcases hac.cases_tail with rfl | ⟨y, -, z, -, -, -, hc⟩
      · exact ha
      · exact hc
    exact (Relation.ReflTransGen.single ⟨x, hxd, hxc, hx, hc⟩).trans ih

namespace Sided

variable (h : Sided T G side) {v : α} {s t : Finset α}

include h in
/-- An edge of the graph has one triangle on each side. -/
theorem eq_of_side_eq {e : Finset α} (he : e ∈ G) (hs : s ∈ T) (ht : t ∈ T) (hes : e ⊆ s)
    (het : e ⊆ t) (hst : side s = side t) : s = t := by
  by_contra hne
  exact (h.side_ne_iff e (h.subset_edges he) s hs t ht hes het hne).2 he hst

include h in
/-- Joined off the graph, two triangles are on one side. -/
theorem side_eq_of_joined {P : Finset α → Prop} (hP : ∀ e, P e → e ∉ G)
    (hst : Relation.ReflTransGen (Adj T P) s t) : side s = side t := by
  induction hst with
  | refl => rfl
  | @tail u u' _ huu ih =>
    obtain ⟨hu, hu', e, he, hPe, heu, heu'⟩ := huu
    refine ih.trans ?_
    rcases eq_or_ne u u' with rfl | hne
    · rfl
    by_contra hc
    exact hP e hPe ((h.side_ne_iff e he u hu u' hu' heu heu' hne).1 hc)

include h in
/-- The fan of a triangle at a vertex of the graph meets at least two of the edges there with a
triangle on its side. -/
theorem exists_touched (hv : ∃ e ∈ G, v ∈ e) {u : Finset α} (hu : u ∈ T) (hvu : v ∈ u) :
    ∃ A ⊆ G.filter (fun e => v ∈ e ∧ ∃ w ∈ T, e ⊆ w ∧ side w = side u), 2 ≤ A.card ∧
      ∀ e ∈ A, ∃ w ∈ T, e ⊆ w ∧
        Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ∉ G) u w := by
  classical
  let Fan : Finset α → Finset α → Prop := Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ∉ G)
  set σ := side u with huσ'
  have huσ : side u = σ := huσ'.symm
  set J := G.filter fun e => v ∈ e ∧ ∃ w ∈ T, e ⊆ w ∧ side w = σ
  refine ⟨J.filter fun e => ∃ w ∈ T, e ⊆ w ∧ Fan u w, filter_subset _ _, ?_,
    fun e he => (mem_filter.1 he).2⟩
  set A := J.filter fun e => ∃ w ∈ T, e ⊆ w ∧ Fan u w
  have hA : A.Nonempty := by
    by_contra hA
    rw [not_nonempty_iff_eq_empty] at hA
    obtain ⟨e, he, hve⟩ := hv
    obtain ⟨w, hw, hew⟩ := (mem_edges.1 (h.subset_edges he)).2
    have key : ∀ x, Relation.ReflTransGen (Adj T (v ∈ ·)) u x → Fan u x := by
      intro x hx
      induction hx with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        obtain ⟨hx', hy', f, hf, hvf, hfx, hfy⟩ := hxy
        refine ih.tail ⟨hx', hy', f, hf, ⟨hvf, fun hfG => ?_⟩, hfx, hfy⟩
        have : f ∈ A := mem_filter.2 ⟨mem_filter.2 ⟨hfG, hvf, x, hx', hfx,
          (h.side_eq_of_joined (fun _ hP => hP.2) ih).symm.trans huσ⟩, x, hx', hfx, ih⟩
        simp [hA] at this
    have hw' := key w (h.star_connected v u hu hvu w hw (hew hve))
    have : e ∈ A := mem_filter.2 ⟨mem_filter.2 ⟨he, hve, w, hw, hew,
      (h.side_eq_of_joined (fun _ hP => hP.2) hw').symm.trans huσ⟩, w, hw, hew, hw'⟩
    simp [hA] at this
  -- and an even number of them
  let R : Finset α → ZMod 2 := fun w => if Fan u w then 1 else 0
  have hval : ∀ e ∈ (edges T).filter (v ∈ ·),
      coboundary T R e = if e ∈ A then 1 else 0 := by
    intro e he
    obtain ⟨he, hve⟩ := mem_filter.1 he
    by_cases heG : e ∈ G
    · split_ifs with heA
      · obtain ⟨w, hw, hew, hwF⟩ := (mem_filter.1 heA).2
        rw [coboundary, sum_eq_single_of_mem w (mem_filter.2 ⟨hw, hew⟩)]
        · exact if_pos hwF
        · intro x hx hxw
          refine if_neg fun hxF => hxw (h.eq_of_side_eq heG (mem_filter.1 hx).1 hw
            (mem_filter.1 hx).2 hew ?_)
          rw [← h.side_eq_of_joined (fun _ hP => hP.2) hxF,
            ← h.side_eq_of_joined (fun _ hP => hP.2) hwF]
      · refine sum_eq_zero fun x hx => if_neg fun hxF => heA (mem_filter.2
          ⟨mem_filter.2 ⟨heG, hve, x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, ?_⟩,
            x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, hxF⟩)
        rw [← h.side_eq_of_joined (fun _ hP => hP.2) hxF, huσ]
    · rw [if_neg fun heA => heG (mem_filter.1 (mem_filter.1 heA).1).1]
      obtain ⟨x, y, hxy, hf⟩ := card_eq_two.1 (degree_eq_two h.degree_le
        (mem_sdiff.2 ⟨he, fun hb => heG (h.boundary_subset hb)⟩) :
          (T.filter (e ⊆ ·)).card = 2)
      have hx := mem_filter.1 (hf ▸ mem_insert_self x {y} : x ∈ T.filter (e ⊆ ·))
      have hy := mem_filter.1
        (hf ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ T.filter (e ⊆ ·))
      have hiff : Fan u x ↔ Fan u y :=
        ⟨fun hF => hF.tail ⟨hx.1, hy.1, e, he, ⟨hve, heG⟩, hx.2, hy.2⟩,
          fun hF => hF.tail ⟨hy.1, hx.1, e, he, ⟨hve, heG⟩, hy.2, hx.2⟩⟩
      rw [coboundary, hf, sum_pair hxy]
      simp only [R, hiff]
      exact CharTwo.add_self_eq_zero _
  have h0 := edgeSum_coboundary h.card_eq R v
  rw [edgeSum, sum_congr rfl hval, sum_boole,
    show ((edges T).filter (v ∈ ·)).filter (· ∈ A) = A by
      ext e
      simp only [mem_filter]
      exact ⟨fun he => he.2, fun he => ⟨⟨h.subset_edges (mem_filter.1 (mem_filter.1 he).1).1,
        (mem_filter.1 (mem_filter.1 he).1).2.1⟩, he⟩⟩] at h0
  obtain ⟨k, hk⟩ := ZMod.natCast_eq_zero_iff_even.1 h0
  have := hA.card_pos
  omega

include h in
/-- **Fans.** When fewer than four edges of the graph at a vertex have a triangle on one side,
any two triangles on that side at the vertex are joined round it off the graph. -/
theorem joined_at {σ : Bool}
    (hcard : (G.filter fun e => v ∈ e ∧ ∃ t ∈ T, e ⊆ t ∧ side t = σ).card < 4)
    (hv : ∃ e ∈ G, v ∈ e) (hs : s ∈ T) (ht : t ∈ T) (hvs : v ∈ s) (hvt : v ∈ t)
    (hsσ : side s = σ) (htσ : side t = σ) :
    Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ∉ G) s t := by
  classical
  set J := G.filter fun e => v ∈ e ∧ ∃ t ∈ T, e ⊆ t ∧ side t = σ
  let Fan : Finset α → Finset α → Prop := Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ∉ G)
  obtain ⟨A, hA, hA2, hAF⟩ : ∃ A ⊆ J, 2 ≤ A.card ∧ ∀ e ∈ A, ∃ w ∈ T, e ⊆ w ∧ Fan s w := by
    have := h.exists_touched hv hs hvs
    rwa [hsσ] at this
  obtain ⟨B, hB, hB2, hBF⟩ : ∃ B ⊆ J, 2 ≤ B.card ∧ ∀ e ∈ B, ∃ w ∈ T, e ⊆ w ∧ Fan t w := by
    have := h.exists_touched hv ht hvt
    rwa [htσ] at this
  obtain ⟨e, heA, heB⟩ : ∃ e ∈ A, e ∈ B := by
    by_contra hc
    push Not at hc
    have := card_union_of_disjoint (disjoint_left.2 hc)
    have := card_le_card (union_subset hA hB)
    omega
  obtain ⟨w, hw, hew, hwF⟩ := hAF e heA
  obtain ⟨w', hw', hew', hw'F⟩ := hBF e heB
  have heG : e ∈ G := (mem_filter.1 (hA heA)).1
  rw [h.eq_of_side_eq heG hw hw' hew hew' (by
    rw [← h.side_eq_of_joined (fun _ hP => hP.2) hwF,
      ← h.side_eq_of_joined (fun _ hP => hP.2) hw'F, hsσ, htσ])] at hwF
  exact hwF.trans (reflTransGen_adj_symm hw'F)

include h in
/-- A side present at one end of a run is present at the other. -/
theorem exists_of_run {e f : Finset α} (hef : Run G e f) (he : e ∈ G) (ht : t ∈ T) (hft : f ⊆ t) :
    ∃ w ∈ T, e ⊆ w ∧ side w = side t := by
  classical
  induction hef generalizing t with
  | refl => exact ⟨t, ht, hft, rfl⟩
  | @tail a b hea hab ih =>
    obtain ⟨x, hxa, hxb, hx2, -⟩ := hab
    have haG : a ∈ G := by
      rcases hea.cases_tail with rfl | ⟨c, -, x', -, -, -, ha⟩
      · exact he
      · exact ha
    suffices hw : ∃ w ∈ T, a ⊆ w ∧ side w = side t by
      obtain ⟨w, hw, haw, hwt⟩ := hw
      obtain ⟨u, hu, heu, huw⟩ := ih hw haw
      exact ⟨u, hu, heu, huw.trans hwt⟩
    by_contra hc
    push Not at hc
    have hJ : (G.filter fun d => x ∈ d ∧ ∃ w ∈ T, d ⊆ w ∧ side w = side t) ⊆
        (G.filter (x ∈ ·)).erase a := fun d hd => by
      obtain ⟨hdG, hxd, w, hw, hdw, hwσ⟩ := mem_filter.1 hd
      exact mem_erase.2 ⟨fun hda => hc w hw (hda ▸ hdw) hwσ, mem_filter.2 ⟨hdG, hxd⟩⟩
    have hle := card_le_card hJ
    rw [card_erase_of_mem (mem_filter.2 ⟨haG, hxa⟩)] at hle
    -- the fan of `t` would meet one edge alone
    obtain ⟨A, hA, hA2, -⟩ := h.exists_touched ⟨a, haG, hxa⟩ ht (hft hxb)
    have := card_le_card hA
    omega

include h in
/-- Along a chain of edges of the graph that follow each other at two-valent vertices, the
triangles of one side are joined off the graph. -/
theorem joined_along {e f : Finset α} (hef : Run G e f)
    (he : e ∈ G) (hs : s ∈ T) (hes : e ⊆ s) (ht : t ∈ T) (hft : f ⊆ t)
    (hst : side s = side t) : Relation.ReflTransGen (Adj T (· ∉ G)) s t := by
  classical
  induction hef generalizing t with
  | refl => rw [h.eq_of_side_eq he hs ht hes hft hst]
  | @tail a b hea hab ih =>
    obtain ⟨x, hxa, hxb, hx2, hb⟩ := hab
    have haG : a ∈ G := by
      rcases hea.cases_tail with rfl | ⟨c, -, x', -, -, -, ha⟩
      · exact he
      · exact ha
    -- the triangle of that side at the edge before
    obtain ⟨w, hw, haw, hwσ⟩ := h.exists_of_run
      (Relation.ReflTransGen.single ⟨x, hxa, hxb, hx2, hb⟩ : Run G a b) haG ht hft
    refine (ih hw haw (hst.trans hwσ.symm)).trans (Relation.ReflTransGen.mono
      (fun p q ⟨hp, hq, d, hd, hP, hdp, hdq⟩ => ⟨hp, hq, d, hd, hP.2, hdp, hdq⟩) _ _
      (h.joined_at ?_ ⟨a, haG, hxa⟩ hw ht (haw hxa) (hft hxb) hwσ rfl))
    have : (G.filter fun d => x ∈ d ∧ ∃ w ∈ T, d ⊆ w ∧ side w = side t) ⊆ G.filter (x ∈ ·) :=
      fun d hd => mem_filter.2 ⟨(mem_filter.1 hd).1, (mem_filter.1 hd).2.1⟩
    have := card_le_card this
    omega

include h in
/-- An edge of the graph off the boundary has a triangle on either side. -/
theorem exists_of_side {e : Finset α} (he : e ∈ G) (hb : e ∉ boundary T) (σ : Bool) :
    ∃ t ∈ T, e ⊆ t ∧ side t = σ := by
  obtain ⟨x, y, hxy, hf⟩ := card_eq_two.1 (degree_eq_two h.degree_le
    (mem_sdiff.2 ⟨h.subset_edges he, hb⟩) : (T.filter (e ⊆ ·)).card = 2)
  have hx := mem_filter.1 (hf ▸ mem_insert_self x {y} : x ∈ T.filter (e ⊆ ·))
  have hy := mem_filter.1 (hf ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ T.filter (e ⊆ ·))
  have hne := (h.side_ne_iff e (h.subset_edges he) x hx.1 y hy.1 hx.2 hy.2 hxy).2 he
  by_cases hxσ : side x = σ
  · exact ⟨x, hx.1, hx.2, hxσ⟩
  · refine ⟨y, hy.1, hy.2, ?_⟩
    revert hne hxσ
    cases side x <;> cases side y <;> cases σ <;> simp

end Sided

end Canon.TriangleSurface
