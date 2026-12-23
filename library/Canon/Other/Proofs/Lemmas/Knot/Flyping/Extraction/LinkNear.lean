import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsRefine
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Knot.Flyping.MirrorCode
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ChainPoint

/-!
# The cells near a point of the link

The chains of the edges of the link of a reduced frame run through each inner point once and meet
each other only at their ends. Near such a point the white cells are those of the one white face
beside the edge, and the black cells those of the one black face.

## Main results

* `Canon.Flyping.FrameCells.link_apart`: an inner point of one chain is on no other.
* `Canon.Flyping.FrameCells.eventually_mem_white_iff`,
  `Canon.Flyping.FrameCells.eventually_mem_black_iff`: the faces near it.
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter
open scoped Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (S : FrameCells F E)

/-- The steps along an edge of the link are edges of the cells. -/
theorem link_mem_edges {k : C × Bool} {e : Finset E}
    (he : e ∈ chainEdges (S.link k) (S.linkLength k)) : e ∈ edges S.triangles := by
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_black_link k e he).symm ▸ Nat.one_pos)
  obtain ⟨htb, het⟩ := mem_filter.1 ht
  exact mem_edges.2 ⟨card_of_mem_chainEdges (S.link_injOn k) he, t, S.black_subset k htb, het⟩

/-- An edge of the link is run through once. -/
theorem chainPoint_link_injOn (k : C × Bool) :
    Set.InjOn (chainPoint (S.link k) (S.linkLength k)) (Set.Icc 0 (S.linkLength k : ℝ)) :=
  S.isEmbedded.chainPoint_injOn (S.link_injOn k) fun i hi =>
    S.link_mem_edges (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)

/-- **Edges of the link are apart.** In a reduced frame an inner point of an edge of the link is
at no other place of any edge of the link. -/
theorem link_apart (hred : F.IsReduced) {k k' : C × Bool} {t t' : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (S.linkLength k)) (ht' : t' ∈ Set.Icc (0 : ℝ) (S.linkLength k'))
    (h : chainPoint (S.link k) (S.linkLength k) t =
      chainPoint (S.link k') (S.linkLength k') t') :
    k' = k ∧ t' = t := by
  suffices hk : k' = k by
    subst hk
    exact ⟨rfl, (S.chainPoint_link_injOn k' (Set.Ioo_subset_Icc_self ht) ht' h).symm⟩
  by_contra hne
  obtain ⟨j, hj, h₀, h₁⟩ := exists_piece (S.linkLength_pos k) (Set.Ioo_subset_Icc_self ht)
  obtain ⟨j', hj', h₀', h₁'⟩ := exists_piece (S.linkLength_pos k') ht'
  have hstep : ∀ {l i}, i < S.linkLength l →
      ({S.link l i, S.link l (i + 1)} : Finset E) ∈ chainEdges (S.link l) (S.linkLength l) :=
    fun {l i} hi => mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
  have hapart : ∀ {e}, e ∈ chainEdges (S.link k) (S.linkLength k) →
      e ∉ chainEdges (S.link k') (S.linkLength k') :=
    fun he he' => hne (S.eq_of_mem_link k' k _ he' he)
  set x := chainPoint (S.link k) (S.linkLength k) t with hx
  obtain ⟨hxj, hxj'⟩ := mem_of_mem_convexHull_inter (mem_edges.1 (S.link_mem_edges (hstep hj))).1
    (mem_edges.1 (S.link_mem_edges (hstep hj'))).1
    (fun e => hapart (hstep hj) (e ▸ hstep hj'))
    (S.isEmbedded.edge_inter (S.link_mem_edges (hstep hj)) (S.link_mem_edges (hstep hj')) (z := x)
      (by rw [coe_pair, convexHull_pair]; exact chainPoint_mem_segment hj h₀ h₁)
      (by rw [coe_pair, convexHull_pair, h]; exact chainPoint_mem_segment hj' h₀' h₁'))
  -- so the point is a vertex inside one chain and on the other
  obtain ⟨m, hm, hxm⟩ : ∃ m ≤ S.linkLength k, S.link k m = x := by
    rcases Finset.mem_insert.1 hxj with e | e
    exacts [⟨j, hj.le, e.symm⟩, ⟨j + 1, hj, (Finset.mem_singleton.1 e).symm⟩]
  have hm0 : t = m := S.chainPoint_link_injOn k (Set.Ioo_subset_Icc_self ht)
    ⟨m.cast_nonneg, Nat.cast_le.2 hm⟩ (by rw [chainPoint_natCast hm, hxm])
  have hpos : 0 < m := Nat.cast_pos.1 (hm0 ▸ ht.1)
  have hlast : m < S.linkLength k := Nat.cast_lt.1 (hm0 ▸ ht.2)
  -- three edges of the boundary of the white surface meet there
  have hbdy : ∀ {l e}, e ∈ chainEdges (S.link l) (S.linkLength l) →
      e ∈ boundary S.whiteTriangles :=
    fun he => (mem_boundary_whiteTriangles hred).2 ⟨_, he⟩
  set p := ({S.link k (m - 1), S.link k (m - 1 + 1)} : Finset E)
  set q := ({S.link k m, S.link k (m + 1)} : Finset E)
  have hp : p ∈ chainEdges (S.link k) (S.linkLength k) := hstep (by omega)
  have hxp : x ∈ p := by simp [p, ← hxm, show m - 1 + 1 = m by omega]
  have hxq : x ∈ q := by simp [q, ← hxm]
  have hpq : p ≠ q := fun e => by
    have : S.link k (m + 1) ∈ p := e ▸ by simp [q]
    rcases Finset.mem_insert.1 this with e | e
    · have := S.link_injOn k (Set.mem_Iic.2 hlast) (Set.mem_Iic.2 (by omega)) e
      omega
    · have := S.link_injOn k (Set.mem_Iic.2 hlast) (Set.mem_Iic.2 (by omega))
        (Finset.mem_singleton.1 e)
      omega
  have h3 : ({p, q, {S.link k' j', S.link k' (j' + 1)}} : Finset (Finset E)) ⊆
      (boundary S.whiteTriangles).filter (x ∈ ·) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_filter]
    exact ⟨⟨hbdy hp, hxp⟩, ⟨hbdy (hstep hlast), hxq⟩, hbdy (hstep hj'), hxj'⟩
  have hcard := card_le_card h3
  rw [isSurface_whiteTriangles.card_boundary_eq_two (mem_vertices.2 ⟨p, hbdy hp, hxp⟩),
    card_eq_three.2 ⟨p, q, _, hpq, fun e => hapart hp (by rw [e]; exact hstep hj'),
      fun e => hapart (hstep hlast) (show q ∈ _ by rw [e]; exact hstep hj'), rfl⟩] at hcard
  omega

/-- A white cell at a point of an edge of the link other than its ends is in the white face
beside that edge. -/
theorem eqvGen_of_mem_link_step (hred : F.IsReduced) {k : C × Bool} {e : Finset E}
    (he : e ∈ chainEdges (S.link k) (S.linkLength k)) {x : E}
    (hxe : x ∈ convexHull ℝ (e : Set E)) (hx₀ : x ≠ S.link k 0)
    (hx₁ : x ≠ S.link k (S.linkLength k)) {l : C × Bool} {s : Finset E} (hs : s ∈ S.white l)
    (hxs : x ∈ convexHull ℝ (s : Set E)) :
    Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under k) l := by
  classical
  -- the parameter of the point
  obtain ⟨t, ht, htx⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) (S.linkLength k),
      chainPoint (S.link k) (S.linkLength k) t = x := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    rw [coe_pair, convexHull_pair] at hxe
    obtain ⟨t, ht, rfl⟩ := exists_chainPoint_eq (mem_range.1 hi) hxe
    exact ⟨t, ⟨ht.1.lt_of_ne fun h => hx₀ (by rw [← h, chainPoint_zero]),
      ht.2.lt_of_ne fun h => hx₁ (by rw [h, chainPoint_natCast le_rfl])⟩, rfl⟩
  obtain ⟨w, hw⟩ := card_pos.1 ((S.card_white_link k e he).symm ▸ Nat.one_pos)
  obtain ⟨hw, hew⟩ := mem_filter.1 hw
  obtain ⟨g, hge, hg0, hxg⟩ := exists_mem_openFace hxe
  have hgs : g ⊆ s := face_subset_of_mem (K := S.isEmbedded.complex)
    ⟨hg0, w, S.white_subset _ hw, hge.trans hew⟩
    ⟨card_pos.1 (by rw [S.isEmbedded.card_eq s (S.white_subset l hs)]; norm_num), s,
      S.white_subset l hs, subset_rfl⟩ hxg hxs
  rcases eq_or_ne g e with rfl | hne
  · rcases S.mem_of_mem_link k g he s (S.white_subset l hs) hgs with h | h
    · exact S.white_apart _ _ s h hs
    · exact absurd h (disjoint_left.1 (S.disjoint_white_black l _) hs)
  have hlt := card_lt_card (hge.ssubset_of_ne hne)
  rw [card_of_mem_chainEdges (S.link_injOn k) he] at hlt
  obtain ⟨v, rfl⟩ := card_eq_one.1 (show g.card = 1 by have := hg0.card_pos; omega)
  rw [openFace_singleton, Set.mem_singleton_iff] at hxg
  subst hxg
  rw [singleton_subset_iff] at hgs hge
  -- a vertex, which is on no vertical arc
  refine (S.white_meet (F.under k) l x (mem_vertices.2 ⟨w, hw, hew hge⟩)
    (mem_vertices.2 ⟨s, hs, hgs⟩)).resolve_right ?_
  rintro ⟨c, ⟨i, hi, rfl⟩, ⟨b, hb⟩, -⟩
  rcases i.eq_zero_or_pos with rfl | hi0
  · have := (S.link_apart hred (k' := (c, b)) (t' := 0) ht ⟨le_rfl, Nat.cast_nonneg _⟩
      (by rw [htx, chainPoint_zero, S.link_zero])).2
    linarith [ht.1]
  rcases hi.eq_or_lt with rfl | hi
  · set k' := F.under.symm (c, b) with hk'
    have := S.link_apart hred (k' := k') (t' := S.linkLength k') ht ⟨Nat.cast_nonneg _, le_rfl⟩
      (by rw [htx, chainPoint_natCast le_rfl, S.link_last, hk', Equiv.apply_symm_apply])
    obtain ⟨rfl, h⟩ := this
    linarith [ht.2]
  -- three boundary edges of one face would meet there
  have hbdy : ∀ {f}, f.card = 2 → ((S.white (F.under k)).filter (f ⊆ ·)).card = 1 →
      f ∈ boundary (S.white (F.under k)) := fun {f} h2 h1 => by
    obtain ⟨r, hr⟩ := card_pos.1 (h1.symm ▸ Nat.one_pos)
    exact TriangleSurface.mem_boundary.2
      ⟨mem_edges.2 ⟨h2, r, (mem_filter.1 hr).1, (mem_filter.1 hr).2⟩, h1⟩
  have hax : ∀ j, j < S.axisLength c → ({S.axis c j, S.axis c (j + 1)} : Finset E) ∈
      boundary (S.white (F.under k)) ∧ ({S.axis c j, S.axis c (j + 1)} : Finset E) ≠ e := by
    intro j hj
    have hmem : ({S.axis c j, S.axis c (j + 1)} : Finset E) ∈
        chainEdges (S.axis c) (S.axisLength c) := mem_image.2 ⟨j, mem_range.2 hj, rfl⟩
    refine ⟨hbdy (card_of_mem_chainEdges (S.axis_injOn c) hmem)
      (by rw [white_eq hb]; exact S.card_white_axis (c, b) _ hmem), fun heq => ?_⟩
    -- an edge of an arc and of the link would put both corners in one face
    have side : ∀ b', Relation.EqvGen (fun a b => F.whiteNext a = b) (c, b') (F.under k) :=
      fun b' => by
      obtain ⟨r, hr⟩ := card_pos.1 ((S.card_white_axis (c, b') _ hmem).symm ▸ Nat.one_pos)
      obtain ⟨hr, hsub⟩ := mem_filter.1 hr
      rcases S.mem_of_mem_link k e he r (S.white_subset _ hr) (heq ▸ hsub) with h | h
      · exact S.white_apart _ _ r hr h
      · exact absurd h (disjoint_left.1 (S.disjoint_white_black _ _) hr)
    exact (hred (c, false)).2 (by simpa using (side false).trans _ _ _ (side true).symm)
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h3 : ({{S.axis c i, S.axis c (i + 1)}, {S.axis c (i + 1), S.axis c (i + 2)}, e} :
      Finset (Finset E)) ⊆ (boundary (S.white (F.under k))).filter (S.axis c (i + 1) ∈ ·) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_filter]
    exact ⟨⟨(hax i (by omega)).1, by simp⟩, ⟨(hax (i + 1) hi).1, by simp⟩,
      hbdy (card_of_mem_chainEdges (S.link_injOn k) he) (S.card_white_link k e he), hge⟩
  have hcard := card_le_card h3
  rw [(S.isDisc_white _).card_boundary_eq_two (mem_vertices.2 ⟨_, (hax i (by omega)).1, by simp⟩),
    card_eq_three.2
      ⟨_, _, _, fun heq => ?_, (hax i (by omega)).2, (hax (i + 1) hi).2, rfl⟩] at hcard
  · omega
  · have : S.axis c i ∈ ({S.axis c (i + 1), S.axis c (i + 2)} : Finset E) :=
      heq ▸ mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h <;>
      have := S.axis_injOn c (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h <;> omega

omit [DecidableEq E] in
/-- Near a point only the cells that hold it are met. -/
private theorem eventually_mem_of_subset {A B : Finset (Finset E)} (hBA : B ⊆ A) {x : E}
    (h : ∀ t ∈ A, x ∈ convexHull ℝ (t : Set E) → t ∈ B) :
    ∀ᶠ y in 𝓝 x, (y ∈ ⋃ t ∈ A, convexHull ℝ (t : Set E)) ↔
      y ∈ ⋃ t ∈ B, convexHull ℝ (t : Set E) := by
  have key : ∀ᶠ y in 𝓝 x, ∀ t ∈ A, y ∈ convexHull ℝ (t : Set E) → t ∈ B :=
    (eventually_mem_iff_of_finite (s := fun t : A => convexHull ℝ ((t : Finset E) : Set E))
      (fun t => t.1.finite_toSet.isClosed_convexHull ℝ) x).mono
      fun y hy t ht hyt => h t ht (hy ⟨t, ht⟩ hyt)
  filter_upwards [key] with y hy
  exact ⟨fun hm => let ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hm
      Set.mem_iUnion₂.2 ⟨t, hy t ht hyt, hyt⟩,
    fun hm => Set.biUnion_subset_biUnion_left (fun t ht => hBA ht) hm⟩

/-- **The white cells near an inner point of an edge of the link** are those of the face beside
it. -/
theorem eventually_mem_white_iff (hred : F.IsReduced) {k : C × Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (S.linkLength k)) :
    ∀ᶠ y in 𝓝 (chainPoint (S.link k) (S.linkLength k) t),
      (y ∈ ⋃ s ∈ S.whiteTriangles, convexHull ℝ (s : Set E)) ↔
        y ∈ ⋃ s ∈ S.white (F.under k), convexHull ℝ (s : Set E) := by
  refine eventually_mem_of_subset (fun s hs => mem_whiteTriangles.2 ⟨_, hs⟩) fun s hs hxs => ?_
  obtain ⟨l, hl⟩ := mem_whiteTriangles.1 hs
  obtain ⟨i, hi, h₀, h₁⟩ := exists_piece (S.linkLength_pos k) (Set.Ioo_subset_Icc_self ht)
  have hinj := S.chainPoint_link_injOn k
  rw [white_eq (S.eqvGen_of_mem_link_step hred (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)
    (by rw [coe_pair, convexHull_pair]; exact chainPoint_mem_segment hi h₀ h₁)
    (fun h => ht.1.ne' (hinj (Set.Ioo_subset_Icc_self ht) ⟨le_rfl, Nat.cast_nonneg _⟩
      (by rw [h, chainPoint_zero])))
    (fun h => ht.2.ne (hinj (Set.Ioo_subset_Icc_self ht) ⟨Nat.cast_nonneg _, le_rfl⟩
      (by rw [h, chainPoint_natCast le_rfl]))) hl hxs)]
  exact hl

/-- **The black cells near an inner point of an edge of the link** are those of the face beside
it. -/
theorem eventually_mem_black_iff (hred : F.IsReduced) {k : C × Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (S.linkLength k)) :
    ∀ᶠ y in 𝓝 (chainPoint (S.link k) (S.linkLength k) t),
      (∃ l, ∃ s ∈ S.black l, y ∈ convexHull ℝ (s : Set E)) ↔
        ∃ s ∈ S.black k, y ∈ convexHull ℝ (s : Set E) := by
  set k' := F.mirror.under.symm k with hk'
  have hk : F.mirror.under k' = k := Equiv.apply_symm_apply _ _
  obtain ⟨i, hi, h₀, h₁⟩ := exists_piece (S.linkLength_pos k) (Set.Ioo_subset_Icc_self ht)
  have hinj := S.chainPoint_link_injOn k
  have hx₀ : chainPoint (S.link k) (S.linkLength k) t ≠ S.link k 0 := fun h => ht.1.ne'
    (hinj (Set.Ioo_subset_Icc_self ht) ⟨le_rfl, Nat.cast_nonneg _⟩ (h.trans chainPoint_zero.symm))
  have hx₁ : chainPoint (S.link k) (S.linkLength k) t ≠ S.link k (S.linkLength k) := fun h =>
    ht.2.ne (hinj (Set.Ioo_subset_Icc_self ht) ⟨Nat.cast_nonneg _, le_rfl⟩
    (h.trans (chainPoint_natCast le_rfl).symm))
  refine (eventually_mem_of_subset (A := S.mirror.whiteTriangles) (B := S.black k)
    (fun s hs => mem_whiteTriangles.2 ⟨k, hs⟩) fun s hs hxs => ?_).mono fun y hy => ?_
  · obtain ⟨l, hl⟩ := mem_whiteTriangles.1 hs
    have := white_eq (S := S.mirror) (S.mirror.eqvGen_of_mem_link_step hred.mirror (k := k')
      (e := {S.link k i, S.link k (i + 1)})
      (by simp only [mirror, hk, chainEdges_rev]; exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)
      (by rw [coe_pair, convexHull_pair]; exact chainPoint_mem_segment hi h₀ h₁)
      (by simp only [mirror, hk, Nat.sub_zero]; exact hx₁)
      (by simp only [mirror, hk, Nat.sub_self]; exact hx₀) hl hxs)
    rw [hk] at this
    exact (this.symm ▸ hl : s ∈ S.mirror.white k)
  · simp only [Set.mem_iUnion, exists_prop, mem_whiteTriangles] at hy
    exact ⟨fun ⟨l, s, hs, hys⟩ => hy.1 ⟨s, ⟨l, hs⟩, hys⟩, fun h => ⟨k, h⟩⟩

end Canon.Flyping.FrameCells
