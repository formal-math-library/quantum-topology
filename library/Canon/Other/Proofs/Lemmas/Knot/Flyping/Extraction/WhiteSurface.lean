import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FrameCells

/-!
# The white surface of the cells of a frame

The white faces of the cells, glued along the vertical arcs, make an embedded surface. In a
reduced frame its boundary is the link, and it is connected when the frame is.

## Main definitions

* `Canon.Flyping.FrameCells.whiteTriangles`

## Main results

* `Canon.Flyping.FrameCells.isSurface_whiteTriangles`
* `Canon.Flyping.FrameCells.mem_boundary_whiteTriangles`
* `Canon.Flyping.FrameCells.isConnected_whiteTriangles`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (S : FrameCells F E)

open Classical in
/-- The triangles of the white faces. -/
def whiteTriangles : Finset (Finset E) :=
  S.triangles.filter fun t => ∃ k, t ∈ S.white k

variable {S}

/-- The membership in the white surface. -/
theorem mem_whiteTriangles {t : Finset E} : t ∈ S.whiteTriangles ↔ ∃ k, t ∈ S.white k := by
  classical
  simp only [whiteTriangles, mem_filter]
  exact and_iff_right_of_imp fun ⟨k, hk⟩ => (S.mem_triangles t).2 (.inl ⟨k, hk⟩)

/-- Corners of one white face have the same triangles. -/
theorem white_eq {k l : C × Bool} (h : Relation.EqvGen (fun a b => F.whiteNext a = b) k l) :
    S.white k = S.white l := by
  induction h with
  | rel a b hab => subst hab; exact (S.white_next a).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The white surface is embedded. -/
theorem isEmbedded_whiteTriangles : IsEmbedded S.whiteTriangles id := by
  classical
  have hsub : ∀ {t}, t ∈ S.whiteTriangles → t ∈ S.triangles := fun h => (mem_filter.1 h).1
  exact ⟨fun t ht => S.isEmbedded.card_eq t (hsub ht),
    fun t ht => S.isEmbedded.affineIndependent t (hsub ht),
    fun s hs t ht => S.isEmbedded.convexHull_inter s (hsub hs) t (hsub ht)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The edges of a chain without repetition are pairs. -/
theorem card_of_mem_chainEdges {p : ℕ → E} {n : ℕ} (hp : Set.InjOn p (Set.Iic n)) {e : Finset E}
    (he : e ∈ chainEdges p n) : e.card = 2 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 he
  rw [mem_range] at hi
  exact card_pair fun h => absurd (hp (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h)
    (by omega)

/-- A vertex of a vertical arc is on one of its edges, and each white face at the crossing has a
triangle there. -/
theorem exists_white_at_axis {c : C} {i : ℕ} (hi : i ≤ S.axisLength c) :
    ∃ e ∈ edges S.whiteTriangles, S.axis c i ∈ e ∧
      ∀ b, ∃ t ∈ S.white (c, b), e ⊆ t := by
  have hpos := S.axisLength_pos c
  obtain ⟨e, he, hie⟩ : ∃ e ∈ chainEdges (S.axis c) (S.axisLength c), S.axis c i ∈ e := by
    rcases Nat.lt_or_ge i (S.axisLength c) with hlt | hge
    · exact ⟨_, mem_image_of_mem _ (mem_range.2 hlt), by simp⟩
    · refine ⟨_, mem_image_of_mem _ (mem_range.2 (Nat.sub_lt hpos one_pos)), ?_⟩
      rw [show S.axisLength c - 1 + 1 = i by omega]
      exact mem_insert_of_mem (mem_singleton_self _)
  have hb : ∀ b, ∃ t ∈ S.white (c, b), e ⊆ t := fun b => by
    obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, b) e he).symm ▸ Nat.one_pos)
    exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  obtain ⟨t, ht, het⟩ := hb false
  exact ⟨e, mem_edges.2 ⟨card_of_mem_chainEdges (S.axis_injOn c) he, t,
    mem_whiteTriangles.2 ⟨_, ht⟩, het⟩, hie, hb⟩

/-- **The white surface is a surface.** -/
theorem isSurface_whiteTriangles : IsSurface S.whiteTriangles := by
  classical
  refine ⟨fun t ht => S.isEmbedded.card_eq t (mem_filter.1 ht).1, fun e he => ?_, ?_⟩
  · obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
    by_cases ha : ∃ c, e ∈ chainEdges (S.axis c) (S.axisLength c)
    · obtain ⟨c, hc⟩ := ha
      refine le_trans (card_le_card (t := (univ : Finset Bool).biUnion fun b =>
        (S.white (c, b)).filter (e ⊆ ·)) fun s hs => ?_) (card_biUnion_le.trans ?_)
      · obtain ⟨hs, hes⟩ := mem_filter.1 hs
        obtain ⟨hst, k, hk⟩ := mem_filter.1 hs
        obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c e hc s hst hes
        · exact mem_biUnion.2 ⟨b, mem_univ b, mem_filter.2 ⟨hb, hes⟩⟩
        · exact absurd hb (disjoint_left.1 (S.disjoint_white_black k _) hk)
      · rw [Fintype.sum_bool, S.card_white_axis (c, true) e hc, S.card_white_axis (c, false) e hc]
    by_cases hl : ∃ k, e ∈ chainEdges (S.link k) (S.linkLength k)
    · obtain ⟨k, hk⟩ := hl
      refine le_trans (card_le_card (t := (S.white (F.under k)).filter (e ⊆ ·)) fun s hs => ?_)
        ((S.card_white_link k e hk).le.trans one_le_two)
      obtain ⟨hs, hes⟩ := mem_filter.1 hs
      obtain ⟨hst, l, hl'⟩ := mem_filter.1 hs
      rcases S.mem_of_mem_link k e hk s hst hes with h | h
      · exact mem_filter.2 ⟨h, hes⟩
      · exact absurd h (disjoint_left.1 (S.disjoint_white_black l _) hl')
    push Not at ha hl
    refine le_trans (card_le_card (t := S.triangles.filter (e ⊆ ·)) fun s hs =>
      mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hs).1).1, (mem_filter.1 hs).2⟩)
      (S.card_inner e (mem_edges.2 ⟨he2, t, (mem_filter.1 ht).1, het⟩) ha hl).le
  · intro v s hs hvs t ht hvt
    obtain ⟨k, hk⟩ := mem_whiteTriangles.1 hs
    obtain ⟨l, hl⟩ := mem_whiteTriangles.1 ht
    have star : ∀ {k s t}, s ∈ S.white k → t ∈ S.white k → v ∈ s → v ∈ t →
        Relation.ReflTransGen (Adj S.whiteTriangles (v ∈ ·)) s t := fun {k s t} hs ht hvs hvt =>
      Relation.ReflTransGen.mono
        (fun a b ⟨ha, hb, e, he, hve, hea, heb⟩ =>
          ⟨mem_whiteTriangles.2 ⟨k, ha⟩, mem_whiteTriangles.2 ⟨k, hb⟩, e,
            mem_edges.2 ⟨(mem_edges.1 he).1, a, mem_whiteTriangles.2 ⟨k, ha⟩, hea⟩,
            hve, hea, heb⟩)
        _ _ ((S.isDisc_white k).star_connected v s hs hvs t ht hvt)
    rcases S.white_meet k l v (mem_vertices.2 ⟨s, hk, hvs⟩) (mem_vertices.2 ⟨t, hl, hvt⟩) with
      hkl | ⟨c, ⟨i, hi, rfl⟩, ⟨b, hb⟩, b', hb'⟩
    · exact star hk (show t ∈ S.white k by rw [white_eq hkl]; exact hl) hvs hvt
    obtain ⟨e, he, hve, htri⟩ := exists_white_at_axis hi
    obtain ⟨u, hu, heu⟩ := htri b
    obtain ⟨u', hu', heu'⟩ := htri b'
    rw [← white_eq hb] at hu
    rw [← white_eq hb'] at hu'
    exact ((star hk hu hvs (heu hve)).tail ⟨mem_whiteTriangles.2 ⟨_, hu⟩,
      mem_whiteTriangles.2 ⟨_, hu'⟩, e, he, hve, heu, heu'⟩).trans
        (star hu' hl (heu' hve) hvt)

/-- **The boundary of the white surface** of a reduced frame is the link. -/
theorem mem_boundary_whiteTriangles (hred : F.IsReduced) {e : Finset E} :
    e ∈ boundary S.whiteTriangles ↔ ∃ k, e ∈ chainEdges (S.link k) (S.linkLength k) := by
  classical
  constructor
  · intro he
    obtain ⟨he', h1⟩ := mem_boundary.1 he
    obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he'
    by_contra hl
    push Not at hl
    obtain ⟨htt, k, hk⟩ := mem_filter.1 ht
    by_cases ha : ∃ c, e ∈ chainEdges (S.axis c) (S.axisLength c)
    · obtain ⟨c, hc⟩ := ha
      have : ∀ b, ∃ s ∈ S.white (c, b), e ⊆ s := fun b => by
        obtain ⟨s, hs⟩ := card_pos.1 ((S.card_white_axis (c, b) e hc).symm ▸ Nat.one_pos)
        exact ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
      obtain ⟨s, hs, hes⟩ := this false
      obtain ⟨s', hs', hes'⟩ := this true
      obtain rfl : s = s' := card_le_one.1 h1.le s
        (mem_filter.2 ⟨mem_whiteTriangles.2 ⟨_, hs⟩, hes⟩) s'
        (mem_filter.2 ⟨mem_whiteTriangles.2 ⟨_, hs'⟩, hes'⟩)
      exact (hred (c, false)).2 (S.white_apart _ _ s hs hs')
    push Not at ha
    have he'' : e ∈ edges S.triangles := mem_edges.2 ⟨he2, t, htt, het⟩
    have h2 := S.card_inner e he'' ha hl
    have : S.triangles.filter (e ⊆ ·) ⊆ S.whiteTriangles.filter (e ⊆ ·) := fun s hs => by
      obtain ⟨hs, hes⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_whiteTriangles.2
        ⟨k, (S.same_face e he'' ha hl t htt s hs het hes k).1 hk⟩, hes⟩
    have := card_le_card this
    simp only [degree] at h1
    omega
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := card_eq_one.1 (S.card_white_link k e hk)
    obtain ⟨htw, het⟩ := mem_filter.1 (ht.symm ▸ mem_singleton_self t :
      t ∈ (S.white (F.under k)).filter (e ⊆ ·))
    refine mem_boundary.2 ⟨mem_edges.2 ⟨card_of_mem_chainEdges (S.link_injOn k) hk, t,
      mem_whiteTriangles.2 ⟨_, htw⟩, het⟩, card_eq_one.2 ⟨t, eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨mem_whiteTriangles.2 ⟨_, htw⟩, het⟩, fun s hs => ?_⟩⟩⟩
    obtain ⟨hs, hes⟩ := mem_filter.1 hs
    obtain ⟨hst, l, hl⟩ := mem_filter.1 hs
    rcases S.mem_of_mem_link k e hk s hst hes with h | h
    · exact mem_singleton.1 (ht ▸ mem_filter.2 ⟨h, hes⟩)
    · exact absurd h (disjoint_left.1 (S.disjoint_white_black l _) hl)

/-- The white surface of a reduced frame spans the link. -/
theorem boundary_space_whiteTriangles (hred : F.IsReduced) :
    (⋃ e ∈ boundary S.whiteTriangles, convexHull ℝ (e : Set E)) = S.linkSet := by
  ext x
  simp only [linkSet, Set.mem_iUnion, mem_boundary_whiteTriangles hred, exists_prop]
  exact ⟨fun ⟨e, ⟨k, hk⟩, hx⟩ => ⟨k, e, hk, hx⟩, fun ⟨k, e, hk, hx⟩ => ⟨e, ⟨k, hk⟩, hx⟩⟩

/-- The white surface of a connected frame is connected. -/
theorem isConnected_whiteTriangles [Nonempty C]
    (hconn : ∀ k l, Relation.EqvGen (fun a b => F.under a = b ∨ Frame.flip a = b) k l) :
    IsConnected S.whiteTriangles := by
  classical
  set R := Relation.ReflTransGen (Adj S.whiteTriangles fun _ => True) with hR
  have hsymm : ∀ {s t}, R s t → R t s := fun h => reflTransGen_adj_symm h
  have hface : ∀ k, ∀ s ∈ S.white k, ∀ t ∈ S.white k, R s t := fun k s hs t ht =>
    Relation.ReflTransGen.mono
      (fun a b ⟨ha, hb, e, he, _, hea, heb⟩ =>
        ⟨mem_whiteTriangles.2 ⟨k, ha⟩, mem_whiteTriangles.2 ⟨k, hb⟩, e,
          mem_edges.2 ⟨(mem_edges.1 he).1, a, mem_whiteTriangles.2 ⟨k, ha⟩, hea⟩,
          trivial, hea, heb⟩)
      _ _ ((S.isDisc_white k).connected.2 s hs t ht)
  choose rep hrep using fun k : C × Bool => (S.isDisc_white k).connected.1
  have hflip : ∀ k, R (rep k) (rep (Frame.flip k)) := by
    rintro ⟨c, b⟩
    obtain ⟨e, he, -, htri⟩ := exists_white_at_axis (S := S) (Nat.zero_le (S.axisLength c))
    obtain ⟨u, hu, heu⟩ := htri b
    obtain ⟨u', hu', heu'⟩ := htri (!b)
    exact ((hface _ _ (hrep _) u hu).tail ⟨mem_whiteTriangles.2 ⟨_, hu⟩,
      mem_whiteTriangles.2 ⟨_, hu'⟩, e, he, trivial, heu, heu'⟩).trans
        (hface _ u' hu' _ (hrep _))
  have hnext : ∀ k, R (rep k) (rep (F.whiteNext k)) := fun k =>
    hface k _ (hrep k) _ (S.white_next k ▸ hrep _)
  have hall : ∀ k l, R (rep k) (rep l) := fun k l => by
    induction hconn k l with
    | rel a b h =>
      rcases h with rfl | rfl
      · -- going under is turning and going round the white face backwards
        refine hsymm ((hnext (F.under a)).trans ?_)
        simpa [Frame.whiteNext] using hflip (Frame.flip a)
      · exact hflip a
    | refl a => exact .refl
    | symm a b _ ih => exact hsymm ih
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨c⟩ := ‹Nonempty C›
  refine ⟨⟨rep (c, false), mem_whiteTriangles.2 ⟨_, hrep _⟩⟩, fun s hs t ht => ?_⟩
  obtain ⟨k, hk⟩ := mem_whiteTriangles.1 hs
  obtain ⟨l, hl⟩ := mem_whiteTriangles.1 ht
  exact ((hface k s hk _ (hrep k)).trans (hall k l)).trans (hface l _ (hrep l) t hl)

end Canon.Flyping.FrameCells
