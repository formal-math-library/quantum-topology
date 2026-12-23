import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CutDegree
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.EventFan
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Position
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.RimRuns

/-!
# The position of a transverse surface

A surface transverse to the cells of a frame, with a trace along the link, is a surface in
position against the frame: the graph is its common part with the cells, the parts in the faces
are the edges in them that hang on the link, and the points are the endpoints, the letters and
the hanging points on the vertical arcs.

## Main results

* `Canon.Flyping.FrameCells.IsCut.exists_position`
* `Canon.Flyping.FrameCells.IsCut.exists_position_of_trace`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {M : Marks F}

/-- Corners of one white face have the same edges. -/
theorem whiteEdges_eq {k l : C × Bool}
    (hkl : Relation.EqvGen (fun a b => F.whiteNext a = b) k l) :
    S.whiteEdges R k = S.whiteEdges R l := by
  induction hkl with
  | rel a b hab =>
    subst hab
    ext e
    simp [whiteEdges, S.white_next]
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Corners of one black face have the same edges. -/
theorem blackEdges_eq {k l : C × Bool}
    (hkl : Relation.EqvGen (fun a b => F.under a = b) k l) :
    S.blackEdges R k = S.blackEdges R l := by
  induction hkl with
  | rel a b hab =>
    subst hab
    ext e
    simp [blackEdges, S.black_next]
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The edges of a white face are inner edges of the graph. -/
theorem whiteEdges_subset (k : C × Bool) :
    S.whiteEdges R k ⊆ S.cutGraph R \ boundary R :=
  fun _ he => by classical exact (mem_filter.1 he).1

/-- The edges of a black face are inner edges of the graph. -/
theorem blackEdges_subset (k : C × Bool) :
    S.blackEdges R k ⊆ S.cutGraph R \ boundary R :=
  fun _ he => by classical exact (mem_filter.1 he).1

/-- The membership in the hanging part. -/
theorem mem_hanging {e : Finset E} : e ∈ S.hanging R ↔ e ∈ S.cutGraph R ∧
    ∃ v ∈ e, ∃ b ∈ vertices (boundary R),
      Relation.ReflTransGen (EdgeLinked (S.cutGraph R)) v b := by
  simp [hanging]

/-- The boundary hangs. -/
theorem mem_hanging_of_mem_boundary {e : Finset E} (he : e ∈ boundary R) : e ∈ S.hanging R := by
  obtain ⟨v, w, -, rfl⟩ := card_eq_two.1 (mem_edges.1 (boundary_subset_edges he)).1
  exact mem_hanging.2 ⟨mem_cutGraph.2 (.inl he), v, by simp, v,
    mem_vertices.2 ⟨_, he, by simp⟩, .refl⟩

/-- The hanging part is closed at its vertices. -/
theorem mem_hanging_of_mem_vertices {v : E} (hv : v ∈ vertices (S.hanging R)) {e : Finset E}
    (he : e ∈ S.cutGraph R) (hve : v ∈ e) : e ∈ S.hanging R := by
  obtain ⟨d, hd, hvd⟩ := mem_vertices.1 hv
  obtain ⟨hdG, w, hwd, b, hb, hwb⟩ := mem_hanging.1 hd
  exact mem_hanging.2 ⟨he, v, hve, b, hb, hwb.head ⟨d, hdG, hvd, hwd⟩⟩

/-- A path to the boundary stays in the hanging part. -/
theorem linked_hanging {v b : E} (hb : b ∈ vertices (boundary R))
    (hvb : Relation.ReflTransGen (EdgeLinked (S.cutGraph R)) v b) :
    Relation.ReflTransGen (EdgeLinked (S.hanging R)) v b := by
  induction hvb using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hyb ih =>
    obtain ⟨d, hd, hxd, hyd⟩ := hxy
    exact ih.head ⟨d, mem_hanging.2 ⟨hd, y, hyd, b, hb, hyb⟩, hxd, hyd⟩

namespace IsCut

variable (h : S.IsCut T R)

include h in
/-- The hull of a triangle of the refinement lies in the surface. -/
theorem exists_mem_of_mem_edge {e : Finset E} (he : e ∈ edges R) {x : E} (hx : x ∈ e) :
    ∃ t ∈ T, x ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨-, s, hs, hes⟩ := mem_edges.1 he
  obtain ⟨t, ht, hst⟩ := h.refinement.exists_superset s hs
  exact ⟨t, ht, hst (subset_convexHull ℝ _ (hes hx))⟩

include h in
/-- A vertex of the boundary lies on the link. -/
theorem mem_linkSet_of_mem_boundary {x : E} (hx : x ∈ vertices (boundary R)) :
    x ∈ S.linkSet := by
  rw [← h.boundary_space]
  obtain ⟨e, he, hxe⟩ := mem_vertices.1 hx
  exact Set.mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hxe⟩

open Classical in
include h in
/-- **The position of a transverse surface.** -/
theorem exists_position (hred : F.IsReduced) (Tr : S.Trace T M)
    {node : M.TopPoint → E} (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l))
    (hflip : ∀ v, node (.inl (.inr (M.eventFlip v))) = node (.inl (.inr v)))
    (hmem : ∀ v : M.Event, node (.inl (.inr v)) ∈ S.axisPoints R v.1.1)
    (hsurj : ∀ c, ∀ x ∈ S.axisPoints R c, ∀ b, ∃ i, node (.inl (.inr ⟨(c, b), i⟩)) = x)
    (hinj : ∀ v w : M.Event, node (.inl (.inr v)) = node (.inl (.inr w)) →
      v = w ∨ w = M.eventFlip v)
    {side : Finset E → Bool} (hside : Sided R (S.cutGraph R) side)
    (hupper : ∀ c, ∀ x ∈ S.axisPoints R c, ∀ b, ∃ e ∈ S.whiteEdges R (c, b),
      ∃ f ∈ S.blackEdges R (c, b), x ∈ e ∧ x ∈ f ∧ ∃ s ∈ R, ∃ t ∈ R, e ⊆ s ∧ f ⊆ t ∧
        side s = true ∧ side t = true ∧
        Relation.ReflTransGen (Adj R (· ∉ S.cutGraph R)) s t)
    (hlower : ∀ c, ∀ x ∈ S.axisPoints R c, ∀ b, ∃ e ∈ S.whiteEdges R (c, b),
      ∃ f ∈ S.blackEdges R (c, !b), x ∈ e ∧ x ∈ f ∧ ∃ s ∈ R, ∃ t ∈ R, e ⊆ s ∧ f ⊆ t ∧
        side s = false ∧ side t = false ∧
        Relation.ReflTransGen (Adj R (· ∉ S.cutGraph R)) s t)
    (htop : ∀ a b, M.TopLink (.inl a) (.inl b) → ∃ e f, node a ∈ e ∧ node b ∈ f ∧
      Run (S.cutGraph R) e f ∧ e ∈ S.cutGraph R ∧ ∃ s ∈ R, e ⊆ s ∧ side s = true)
    (hbottom : ∀ a b, M.BottomLink (.inl a) (.inl b) → ∃ e f, node a ∈ e ∧ node b ∈ f ∧
      Run (S.cutGraph R) e f ∧ e ∈ S.cutGraph R ∧ ∃ s ∈ R, e ⊆ s ∧ side s = false)
    (hrun : ∀ f ∈ boundary R, ∃ a e, node a ∈ e ∧ (∀ v, a ≠ .inl (.inr v)) ∧ e ∈ boundary R ∧
      Run (S.cutGraph R) e f) :
    ∃ P : Marks.Position M E, P.triangles = R ∧ P.graph = S.cutGraph R ∧ P.side = side ∧
      P.node = node ∧
      (∀ k, P.white k = (S.whiteEdges R k).filter (· ∈ S.hanging R)) ∧
      ∀ k, P.black k = (S.blackEdges R k).filter (· ∈ S.hanging R) := by
  have hG : S.hanging R ⊆ S.cutGraph R := fun e he => (mem_hanging.1 he).1
  have hvG : ∀ {v}, v ∈ vertices (S.hanging R) → v ∈ vertices (S.cutGraph R) := fun {v} hv => by
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact mem_vertices.2 ⟨e, hG he, hve⟩
  -- the kinds of vertices of the hanging part
  have hcase : ∀ v ∈ vertices (S.hanging R),
      (∃ p, node (.inl (.inl p)) = v) ∨ (∃ l, node (.inr l) = v) ∨
      (v ∈ S.linkSet ∧ (∀ p, Tr.rim p.1 (Tr.endPlace p) ≠ v) ∧
        ∀ l, Tr.rim l.1 (Tr.letterPlace l) ≠ v) ∨ (∃ c, v ∈ S.axisPoints R c) ∨
      (v ∉ S.linkSet ∧ ∀ c, ∀ e ∈ chainEdges (S.axis c) (S.axisLength c), v ∉ openFace e) := by
    intro v hv
    by_cases hp : ∃ p, node (.inl (.inl p)) = v
    · exact .inl hp
    by_cases hl : ∃ l, node (.inr l) = v
    · exact .inr (.inl hl)
    push Not at hp hl
    by_cases hlink : v ∈ S.linkSet
    · exact .inr (.inr (.inl ⟨hlink, fun p => hend p ▸ hp p, fun l => hletter l ▸ hl l⟩))
    by_cases hc : ∃ c, v ∈ S.axisPoints R c
    · exact .inr (.inr (.inr (.inl hc)))
    push Not at hc
    exact .inr (.inr (.inr (.inr ⟨hlink, fun c e he hve => hc c
      (mem_filter.2 ⟨hv, e, he, hve⟩)⟩)))
  have haxis : ∀ {c v}, v ∈ S.axisPoints R c → ∃ e ∈ chainEdges (S.axis c) (S.axisLength c),
      v ∈ openFace e ∧ v ∈ vertices (S.hanging R) ∧
      ∃ t ∈ T, v ∈ convexHull ℝ (t : Set E) := by
    intro c v hv
    obtain ⟨hv', e, he, hve⟩ := mem_filter.1 hv
    obtain ⟨d, hd, hvd⟩ := mem_vertices.1 hv'
    refine ⟨e, he, hve, hv', h.exists_mem_of_mem_edge ?_ hvd⟩
    rcases mem_cutGraph.1 (hG hd) with hd | hd
    exacts [boundary_subset_edges hd, hd.1]
  have hevlink : ∀ v : M.Event, node (.inl (.inr v)) ∉ S.linkSet := fun v => by
    obtain ⟨e, he, hve, -, t, ht, hvt⟩ := haxis (hmem v)
    exact notMem_linkSet_of_mem_axis hred he hve
  let white := fun k => (S.whiteEdges R k).filter (· ∈ S.hanging R)
  let black := fun k => (S.blackEdges R k).filter (· ∈ S.hanging R)
  have hwsub : ∀ {k e}, e ∈ white k → e ∈ S.whiteEdges R k ∧ e ∈ S.hanging R :=
    fun he => mem_filter.1 he
  have hbsub : ∀ {k e}, e ∈ black k → e ∈ S.blackEdges R k ∧ e ∈ S.hanging R :=
    fun he => mem_filter.1 he
  -- the degrees in the parts
  have hwdeg : ∀ k, ∀ v, (((white k).filter (v ∈ ·)).card ≤ 2) ∧
      (((white k).filter (v ∈ ·)).card = 2 → ((S.cutGraph R).filter (v ∈ ·)).card ≤ 2) ∧
      (((white k).filter (v ∈ ·)).card = 1 ↔
        ∃ p, Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) k ∧
          node (.inl p) = v) := by
    intro k v
    have hback : ∀ p, Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) k →
        node (.inl p) = v → ∃ d ∈ white k, v ∈ d := by
      rintro (p | q) hk rfl
      · obtain ⟨hb, -, d, hd, hvd, -⟩ := h.card_end Tr p
        rw [hend]
        refine ⟨d, mem_filter.2 ⟨whiteEdges_eq hk ▸ hd, ?_⟩, hvd⟩
        obtain ⟨b, hbb, hvb⟩ := mem_vertices.1 hb
        exact mem_hanging_of_mem_vertices
          (mem_vertices.2 ⟨b, mem_hanging_of_mem_boundary hbb, hvb⟩)
          (mem_sdiff.1 (whiteEdges_subset _ hd)).1 hvd
      · obtain ⟨e, he, hve, hvh, t, ht, hvt⟩ := haxis (hmem q)
        obtain ⟨d, hd⟩ := card_pos.1
          (((h.card_axis hred he hve ⟨t, ht, hvt⟩).2.2 q.1.2).1 ▸ Nat.one_pos)
        obtain ⟨hd, hvd⟩ := mem_filter.1 hd
        exact ⟨d, mem_filter.2 ⟨whiteEdges_eq hk ▸ hd,
          mem_hanging_of_mem_vertices hvh (mem_sdiff.1 (whiteEdges_subset _ hd)).1 hvd⟩, hvd⟩
    by_cases hne : ∃ d ∈ white k, v ∈ d
    swap
    · have h0 : ((white k).filter (v ∈ ·)).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun d hd hvd => hne ⟨d, hd, hvd⟩)
      rw [h0]
      exact ⟨by omega, by omega, by omega, fun ⟨p, hp, hpv⟩ => absurd (hback p hp hpv) hne⟩
    obtain ⟨d, hd, hvd⟩ := hne
    obtain ⟨hdw, hdh⟩ := hwsub hd
    have hv : v ∈ vertices (S.hanging R) := mem_vertices.2 ⟨d, hdh, hvd⟩
    have hdb := (mem_sdiff.1 (whiteEdges_subset _ hdw)).2
    rcases hcase v hv with ⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨hlink, hp, hl⟩ | ⟨c, hc⟩ | ⟨hlink, hax⟩
    · rw [hend] at hvd hv ⊢
      obtain ⟨-, -, d₀, hd₀, -, huniq⟩ := h.card_end Tr p
      have hone : ((white k).filter (Tr.rim p.1 (Tr.endPlace p) ∈ ·)).card = 1 := by
        refine card_eq_one.2 ⟨d₀, eq_singleton_iff_unique_mem.2 ⟨?_, fun d' hd' => ?_⟩⟩
        · rw [← huniq d (hG hdh) hvd hdb]
          exact mem_filter.2 ⟨hd, hvd⟩
        · obtain ⟨hd', hvd'⟩ := mem_filter.1 hd'
          exact huniq d' (hG (hwsub hd').2) hvd'
            (mem_sdiff.1 (whiteEdges_subset _ (hwsub hd').1)).2
      rw [hone]
      refine ⟨by omega, by omega, fun _ => ⟨.inl p, ?_, hend p⟩, fun _ => rfl⟩
      rw [huniq d (hG hdh) hvd hdb] at hdw
      exact h.eqvGen_of_mem_whiteEdges hd₀ hdw
    · rw [hletter] at hvd
      obtain ⟨-, -, d₀, hd₀, -, huniq⟩ := h.card_letter Tr l
      rw [← huniq d (hG hdh) hvd hdb] at hd₀
      exact absurd hd₀ (disjoint_left.1 (h.disjoint_whiteEdges_blackEdges k l.1) hdw)
    · exact absurd ((h.card_plain Tr (hvG hv) hlink hp hl).2 d (hG hdh) hvd) hdb
    · obtain ⟨e, he, hve, -, t, ht, hvt⟩ := haxis hc
      obtain ⟨b, hb⟩ := (eqvGen_axis he hve hvd k).1 hdw
      have hone : ((white k).filter (v ∈ ·)).card = 1 := by
        refine le_antisymm (le_trans (card_le_card fun d' hd' => ?_)
          ((h.card_axis hred he hve ⟨t, ht, hvt⟩).2.2 b).1.le) (card_pos.2 ⟨d, mem_filter.2 ⟨hd, hvd⟩⟩)
        obtain ⟨hd', hvd'⟩ := mem_filter.1 hd'
        exact mem_filter.2 ⟨whiteEdges_eq hb ▸ (hwsub hd').1, hvd'⟩
      rw [hone]
      obtain ⟨i, hi⟩ := hsurj c v hc b
      exact ⟨by omega, by omega, fun _ => ⟨.inr ⟨(c, b), i⟩, hb.symm, hi⟩, fun _ => rfl⟩
    · obtain ⟨htwo, hsame⟩ := h.card_inner (hvG hv) hlink hax
      have htwo' : ((white k).filter (v ∈ ·)).card = 2 := by
        rw [← htwo]
        congr 1
        ext d'
        simp only [mem_filter]
        refine ⟨fun hd' => ⟨hG (hwsub hd'.1).2, hd'.2⟩, fun hd' => ⟨mem_filter.2 ⟨?_, ?_⟩, hd'.2⟩⟩
        · exact (hsame d (hG hdh) d' hd'.1 hvd hd'.2 k).1 hdw
        · exact mem_hanging_of_mem_vertices hv hd'.1 hd'.2
      rw [htwo']
      refine ⟨le_rfl, fun _ => htwo.le, by omega, ?_⟩
      rintro ⟨p | q, hp, rfl⟩
      · exact absurd (h.mem_linkSet_of_mem_boundary (hend p ▸ (h.card_end Tr p).1)) hlink
      · obtain ⟨e, he, hve, -⟩ := haxis (hmem q)
        exact absurd hve (hax _ e he)
  have hbdeg : ∀ k, ∀ v, (((black k).filter (v ∈ ·)).card ≤ 2) ∧
      (((black k).filter (v ∈ ·)).card = 2 → ((S.cutGraph R).filter (v ∈ ·)).card ≤ 2) ∧
      (((black k).filter (v ∈ ·)).card = 1 ↔
        ∃ p, Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) k ∧
          node (M.holeTop p) = v) := by
    intro k v
    have hback : ∀ p, Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) k →
        node (M.holeTop p) = v → ∃ d ∈ black k, v ∈ d := by
      rintro (l | q) hk rfl <;> simp only [Marks.holeTop, Sum.elim_inl, Sum.elim_inr]
      · obtain ⟨hb, -, d, hd, hvd, -⟩ := h.card_letter Tr l
        rw [hletter]
        refine ⟨d, mem_filter.2 ⟨blackEdges_eq hk ▸ hd, ?_⟩, hvd⟩
        obtain ⟨b, hbb, hvb⟩ := mem_vertices.1 hb
        exact mem_hanging_of_mem_vertices
          (mem_vertices.2 ⟨b, mem_hanging_of_mem_boundary hbb, hvb⟩)
          (mem_sdiff.1 (blackEdges_subset _ hd)).1 hvd
      · obtain ⟨e, he, hve, hvh, t, ht, hvt⟩ := haxis (hmem q)
        obtain ⟨d, hd⟩ := card_pos.1
          (((h.card_axis hred he hve ⟨t, ht, hvt⟩).2.2 q.1.2).2 ▸ Nat.one_pos)
        obtain ⟨hd, hvd⟩ := mem_filter.1 hd
        exact ⟨d, mem_filter.2 ⟨blackEdges_eq hk ▸ hd,
          mem_hanging_of_mem_vertices hvh (mem_sdiff.1 (blackEdges_subset _ hd)).1 hvd⟩, hvd⟩
    by_cases hne : ∃ d ∈ black k, v ∈ d
    swap
    · have h0 : ((black k).filter (v ∈ ·)).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun d hd hvd => hne ⟨d, hd, hvd⟩)
      rw [h0]
      exact ⟨by omega, by omega, by omega, fun ⟨p, hp, hpv⟩ => absurd (hback p hp hpv) hne⟩
    obtain ⟨d, hd, hvd⟩ := hne
    obtain ⟨hdw, hdh⟩ := hbsub hd
    have hv : v ∈ vertices (S.hanging R) := mem_vertices.2 ⟨d, hdh, hvd⟩
    have hdb := (mem_sdiff.1 (blackEdges_subset _ hdw)).2
    rcases hcase v hv with ⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨hlink, hp, hl⟩ | ⟨c, hc⟩ | ⟨hlink, hax⟩
    · rw [hend] at hvd
      obtain ⟨-, -, d₀, hd₀, -, huniq⟩ := h.card_end Tr p
      rw [← huniq d (hG hdh) hvd hdb] at hd₀
      exact absurd hdw (disjoint_left.1 (h.disjoint_whiteEdges_blackEdges _ k) hd₀)
    · rw [hletter] at hvd hv ⊢
      obtain ⟨-, -, d₀, hd₀, -, huniq⟩ := h.card_letter Tr l
      have hone : ((black k).filter (Tr.rim l.1 (Tr.letterPlace l) ∈ ·)).card = 1 := by
        refine card_eq_one.2 ⟨d₀, eq_singleton_iff_unique_mem.2 ⟨?_, fun d' hd' => ?_⟩⟩
        · rw [← huniq d (hG hdh) hvd hdb]
          exact mem_filter.2 ⟨hd, hvd⟩
        · obtain ⟨hd', hvd'⟩ := mem_filter.1 hd'
          exact huniq d' (hG (hbsub hd').2) hvd'
            (mem_sdiff.1 (blackEdges_subset _ (hbsub hd').1)).2
      rw [hone]
      refine ⟨by omega, by omega, fun _ => ⟨.inl l, ?_, hletter l⟩, fun _ => rfl⟩
      rw [huniq d (hG hdh) hvd hdb] at hdw
      exact h.eqvGen_of_mem_blackEdges hd₀ hdw
    · exact absurd ((h.card_plain Tr (hvG hv) hlink hp hl).2 d (hG hdh) hvd) hdb
    · obtain ⟨e, he, hve, -, t, ht, hvt⟩ := haxis hc
      obtain ⟨b, hb⟩ := (eqvGen_axis he hve hvd k).2 hdw
      have hone : ((black k).filter (v ∈ ·)).card = 1 := by
        refine le_antisymm (le_trans (card_le_card fun d' hd' => ?_)
          ((h.card_axis hred he hve ⟨t, ht, hvt⟩).2.2 b).2.le) (card_pos.2 ⟨d, mem_filter.2 ⟨hd, hvd⟩⟩)
        obtain ⟨hd', hvd'⟩ := mem_filter.1 hd'
        exact mem_filter.2 ⟨blackEdges_eq hb ▸ (hbsub hd').1, hvd'⟩
      rw [hone]
      obtain ⟨i, hi⟩ := hsurj c v hc b
      exact ⟨by omega, by omega, fun _ => ⟨.inr ⟨(c, b), i⟩, hb.symm, hi⟩, fun _ => rfl⟩
    · obtain ⟨htwo, hsame⟩ := h.card_inner (hvG hv) hlink hax
      have htwo' : ((black k).filter (v ∈ ·)).card = 2 := by
        rw [← htwo]
        congr 1
        ext d'
        simp only [mem_filter]
        refine ⟨fun hd' => ⟨hG (hbsub hd'.1).2, hd'.2⟩, fun hd' => ⟨mem_filter.2 ⟨?_, ?_⟩, hd'.2⟩⟩
        · exact (hsame d (hG hdh) d' hd'.1 hvd hd'.2 k).2 hdw
        · exact mem_hanging_of_mem_vertices hv hd'.1 hd'.2
      rw [htwo']
      refine ⟨le_rfl, fun _ => htwo.le, by omega, ?_⟩
      rintro ⟨l | q, hl, rfl⟩
      · exact absurd (h.mem_linkSet_of_mem_boundary (hletter l ▸ (h.card_letter Tr l).1)) hlink
      · obtain ⟨e, he, hve, -⟩ := haxis (hmem q)
        exact absurd hve (hax _ e he)
  refine ⟨{
    triangles := R
    graph := S.cutGraph R
    side := side
    white := white
    black := black
    part := S.hanging R
    node := node
    band_eq := Tr.band_eq
    sided := hside
    connected := h.refinement.isConnected h.isTransverse.isConnected
    node_flip := hflip
    top_run := htop
    bottom_run := hbottom
    boundary_run := hrun
    white_le := fun k v => (hwdeg k v).1
    black_le := fun k v => (hbdeg k v).1
    white_ends := fun k v => (hwdeg k v).2.2
    black_ends := fun k v => (hbdeg k v).2.2
    boundary_nonempty := ?_
    mem_part := fun e => ?_
    white_subset := fun k e he => ?_
    black_subset := fun k e he => ?_
    white_next := fun k => ?_
    black_next := fun k => ?_
    eq_or_flip_of_node_eq := ?_
    closed := fun v hv e he hve => mem_hanging_of_mem_vertices hv he hve
    card_at_endpoint := fun p => ?_
    card_at_letter := fun l => ?_
    card_at_event := fun v => ?_
    card_at_other := ?_
    fan_top := fun v => ?_
    fan_bottom := fun v => ?_
    event_notMem_boundary := fun v hv => hevlink v (h.mem_linkSet_of_mem_boundary hv)
    two_valent := fun k x => Or.rec (hwdeg k x).2.1 (hbdeg k x).2.1
    hangs := fun v hv => ?_
    }, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨f, hf⟩ := h.isTransverse.boundary_nonempty
    have hne : f.Nonempty :=
      card_pos.1 (by rw [(mem_edges.1 (boundary_subset_edges hf)).1]; norm_num)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, he, -⟩ := Set.mem_iUnion₂.1
      (h.refinement.boundary_subset_space f hf (subset_convexHull ℝ _ hx))
    exact ⟨e, he⟩
  · refine ⟨fun he => ?_, ?_⟩
    · by_cases hb : e ∈ boundary R
      · exact .inl hb
      rcases mem_whiteEdges_or_blackEdges (hG he) hb with ⟨k, hk⟩ | ⟨k, hk⟩
      exacts [.inr (.inl ⟨k, mem_filter.2 ⟨hk, he⟩⟩), .inr (.inr ⟨k, mem_filter.2 ⟨hk, he⟩⟩)]
    · rintro (he | ⟨k, he⟩ | ⟨k, he⟩)
      exacts [mem_hanging_of_mem_boundary he, (hwsub he).2, (hbsub he).2]
  · exact whiteEdges_subset k (hwsub he).1
  · exact blackEdges_subset k (hbsub he).1
  · exact congrArg (fun Z => Z.filter (· ∈ S.hanging R))
      (whiteEdges_eq (Relation.EqvGen.rel _ _ rfl)).symm
  · exact congrArg (fun Z => Z.filter (· ∈ S.hanging R))
      (blackEdges_eq (Relation.EqvGen.rel _ _ rfl)).symm
  · -- distinct points have distinct places
    have hoff : ∀ (a : M.Endpoint ⊕ M.Letter) (v : M.Event),
        Sum.elim (fun p => Tr.rim p.1 (Tr.endPlace p))
          (fun l => Tr.rim l.1 (Tr.letterPlace l)) a ≠ node (.inl (.inr v)) := by
      rintro (p | l) v hv
      exacts [hevlink v (hv ▸ h.mem_linkSet_of_mem_boundary (h.card_end Tr p).1),
        hevlink v (hv ▸ h.mem_linkSet_of_mem_boundary (h.card_letter Tr l).1)]
    let place : M.Endpoint ⊕ M.Letter → E :=
      Sum.elim (fun p => Tr.rim p.1 (Tr.endPlace p)) fun l => Tr.rim l.1 (Tr.letterPlace l)
    have inj : ∀ a b, place a = place b → a = b := fun a b hab => Tr.points_injective h.isTransverse.isSurface hab
    rintro ((p | v) | l) ((q | w) | l') hab
    · cases inj (.inl p) (.inl q) (by simpa [place, hend] using hab)
      exact .inl rfl
    · exact absurd (by simpa [hend] using hab) (hoff (.inl p) w)
    · cases inj (.inl p) (.inr l') (by simpa [place, hend, hletter] using hab)
    · exact absurd (by simpa [hend] using hab.symm) (hoff (.inl q) v)
    · rcases hinj v w hab with rfl | rfl
      exacts [.inl rfl, .inr ⟨v, rfl, rfl⟩]
    · exact absurd (by simpa [hletter] using hab.symm) (hoff (.inr l') v)
    · cases inj (.inr l) (.inl q) (by simpa [place, hend, hletter] using hab)
    · exact absurd (by simpa [hletter] using hab) (hoff (.inr l) w)
    · cases inj (.inr l) (.inr l') (by simpa [place, hletter] using hab)
      exact .inl rfl
  · rw [hend]; exact (h.card_end Tr p).2.1
  · rw [hletter]; exact (h.card_letter Tr l).2.1
  · obtain ⟨e, he, hve, -, t, ht, hvt⟩ := haxis (hmem v)
    exact (h.card_axis hred he hve ⟨t, ht, hvt⟩).2.1
  · intro v hv hno
    rcases hcase v hv with ⟨p, hp⟩ | ⟨l, hl⟩ | ⟨hlink, hp, hl⟩ | ⟨c, hc⟩ | ⟨hlink, hax⟩
    · exact absurd hp (hno _)
    · exact absurd hl (hno _)
    · exact (h.card_plain Tr (hvG hv) hlink hp hl).1
    · obtain ⟨i, hi⟩ := hsurj c v hc false
      exact absurd hi (hno _)
    · exact (h.card_inner (hvG hv) hlink hax).1
  · obtain ⟨e, he, f, hf, hxe, hxf, hrest⟩ := hupper _ _ (hmem v) v.1.2
    obtain ⟨-, -, -, hvh, -⟩ := haxis (hmem v)
    exact ⟨e, mem_filter.2 ⟨he, mem_hanging_of_mem_vertices hvh
        (mem_sdiff.1 (whiteEdges_subset _ he)).1 hxe⟩,
      f, mem_filter.2 ⟨hf, mem_hanging_of_mem_vertices hvh
        (mem_sdiff.1 (blackEdges_subset _ hf)).1 hxf⟩, hxe, hxf, hrest⟩
  · obtain ⟨e, he, f, hf, hxe, hxf, hrest⟩ := hlower _ _ (hmem v) v.1.2
    obtain ⟨-, -, -, hvh, -⟩ := haxis (hmem v)
    exact ⟨e, mem_filter.2 ⟨he, mem_hanging_of_mem_vertices hvh
        (mem_sdiff.1 (whiteEdges_subset _ he)).1 hxe⟩,
      f, mem_filter.2 ⟨hf, mem_hanging_of_mem_vertices hvh
        (mem_sdiff.1 (blackEdges_subset _ hf)).1 hxf⟩, hxe, hxf, hrest⟩
  · obtain ⟨d, hd, hvd⟩ := mem_vertices.1 hv
    obtain ⟨hdG, w, hwd, b, hb, hwb⟩ := mem_hanging.1 hd
    exact ⟨b, hb, (linked_hanging hb hwb).head ⟨d, hd, hvd, hwd⟩⟩

include h in
/-- **The position of a transverse surface with its events numbered.** The marks have the
endpoints and letters of the trace and as events the hanging points on each vertical arc, each
numbered by `ev` for both corners. -/
theorem exists_position_of_trace (hred : F.IsReduced) (Tr : S.Trace T M)
    {ev : ∀ c, Fin (M.numEvents c) → E} (hrange : ∀ c x, x ∈ S.axisPoints R c ↔ ∃ j, ev c j = x)
    (hev : ∀ c c' j j', ev c j = ev c' j' → c = c' ∧ (j : ℕ) = j')
    {side : Finset E → Bool} (hside : Sided R (S.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    {node : M.TopPoint → E} (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l))
    (hevent : ∀ v : M.Event, node (.inl (.inr v)) = ev v.1.1 v.2) :
    ∃ P : Marks.Position M E, P.triangles = R ∧ P.graph = S.cutGraph R ∧ P.side = side ∧
      P.node = node ∧
      (∀ k, P.white k = (S.whiteEdges R k).filter (· ∈ S.hanging R)) ∧
      ∀ k, P.black k = (S.blackEdges R k).filter (· ∈ S.hanging R) := by
  classical
  have hW : ∀ {c x}, x ∈ S.axisPoints R c → ∃ a ∈ chainEdges (S.axis c) (S.axisLength c),
      x ∈ openFace a ∧ ∀ b, ((S.whiteEdges R (c, b)).filter (x ∈ ·)).card = 1 := by
    intro c x hx
    obtain ⟨hxv, a, ha, hxa⟩ := mem_filter.1 hx
    obtain ⟨d, hd, hxd⟩ := mem_vertices.1 hxv
    have hde : d ∈ edges R := by
      rcases mem_cutGraph.1 (mem_hanging.1 hd).1 with hb | hb
      exacts [boundary_subset_edges hb, hb.1]
    obtain ⟨t, ht, hxt⟩ := h.exists_mem_of_mem_edge hde hxd
    exact ⟨a, ha, hxa, fun b => ((h.card_axis hred ha hxa ⟨t, ht, hxt⟩).2.2 b).1⟩
  refine h.exists_position hred Tr hend hletter (fun v => ?_) (fun v => ?_) (fun c x hx b => ?_)
    (fun v w hvw => ?_) hside (fun c x hx b => ?_) (fun c x hx b => ?_)
    (h.top_run Tr hend hletter hside hpar) (h.bottom_run Tr hend hletter hside hpar)
    (h.boundary_run Tr hend hletter)
  · simp only [hevent]
    rfl
  · rw [hevent]
    exact (hrange _ _).2 ⟨_, rfl⟩
  · obtain ⟨j, hj⟩ := (hrange c x).1 hx
    exact ⟨j, (hevent ⟨(c, b), j⟩).trans hj⟩
  · rw [hevent, hevent] at hvw
    obtain ⟨⟨c, b⟩, i⟩ := v
    obtain ⟨⟨c', b'⟩, i'⟩ := w
    obtain ⟨rfl, hij⟩ := hev c c' i i' hvw
    obtain rfl : i = i' := Fin.ext hij
    by_cases hbb : b = b'
    · exact .inl (by subst hbb; rfl)
    · obtain rfl : b' = !b := Bool.eq_not.2 (Ne.symm hbb)
      exact .inr rfl
  · obtain ⟨a, ha, hxa, hwh⟩ := hW hx
    obtain ⟨e, he, f, hf, hxe, hxf, s, hs, t, ht, hes, hft, hsσ, htσ, hst⟩ :=
      h.exists_fan hred hside hpar ha hxa hwh b true
    exact ⟨e, he, f, by simpa using hf, hxe, hxf, s, hs, t, ht, hes, hft, hsσ, htσ,
      Relation.ReflTransGen.mono (fun p q ⟨hp, hq, g, hg, hP, hgp, hgq⟩ =>
        ⟨hp, hq, g, hg, hP.2, hgp, hgq⟩) _ _ hst⟩
  · obtain ⟨a, ha, hxa, hwh⟩ := hW hx
    obtain ⟨e, he, f, hf, hxe, hxf, s, hs, t, ht, hes, hft, hsσ, htσ, hst⟩ :=
      h.exists_fan hred hside hpar ha hxa hwh b false
    exact ⟨e, he, f, by simpa using hf, hxe, hxf, s, hs, t, ht, hes, hft, hsσ, htσ,
      Relation.ReflTransGen.mono (fun p q ⟨hp, hq, g, hg, hP, hgp, hgq⟩ =>
        ⟨hp, hq, g, hg, hP.2, hgp, hgq⟩) _ _ hst⟩

end IsCut

end Canon.Flyping.FrameCells
