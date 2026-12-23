import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsPosition
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.DiscChart
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FaceSides
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Knot.Flyping.GapPotential

/-!
# The chords of a transverse surface drawn in the faces of the cells

The boundary of a face of the cells is made of the vertical arcs at its corners and of its edges
of the link. Along these lie, in the order of their numbers, the events, the endpoints in a white
face and the letters in a black one, and the part of the graph of a transverse surface in the face
meets the boundary only there. So each face has a chart and the chords do not cross.

## Main definitions

* `Canon.Flyping.Marks.WhiteGapOn`, `Canon.Flyping.Marks.BlackGapOn`: the gaps round a face.
* `Canon.Flyping.FrameCells.IsCut.whiteSides`, `Canon.Flyping.FrameCells.IsCut.blackSides`: the
  sides of a white and of a black face, with their marks.

## Main results

* `Canon.Flyping.FrameCells.mem_boundary_white`, `Canon.Flyping.FrameCells.mem_boundary_black`
* `Canon.Flyping.FrameCells.IsCut.isNonCrossing`: the chords do not cross.
-/

noncomputable section

namespace Canon.Flyping

/-- The gaps round the white face of a corner. -/
def Marks.WhiteGapOn {C : Type*} {F : Frame C} (M : Marks F) (k₀ : C × Bool) : M.Gap → Prop
  | .corner k _ => Relation.EqvGen (fun a b => F.whiteNext a = b) k k₀
  | .whiteSide e _ => Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under e) k₀
  | .blackSide _ _ => False

/-- The gaps round the black face of a corner. -/
def Marks.BlackGapOn {C : Type*} {F : Frame C} (M : Marks F) (k₀ : C × Bool) : M.Gap → Prop
  | .corner k _ => Relation.EqvGen (fun a b => F.under a = b) k k₀
  | .whiteSide _ _ => False
  | .blackSide e _ => Relation.EqvGen (fun a b => F.under a = b) e k₀

namespace FrameCells

open Finset TriangleSurface PLDisc

section Faces

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {S : FrameCells F E}

/-- **The boundary of a white face** is made of the vertical arcs at its corners and of the edges
of the link beside it. -/
theorem mem_boundary_white (k : C × Bool) (e : Finset E) : e ∈ boundary (S.white k) ↔
    (∃ l, Relation.EqvGen (fun a b => F.whiteNext a = b) l k ∧
      e ∈ chainEdges (S.axis l.1) (S.axisLength l.1)) ∨
    ∃ l, Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under l) k ∧
      e ∈ chainEdges (S.link l) (S.linkLength l) := by
  classical
  rw [TriangleSurface.mem_boundary]
  constructor
  · rintro ⟨he, h1⟩
    obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
    have htri : t ∈ S.triangles := (S.mem_triangles t).2 (.inl ⟨k, ht⟩)
    by_contra! h
    have hax : ∀ c, e ∉ chainEdges (S.axis c) (S.axisLength c) := fun c hc => by
      obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c e hc t htri het
      · exact h.1 (c, b) (S.white_apart _ _ t hb ht) hc
      · exact disjoint_left.1 (S.disjoint_white_black k _) ht hb
    have hlk : ∀ l, e ∉ chainEdges (S.link l) (S.linkLength l) := fun l hl => by
      rcases S.mem_of_mem_link l e hl t htri het with hb | hb
      · exact h.2 l (S.white_apart _ _ t hb ht) hl
      · exact disjoint_left.1 (S.disjoint_white_black k _) ht hb
    have heS : e ∈ edges S.triangles := mem_edges.2 ⟨he2, t, htri, het⟩
    have h2 := S.card_inner e heS hax hlk
    rw [degree, show (S.white k).filter (e ⊆ ·) = S.triangles.filter (e ⊆ ·) from ?_] at h1
    · omega
    ext s
    simp only [mem_filter]
    exact ⟨fun hs => ⟨(S.mem_triangles s).2 (.inl ⟨k, hs.1⟩), hs.2⟩,
      fun hs => ⟨(S.same_face e heS hax hlk t htri s hs.1 het hs.2 k).1 ht, hs.2⟩⟩
  · rintro (⟨l, hl, he⟩ | ⟨l, hl, he⟩)
    · have h1 := S.card_white_axis l e he
      rw [white_eq hl] at h1
      obtain ⟨t, ht⟩ := card_pos.1 (h1.symm ▸ Nat.one_pos)
      exact ⟨mem_edges.2 ⟨card_of_mem_chainEdges (S.axis_injOn l.1) he, t, (mem_filter.1 ht).1,
        (mem_filter.1 ht).2⟩, h1⟩
    · have h1 := S.card_white_link l e he
      rw [white_eq hl] at h1
      obtain ⟨t, ht⟩ := card_pos.1 (h1.symm ▸ Nat.one_pos)
      exact ⟨mem_edges.2 ⟨card_of_mem_chainEdges (S.link_injOn l) he, t, (mem_filter.1 ht).1,
        (mem_filter.1 ht).2⟩, h1⟩

/-- **The boundary of a black face.** -/
theorem mem_boundary_black (k : C × Bool) (e : Finset E) : e ∈ boundary (S.black k) ↔
    (∃ l, Relation.EqvGen (fun a b => F.under a = b) l k ∧
      e ∈ chainEdges (S.axis l.1) (S.axisLength l.1)) ∨
    ∃ l, Relation.EqvGen (fun a b => F.under a = b) l k ∧
      e ∈ chainEdges (S.link l) (S.linkLength l) := by
  have h := mem_boundary_white (S := S.mirror) k e
  simp only [mirror, chainEdges_rev, Frame.mirror_whiteNext] at h
  rw [h]
  refine or_congr Iff.rfl (F.mirror.under.exists_congr_left.trans ?_)
  simp [Frame.mirror]

/-- A step of the chain of a vertical arc or of an edge of the link is in a triangle. -/
theorem exists_triangle_of_mem_chainEdges {d : Finset E}
    (hd : (∃ c, d ∈ chainEdges (S.axis c) (S.axisLength c)) ∨
      ∃ l, d ∈ chainEdges (S.link l) (S.linkLength l)) :
    d.card = 2 ∧ ∃ τ ∈ S.triangles, d ⊆ τ := by
  classical
  rcases hd with ⟨c, hd⟩ | ⟨l, hd⟩
  · obtain ⟨τ, hτ⟩ := card_pos.1 ((S.card_white_axis (c, false) d hd).symm ▸ Nat.one_pos)
    exact ⟨card_of_mem_chainEdges (S.axis_injOn c) hd, τ,
      (S.mem_triangles τ).2 (.inl ⟨_, (mem_filter.1 hτ).1⟩), (mem_filter.1 hτ).2⟩
  · obtain ⟨τ, hτ⟩ := card_pos.1 ((S.card_black_link l d hd).symm ▸ Nat.one_pos)
    exact ⟨card_of_mem_chainEdges (S.link_injOn l) hd, τ,
      (S.mem_triangles τ).2 (.inr ⟨_, (mem_filter.1 hτ).1⟩), (mem_filter.1 hτ).2⟩

/-- The space of a chain along its edges is that of its points. -/
theorem chainPoint_image_eq {p : ℕ → E} {n : ℕ} (hn : 0 < n) :
    chainPoint p n '' Set.Icc (0 : ℝ) n = ⋃ e ∈ chainEdges p n, convexHull ℝ (e : Set E) := by
  rw [chainPoint_image hn, chainEdges, Finset.set_biUnion_finset_image]
  simp [convexHull_pair]

end Faces

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {M : Marks F}

/-- An inner point of a vertical arc is at its place, inside the arc. -/
theorem chainPoint_axisPlace {c : C} {x : E} (hx : x ∈ S.axisPoints R c) :
    S.axisPlace c x ∈ Set.Ioo 0 (S.axisLength c : ℝ) ∧
      chainPoint (S.axis c) (S.axisLength c) (S.axisPlace c x) = x := by
  classical
  obtain ⟨e, he, hxe⟩ := (mem_filter.1 hx).2
  obtain ⟨i, a, ha, hi, rfl⟩ := S.exists_combo_of_mem_axis he hxe
  rw [S.axisPlace_eq hi ha]
  have h1 : (i : ℝ) + 1 ≤ S.axisLength c := by exact_mod_cast hi
  refine ⟨⟨by linarith [ha.1, (i.cast_nonneg : (0 : ℝ) ≤ i)], by linarith [ha.2]⟩, ?_⟩
  rw [chainPoint_eq_lineMap hi (by linarith [ha.1]) (by linarith [ha.2]), add_sub_cancel_left,
    AffineMap.lineMap_apply_module]

/-- The two sides of a face at a vertical arc and at an edge of the link share no edge. -/
theorem notMem_link_of_mem_axis (hred : F.IsReduced) {c : C} {l : C × Bool} {e : Finset E}
    (ha : e ∈ chainEdges (S.axis c) (S.axisLength c)) :
    e ∉ chainEdges (S.link l) (S.linkLength l) := fun hl => by
  obtain ⟨x, hx⟩ := openFace_nonempty (s := e)
    (card_pos.1 (by rw [card_of_mem_chainEdges (S.axis_injOn c) ha]; norm_num))
  exact notMem_linkSet_of_mem_axis hred ha hx
    (Set.mem_iUnion.2 ⟨l, Set.mem_iUnion₂.2 ⟨e, hl, openFace_subset_convexHull _ hx⟩⟩)

/-- Sides at distinct corners and edges of a face which has no crossing twice share no edge. -/
theorem eq_of_mem_sides (hred : F.IsReduced) {P Q : C × Bool → Prop}
    (hP : ∀ k, P k → ¬ P (Frame.flip k)) (s s' : {k // P k} ⊕ {l // Q l}) (e : Finset E)
    (he : e ∈ chainEdges (Sum.elim (fun k => S.axis k.1.1) (fun l => S.link l.1) s)
      (Sum.elim (fun k => S.axisLength k.1.1) (fun l => S.linkLength l.1) s))
    (he' : e ∈ chainEdges (Sum.elim (fun k => S.axis k.1.1) (fun l => S.link l.1) s')
      (Sum.elim (fun k => S.axisLength k.1.1) (fun l => S.linkLength l.1) s')) : s = s' := by
  rcases s with ⟨⟨c, b⟩, hk⟩ | ⟨l, hl⟩ <;> rcases s' with ⟨⟨c', b'⟩, hk'⟩ | ⟨l', hl'⟩
  · obtain rfl : c = c' := S.eq_of_mem_axis _ _ e he he'
    rcases eq_or_ne b b' with rfl | hne
    · rfl
    · obtain rfl : b' = !b := Bool.eq_not.2 hne.symm
      exact absurd hk' (hP (c, b) hk)
  · exact absurd he' (notMem_link_of_mem_axis hred he)
  · exact absurd he (notMem_link_of_mem_axis hred he')
  · obtain rfl : l = l' := S.eq_of_mem_link _ _ e he he'
    rfl

namespace IsCut

variable (h : S.IsCut T R) (hred : F.IsReduced) (Tr : S.Trace T M) {node : M.TopPoint → E}
  (hmem : ∀ v : M.Event, node (.inl (.inr v)) ∈ S.axisPoints R v.1.1)
  (hmono : ∀ k : C × Bool,
    StrictMono fun i => S.axisPlace k.1 (node (.inl (.inr ⟨k, i⟩))))

include h in
/-- The boundary vertices along an edge of the link are run through once. -/
theorem rim_injOn_chainPoint (Tr : S.Trace T M) (e : C × Bool) :
    Set.InjOn (chainPoint (Tr.rim e) (Tr.rimLength e)) (Set.Icc 0 (Tr.rimLength e : ℝ)) :=
  h.isTransverse.isEmbedded.chainPoint_injOn (Tr.rim_injOn e) fun _ hi =>
    boundary_subset_edges ((Tr.mem_boundary _).2 ⟨e, Tr.step_mem hi⟩)

/-- A vertical arc is run through once. -/
theorem axis_injOn_chainPoint (S : FrameCells F E) (c : C) :
    Set.InjOn (chainPoint (S.axis c) (S.axisLength c)) (Set.Icc 0 (S.axisLength c : ℝ)) :=
  S.isEmbedded.chainPoint_injOn (S.axis_injOn c) fun i hi =>
    have hd : ({S.axis c i, S.axis c (i + 1)} : Finset E) ∈
        chainEdges (S.axis c) (S.axisLength c) := mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
    mem_edges.2 (exists_triangle_of_mem_chainEdges (.inl ⟨c, hd⟩))

include h in
/-- **The sides of a white face**: the vertical arcs at its corners, with the events, and the
edges of the link beside it, with the endpoints. -/
def whiteSides (k₀ : C × Bool) :
    FaceSides M.faceBefore M.faceAfter
      (fun p => Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) k₀)
      (M.WhiteGapOn k₀)
      ({k // Relation.EqvGen (fun a b => F.whiteNext a = b) k k₀} ⊕
        {e // Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under e) k₀}) where
  face := S.white k₀
  chain := Sum.elim (fun k => S.axis k.1.1) fun e => S.link e.1
  len := Sum.elim (fun k => S.axisLength k.1.1) fun e => S.linkLength e.1
  track := Sum.elim (fun k => S.axis k.1.1) fun e => Tr.rim e.1
  trackLen := Sum.elim (fun k => S.axisLength k.1.1) fun e => Tr.rimLength e.1
  num := Sum.elim (fun k => M.numEvents k.1.1) fun e => M.numEnds e.1
  place
    | .inl k, i => S.axisPlace k.1.1 (node (.inl (.inr ⟨k.1, i⟩)))
    | .inr e, i => Tr.endPlace ⟨e.1, i⟩
  item
    | .inl k, i => .inr ⟨k.1, i⟩
    | .inr e, i => .inl ⟨e.1, i⟩
  gap
    | .inl k, i => .corner k.1 i
    | .inr e, i => .whiteSide e.1 i
  isEmbedded := S.isEmbedded.subset fun t ht => (S.mem_triangles t).2 (.inl ⟨k₀, ht⟩)
  isDisc := S.isDisc_white k₀
  mem_boundary e := by simp [mem_boundary_white]
  eq_of_mem := eq_of_mem_sides hred
    (P := fun k => Relation.EqvGen (fun a b => F.whiteNext a = b) k k₀)
    fun k hk hk' => (hred k).2 (hk.trans _ _ _ hk'.symm)
  len_pos := by rintro (k | e) <;> simp [S.axisLength_pos, S.linkLength_pos]
  trackLen_pos := by rintro (k | e) <;> simp [S.axisLength_pos, Tr.rimLength_pos]
  chain_injOn := by rintro (k | e); exacts [S.axis_injOn _, S.link_injOn _]
  track_injOn := by rintro (k | e); exacts [axis_injOn_chainPoint S _, h.rim_injOn_chainPoint Tr _]
  track_space := by
    rintro (k | e)
    exacts [chainPoint_image_eq (S.axisLength_pos _),
      (chainPoint_image_eq Tr.rimLength_pos).trans (Tr.rim_space _)]
  track_zero := by rintro (k | e); exacts [rfl, Tr.rim_zero _]
  track_last := by rintro (k | e); exacts [rfl, Tr.rim_last _]
  place_mem := by
    rintro (k | e) i
    · exact (chainPoint_axisPlace (hmem ⟨k.1, i⟩)).1
    · exact ⟨Nat.cast_pos.2 (Tr.endPlace_mem _).1, Nat.cast_lt.2 (Tr.endPlace_mem ⟨e.1, i⟩).2⟩
  place_mono := by
    rintro (k | e)
    · exact hmono k.1
    · exact fun a b hab => Nat.cast_lt.2 (Tr.endPlace_strictMono e.1 hab)
  onFace_iff p := by
    constructor
    · rintro hp
      rcases p with ⟨e, i⟩ | ⟨k, i⟩
      exacts [⟨.inr ⟨e, hp⟩, i, rfl⟩, ⟨.inl ⟨k, hp⟩, i, rfl⟩]
    · rintro ⟨⟨k, hk⟩ | ⟨e, he⟩, i, rfl⟩
      exacts [hk, he]
  item_injective := by
    rintro (⟨k, hk⟩ | ⟨e, he⟩) (⟨k', hk'⟩ | ⟨e', he'⟩) i j hij <;>
      simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hij
    all_goals cases hij; exact ⟨rfl, rfl⟩
  gapOn_iff g := by
    constructor
    · rintro hg
      rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
      exacts [⟨.inl ⟨k, hg⟩, i, rfl⟩, ⟨.inr ⟨e, hg⟩, i, rfl⟩, hg.elim]
    · rintro ⟨⟨k, hk⟩ | ⟨e, he⟩, i, rfl⟩
      exacts [hk, he]
  gap_injective := by
    rintro (⟨k, hk⟩ | ⟨e, he⟩) (⟨k', hk'⟩ | ⟨e', he'⟩) i j hij <;> cases hij <;>
      exact ⟨rfl, rfl⟩
  before_after := by
    rintro (k | e) i
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

include h in
/-- **The sides of a black face**: the vertical arcs at its corners, with the events, and the
edges of the link beside it, with the letters. -/
def blackSides (k₀ : C × Bool) :
    FaceSides M.holeBefore M.holeAfter
      (fun p => Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) k₀)
      (M.BlackGapOn k₀)
      ({k // Relation.EqvGen (fun a b => F.under a = b) k k₀} ⊕
        {e // Relation.EqvGen (fun a b => F.under a = b) e k₀}) where
  face := S.black k₀
  chain := Sum.elim (fun k => S.axis k.1.1) fun e => S.link e.1
  len := Sum.elim (fun k => S.axisLength k.1.1) fun e => S.linkLength e.1
  track := Sum.elim (fun k => S.axis k.1.1) fun e => Tr.rim e.1
  trackLen := Sum.elim (fun k => S.axisLength k.1.1) fun e => Tr.rimLength e.1
  num := Sum.elim (fun k => M.numEvents k.1.1) fun e => M.numLetters e.1
  place
    | .inl k, i => S.axisPlace k.1.1 (node (.inl (.inr ⟨k.1, i⟩)))
    | .inr e, i => Tr.letterPlace ⟨e.1, i⟩
  item
    | .inl k, i => .inr ⟨k.1, i⟩
    | .inr e, i => .inl ⟨e.1, i⟩
  gap
    | .inl k, i => .corner k.1 i
    | .inr e, i => .blackSide e.1 i
  isEmbedded := S.isEmbedded.subset fun t ht => (S.mem_triangles t).2 (.inr ⟨k₀, ht⟩)
  isDisc := S.isDisc_black k₀
  mem_boundary e := by simp [mem_boundary_black]
  eq_of_mem := eq_of_mem_sides hred (P := fun k => Relation.EqvGen (fun a b => F.under a = b) k k₀)
    fun k hk hk' => (hred k).1 (hk.trans _ _ _ hk'.symm)
  len_pos := by rintro (k | e) <;> simp [S.axisLength_pos, S.linkLength_pos]
  trackLen_pos := by rintro (k | e) <;> simp [S.axisLength_pos, Tr.rimLength_pos]
  chain_injOn := by rintro (k | e); exacts [S.axis_injOn _, S.link_injOn _]
  track_injOn := by rintro (k | e); exacts [axis_injOn_chainPoint S _, h.rim_injOn_chainPoint Tr _]
  track_space := by
    rintro (k | e)
    exacts [chainPoint_image_eq (S.axisLength_pos _),
      (chainPoint_image_eq Tr.rimLength_pos).trans (Tr.rim_space _)]
  track_zero := by rintro (k | e); exacts [rfl, Tr.rim_zero _]
  track_last := by rintro (k | e); exacts [rfl, Tr.rim_last _]
  place_mem := by
    rintro (k | e) i
    · exact (chainPoint_axisPlace (hmem ⟨k.1, i⟩)).1
    · exact ⟨Nat.cast_pos.2 (Tr.letterPlace_mem _).1,
        Nat.cast_lt.2 (Tr.letterPlace_mem ⟨e.1, i⟩).2⟩
  place_mono := by
    rintro (k | e)
    · exact hmono k.1
    · exact fun a b hab => Nat.cast_lt.2 (Tr.letterPlace_strictMono e.1 hab)
  onFace_iff p := by
    constructor
    · rintro hp
      rcases p with ⟨e, i⟩ | ⟨k, i⟩
      exacts [⟨.inr ⟨e, hp⟩, i, rfl⟩, ⟨.inl ⟨k, hp⟩, i, rfl⟩]
    · rintro ⟨⟨k, hk⟩ | ⟨e, he⟩, i, rfl⟩
      exacts [hk, he]
  item_injective := by
    rintro (⟨k, hk⟩ | ⟨e, he⟩) (⟨k', hk'⟩ | ⟨e', he'⟩) i j hij <;>
      simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hij
    all_goals cases hij; exact ⟨rfl, rfl⟩
  gapOn_iff g := by
    constructor
    · rintro hg
      rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
      exacts [⟨.inl ⟨k, hg⟩, i, rfl⟩, hg.elim, ⟨.inr ⟨e, hg⟩, i, rfl⟩]
    · rintro ⟨⟨k, hk⟩ | ⟨e, he⟩, i, rfl⟩
      exacts [hk, he]
  gap_injective := by
    rintro (⟨k, hk⟩ | ⟨e, he⟩) (⟨k', hk'⟩ | ⟨e', he'⟩) i j hij <;> cases hij <;>
      exact ⟨rfl, rfl⟩
  before_after := by
    rintro (k | e) i
    exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

/-- The points of a white face are at their places on its sides. -/
theorem node_item_whiteSides (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (k₀ : C × Bool) (s) (j) :
    node (.inl ((h.whiteSides hred Tr hmem hmono k₀).item s j)) =
      (h.whiteSides hred Tr hmem hmono k₀).point s
        ((h.whiteSides hred Tr hmem hmono k₀).place s j) := by
  rcases s with k | e
  · exact (chainPoint_axisPlace (hmem ⟨k.1, j⟩)).2.symm
  · exact (hend _).trans (chainPoint_natCast (Tr.endPlace_mem ⟨e.1, j⟩).2.le).symm

/-- The points of a black face are at their places on its sides. -/
theorem node_item_blackSides (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l))
    (k₀ : C × Bool) (s) (j) :
    node (M.holeTop ((h.blackSides hred Tr hmem hmono k₀).item s j)) =
      (h.blackSides hred Tr hmem hmono k₀).point s
        ((h.blackSides hred Tr hmem hmono k₀).place s j) := by
  rcases s with k | e
  · exact (chainPoint_axisPlace (hmem ⟨k.1, j⟩)).2.symm
  · exact (hletter _).trans (chainPoint_natCast (Tr.letterPlace_mem ⟨e.1, j⟩).2.le).symm

include h hred in
/-- **The graph at the boundary of a face.** An edge of the graph off the boundary meets the
vertical arcs and the link only in its ends, and there at least three edges of the graph meet. -/
theorem three_le_card {e : Finset E} (he : e ∈ S.cutGraph R) (hb : e ∉ boundary R)
    {d : Finset E} (hd : (∃ c, d ∈ chainEdges (S.axis c) (S.axisLength c)) ∨
      ∃ l, d ∈ chainEdges (S.link l) (S.linkLength l))
    {z : E} (hze : z ∈ convexHull ℝ (e : Set E)) (hzd : z ∈ convexHull ℝ (d : Set E)) :
    z ∈ e ∧ 3 ≤ ((S.cutGraph R).filter (z ∈ ·)).card := by
  obtain ⟨hd2, τ', hτ', hdτ⟩ := exists_triangle_of_mem_chainEdges hd
  have heR := ((mem_cutGraph.1 he).resolve_left hb).1
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 heR
  obtain ⟨f, hfe, hf0, hzf⟩ := exists_mem_openFace hze
  have hzin : z ∈ e := by
    rcases eq_or_ne f e with rfl | hne
    · obtain ⟨-, -, -, τ, hτ, -, hzτ, -, -, -⟩ := h.exists_openFace he hb hzf
      obtain rfl := eq_of_mem_openFace hτ hτ' hzτ (convexHull_mono (coe_subset.2 hdτ) hzd)
      have := card_le_card (Canon.subset_of_mem_openFace
        (S.isEmbedded.affineIndependent τ' hτ') subset_rfl hdτ hzτ hzd)
      rw [S.isEmbedded.card_eq τ' hτ', hd2] at this
      omega
    · have := card_lt_card (hfe.ssubset_of_ne hne)
      obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm (by omega) hf0.card_pos : f.card = 1)
      rw [openFace_singleton, Set.mem_singleton_iff] at hzf
      exact hzf ▸ hfe (mem_singleton_self v)
  refine ⟨hzin, ?_⟩
  have hzR : z ∈ vertices R := mem_vertices.2 ⟨s, hs, hes hzin⟩
  by_cases hlink : z ∈ S.linkSet
  · have hzb := h.mem_vertices_boundary hzR hlink
    have hsub : insert e ((boundary R).filter (z ∈ ·)) ⊆ (S.cutGraph R).filter (z ∈ ·) := by
      intro g hg
      rcases mem_insert.1 hg with rfl | hg
      exacts [mem_filter.2 ⟨he, hzin⟩,
        mem_filter.2 ⟨mem_cutGraph.2 (.inl (mem_filter.1 hg).1), (mem_filter.1 hg).2⟩]
    have := card_le_card hsub
    rw [card_insert_of_notMem (fun hmem => hb (mem_filter.1 hmem).1),
      h.refinement.isSurface.card_boundary_eq_two hzb] at this
    omega
  rcases hd with ⟨c, hd⟩ | ⟨l, hd⟩
  swap
  · exact absurd (Set.mem_iUnion.2 ⟨l, Set.mem_iUnion₂.2 ⟨d, hd, hzd⟩⟩) hlink
  obtain ⟨g, hgd, hg0, hzg⟩ := exists_mem_openFace hzd
  obtain ⟨t, ht, hzt⟩ := h.exists_mem_of_mem_edge heR hzin
  rcases eq_or_ne g d with rfl | hne
  · have := (h.card_axis hred hd hzg ⟨t, ht, hzt⟩).2.1
    omega
  · obtain ⟨a, hat, -, hza⟩ := exists_mem_openFace hzt
    have h5 := (h.isTransverse.transversal t ht τ' hτ' a hat g (hgd.trans hdτ) z hza hzg hlink).1
    have := card_le_card hat
    rw [h.isTransverse.isEmbedded.card_eq t ht] at this
    have := card_lt_card (hgd.ssubset_of_ne hne)
    omega

include h in
/-- **The chords of a transverse surface do not cross.** -/
theorem isNonCrossing [Finite C] (hred : F.IsReduced) {St : State F}
    (Tr : S.Trace T St.toMarks) (P : Marks.Position St.toMarks E)
    (hgraph : P.graph = S.cutGraph R)
    (hwhite : ∀ k, P.white k = (S.whiteEdges R k).filter (· ∈ S.hanging R))
    (hblack : ∀ k, P.black k = (S.blackEdges R k).filter (· ∈ S.hanging R))
    (hend : ∀ p, P.node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (hletter : ∀ l, P.node (.inr l) = Tr.rim l.1 (Tr.letterPlace l))
    (hmem : ∀ v : St.Event, P.node (.inl (.inr v)) ∈ S.axisPoints R v.1.1)
    (hmono : ∀ k : C × Bool,
      StrictMono fun i => S.axisPlace k.1 (P.node (.inl (.inr ⟨k, i⟩))))
    (hface : ∀ p, Relation.ReflTransGen (EdgeLinked (P.white (St.faceCorner p)))
      (P.node (.inl p)) (P.node (.inl (St.faceMate p))))
    (hhole : ∀ p, Relation.ReflTransGen (EdgeLinked (P.black (St.holeCorner p)))
      (P.node (St.holeTop p)) (P.node (St.holeTop (St.holeMate p)))) :
    St.IsNonCrossing := by
  have hinter : ∀ {G : Finset (Finset E)}, G ⊆ S.cutGraph R \ boundary R → ∀ e ∈ G, ∀ f ∈ G,
      convexHull ℝ (e : Set E) ∩ convexHull ℝ (f : Set E) ⊆
        convexHull ℝ ((e ∩ f : Finset E) : Set E) := fun hG e he f hf z hz =>
    h.refinement.isEmbedded.edge_inter
      ((mem_cutGraph.1 (mem_sdiff.1 (hG he)).1).resolve_left (mem_sdiff.1 (hG he)).2).1
      ((mem_cutGraph.1 (mem_sdiff.1 (hG hf)).1).resolve_left (mem_sdiff.1 (hG hf)).2).1 hz.1 hz.2
  have hspace : ∀ {W Z : Finset (Finset E)},
      (∀ e ∈ W, ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E)) → ∀ e ∈ W,
      convexHull ℝ (e : Set E) ⊆ ⋃ t ∈ Z, convexHull ℝ (t : Set E) := fun hW e he => by
    obtain ⟨τ, hτ, hsub⟩ := hW e he
    exact (convexHull_min hsub (convex_convexHull ℝ _)).trans
      (Set.subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E)) hτ)
  have hWe : ∀ k, ∀ e ∈ P.white k, ∃ τ ∈ S.white k,
      (e : Set E) ⊆ convexHull ℝ (τ : Set E) := fun k e he => by
    rw [hwhite] at he
    classical exact (mem_filter.1 (mem_filter.1 he).1).2
  have hBe : ∀ k, ∀ e ∈ P.black k, ∃ τ ∈ S.black k,
      (e : Set E) ⊆ convexHull ℝ (τ : Set E) := fun k e he => by
    rw [hblack] at he
    classical exact (mem_filter.1 (mem_filter.1 he).1).2
  have hWsub : ∀ k, P.white k ⊆ S.cutGraph R \ boundary R := fun k e he => by
    rw [hwhite] at he
    classical exact (mem_filter.1 (mem_filter.1 he).1).1
  have hBsub : ∀ k, P.black k ⊆ S.cutGraph R \ boundary R := fun k e he => by
    rw [hblack] at he
    classical exact (mem_filter.1 (mem_filter.1 he).1).1
  -- the parts in the faces reach the boundary of their faces at their ends only
  have hends : ∀ (G : Finset (Finset E)) (z : E), G ⊆ S.cutGraph R \ boundary R →
      (G.filter (z ∈ ·)).card ≤ 2 →
      ((G.filter (z ∈ ·)).card = 2 → (P.graph.filter (z ∈ ·)).card ≤ 2) → ∀ e ∈ G,
      z ∈ convexHull ℝ (e : Set E) → ∀ d : Finset E, z ∈ convexHull ℝ (d : Set E) →
      ((∃ c, d ∈ chainEdges (S.axis c) (S.axisLength c)) ∨
        ∃ l, d ∈ chainEdges (S.link l) (S.linkLength l)) →
      z ∈ e ∧ (G.filter (z ∈ ·)).card = 1 := by
    intro G z hG hle htwo e he hze d hzd hd
    obtain ⟨hzin, h3⟩ :=
      h.three_le_card hred (mem_sdiff.1 (hG he)).1 (mem_sdiff.1 (hG he)).2 hd hze hzd
    have : 0 < (G.filter (z ∈ ·)).card := card_pos.2 ⟨e, mem_filter.2 ⟨he, hzin⟩⟩
    refine ⟨hzin, by_contra fun hne => ?_⟩
    have hle2 := hgraph ▸ htwo (by omega)
    exact absurd (h3.trans (le_of_eq_of_le (by congr 1) hle2)) (by norm_num)
  let W := fun k => h.whiteSides hred Tr hmem hmono k
  let B := fun k => h.blackSides hred Tr hmem hmono k
  refine St.isNonCrossing_of_charts (β := E) (fun p => St.WhiteGapOn (St.faceCorner p))
    (fun p q => Relation.EqvGen (fun a b => F.whiteNext a = b)
      (St.faceCorner q) (St.faceCorner p))
    (fun p => .refl _) (fun p => Classical.choice ?_) (fun p => St.BlackGapOn (St.holeCorner p))
    (fun p q => Relation.EqvGen (fun a b => F.under a = b) (St.holeCorner q) (St.holeCorner p))
    (fun p => .refl _) (fun p => Classical.choice ?_)
  · refine (W (St.faceCorner p)).nonempty_discChart (node := fun q => P.node (.inl q))
      (graph := P.white (St.faceCorner p))
      (h.node_item_whiteSides hred Tr hmem hmono hend _)
      (fun q => ⟨fun hq => (St.faceMate_same q).trans _ _ _ hq,
        fun hq => (St.faceMate_same q).symm.trans _ _ _ hq⟩)
      (fun q _ => St.faceMate_ne q) ?_ ?_ ?_ ?_
      (fun e he => P.card_eq_two (mem_sdiff.1 (P.white_subset _ he)).1) (hinter (hWsub _))
      (P.white_le _) (P.white_ends _) (hspace (hWe _)) (fun e he z hze hzb => ?_) fun q hq => ?_
    · rintro (q | q) hq <;> exact hq
    · rintro (q | q) hq <;> exact hq
    · rintro g g' (⟨k⟩ | ⟨k⟩)
      · simp [Marks.WhiteGapOn, Equiv.apply_symm_apply]
      · have hk : Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under (Frame.flip k)) k :=
          .rel _ _ (by simp [Frame.whiteNext])
        exact ⟨fun hg => hk.symm.trans _ _ _ hg, fun hg => hk.trans _ _ _ hg⟩
    · rintro g g' (⟨k⟩ | ⟨k⟩) hg
      · refine ⟨.inl ⟨k, hg⟩, .inr ⟨F.under.symm k, by simpa [Marks.WhiteGapOn] using hg⟩,
          S.axis k.1 (S.axisLength k.1), .inr ⟨rfl, rfl⟩, .inr ⟨rfl, ?_⟩⟩
        exact ((S.link_last (F.under.symm k)).trans (by simp)).symm
      · have hk : Relation.EqvGen (fun a b => F.whiteNext a = b) (F.under (Frame.flip k)) k :=
          .rel _ _ (by simp [Frame.whiteNext])
        exact ⟨.inr ⟨Frame.flip k, hg⟩, .inl ⟨k, hk.symm.trans _ _ _ hg⟩, S.axis k.1 0,
          .inl ⟨rfl, (S.link_zero (Frame.flip k)).symm⟩, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨d, hd, hzd⟩ := Set.mem_iUnion₂.1 hzb
      obtain ⟨hzin, h1⟩ := hends _ z (hWsub _) (P.white_le _ z)
        (fun h2 => P.two_valent _ z (.inl h2)) e he hze d hzd (((mem_boundary_white _ d).1 hd).imp
          (fun ⟨l, _, hl⟩ => ⟨l.1, hl⟩) fun ⟨l, _, hl⟩ => ⟨l, hl⟩)
      exact ⟨hzin, (P.white_ends _ z).1 h1⟩
    · exact P.white_eq hq ▸ hface q
  · refine (B (St.holeCorner p)).nonempty_discChart (node := fun q => P.node (St.holeTop q))
      (graph := P.black (St.holeCorner p))
      (h.node_item_blackSides hred Tr hmem hmono hletter _)
      (fun q => ⟨fun hq => (St.holeMate_same q).trans _ _ _ hq,
        fun hq => (St.holeMate_same q).symm.trans _ _ _ hq⟩)
      (fun q _ => St.holeMate_ne q) ?_ ?_ ?_ ?_
      (fun e he => P.card_eq_two (mem_sdiff.1 (P.black_subset _ he)).1) (hinter (hBsub _))
      (P.black_le _) (P.black_ends _) (hspace (hBe _)) (fun e he z hze hzb => ?_) fun q hq => ?_
    · rintro (q | q) hq <;> exact hq
    · rintro (q | q) hq <;> exact hq
    · rintro g g' (⟨k⟩ | ⟨k⟩)
      · exact Iff.rfl
      · have hk : Relation.EqvGen (fun a b => F.under a = b) k (F.under k) := .rel _ _ rfl
        exact ⟨fun hg => hk.symm.trans _ _ _ hg, fun hg => hk.trans _ _ _ hg⟩
    · rintro g g' (⟨k⟩ | ⟨k⟩) hg
      · exact ⟨.inl ⟨k, hg⟩, .inr ⟨k, hg⟩, S.axis k.1 0, .inl ⟨rfl, rfl⟩,
          .inl ⟨rfl, (S.link_zero k).symm⟩⟩
      · have hk : Relation.EqvGen (fun a b => F.under a = b) k (F.under k) := .rel _ _ rfl
        exact ⟨.inr ⟨k, hg⟩, .inl ⟨F.under k, hk.symm.trans _ _ _ hg⟩,
          S.axis (F.under k).1 (S.axisLength (F.under k).1), .inr ⟨rfl, (S.link_last k).symm⟩,
          .inr ⟨rfl, rfl⟩⟩
    · obtain ⟨d, hd, hzd⟩ := Set.mem_iUnion₂.1 hzb
      obtain ⟨hzin, h1⟩ := hends _ z (hBsub _) (P.black_le _ z)
        (fun h2 => P.two_valent _ z (.inr h2)) e he hze d hzd (((mem_boundary_black _ d).1 hd).imp
          (fun ⟨l, _, hl⟩ => ⟨l.1, hl⟩) fun ⟨l, _, hl⟩ => ⟨l, hl⟩)
      exact ⟨hzin, (P.black_ends _ z).1 h1⟩
    · exact P.black_eq hq ▸ hhole q

end IsCut

end FrameCells

end Canon.Flyping
