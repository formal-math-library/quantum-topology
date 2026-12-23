/-
Sides of mirrored patterns carried back.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.MirrorGaps

/-!
# Sides of mirrors

A trivial side of a mirrored pattern that keeps away from the ends of all edges of the unglued
regions gives a trivial side of the first pattern: segments, pieces, vertices and marks
correspond.

## Main results

* `PatternedComplex.Pattern.IsMirrorable.isTrivialSide_of_mirror`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable

open Equiv Function StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)} {hW : C.IsUngluable W}
  {T : (C.unglue hW).Pattern} (h : T.IsMirrorable)
include h

variable {col' : Place T.mirrorCount → Bool}

section Colour

variable (hc : h.mirror.IsColouring col')
  (hfalse : ∀ w ∈ W, col' ⟨w, 0⟩ = false ∧ col' ⟨w, Fin.last _⟩ = false)
include hc hfalse

/-- On the side an edge is either one of the unglued ones with points or keeps its number. -/
theorem side_cases {x : Place T.count} (hk : (C.unglue hW).kind x.1 = .lake)
    (hx : col' (T.mirrorPlace x) = true) :
    x.1 ∈ W ∧ T.count x.1 ≠ 0 ∧ 0 < x.2.1 ∧ x.2.1 < T.count x.1 ∨
      x.1 ∉ W ∧ C.kind x.1 = .lake ∧ T.mirrorCount x.1 = T.count x.1 := by
  have hle : x.2.1 ≤ T.count x.1 := Nat.le_of_lt_succ x.2.2
  by_cases hd : x.1 ∈ W
  · have h0 : x.2.1 ≠ 0 := fun e => by
      rw [show T.mirrorPlace x = ⟨x.1, 0⟩ from Place.ext_val rfl e, (hfalse _ hd).1] at hx
      cases hx
    have hn : T.count x.1 ≠ 0 := fun e => h0 (Nat.le_zero.1 (hle.trans e.le))
    have hlast : x.2.1 ≠ T.count x.1 := fun e => by
      rw [show T.mirrorPlace x = ⟨x.1, Fin.last _⟩ from
        Place.ext_val rfl (e.trans (h.mirrorCount_of_count hn).symm), (hfalse _ hd).2] at hx
      cases hx
    exact .inl ⟨hd, hn, Nat.pos_of_ne_zero h0, lt_of_le_of_ne hle hlast⟩
  · refine .inr ⟨hd, (kind_unglue_of_not_mem hW hd).symm.trans hk, by_contra fun e => ?_⟩
    obtain ⟨hn, -⟩ := h.changed_iff x.1 e
    rw [show T.mirrorPlace x = ⟨x.1, 0⟩ from
      Place.ext_val rfl (Nat.le_zero.1 (hle.trans hn.le)), (h.col_changed hc hfalse e).1] at hx
    cases hx

/-- The lift of a gap of the side is on the side and pulls back to it. -/
theorem sideLift_spec {x : Place T.count} (hk : (C.unglue hW).kind x.1 = .lake)
    (hx : col' (T.mirrorPlace x) = true) :
    C.kind (h.sideLift x).1 = .lake ∧ col' (h.sideLift x) = true ∧
      h.pullPlace (h.sideLift x) = x := by
  have hcol : col' (h.sideLift x) = true :=
    (hc.segment _ _ (h.gapSetoid_sideLift x)).symm.trans hx
  refine ⟨?_, hcol, ?_⟩
  all_goals rcases h.side_cases hc hfalse hk hx with ⟨hd, hn, -, -⟩ | ⟨hd, hl, he⟩
  · rw [sideLift, if_pos hd]
    exact (h.outer x.1 hd hn).2
  · rw [sideLift, if_neg hd]
    exact hl
  · have hg : T.count (C.glue x.1) = 0 := (h.outer x.1 hd hn).1
    have hf : C.flip (C.glue x.1) ∉ W := fun e => by
      have := hW.kind _ e
      rw [(h.outer x.1 hd hn).2] at this
      cases this
    have e : T.mirrorCount (C.flip (C.glue x.1)) ≠ T.count (C.flip (C.glue x.1)) := fun e =>
      hn <| (h.mirrorCount_of_count hn).symm.trans
        ((h.mirrorCount_glue_flip x.1).symm.trans (e.trans ((T.count_flip _).trans hg)))
    have hz : h.sideLift x = ⟨C.flip (C.glue x.1), ⟨x.2.1, lt_of_lt_of_le x.2.2
        (Nat.succ_le_succ
          ((count_le_mirrorCount (T := T) x.1).trans (h.mirrorCount_glue_flip x.1).ge))⟩⟩ :=
      if_pos hd
    rw [hz]
    obtain ⟨a₁, a₂⟩ := h.pullPlace_of_notMem (z := ⟨C.flip (C.glue x.1), ⟨x.2.1, _⟩⟩) e hf
    exact Place.ext_val
      (a₁.trans ((congrArg C.glue (C.flip_flip _)).trans (C.glue_glue x.1))) a₂
  · rw [sideLift, if_neg hd]
    obtain ⟨a₁, a₂⟩ := h.pullPlace_of_eq (z := T.mirrorPlace x) he
    exact Place.ext_val a₁ a₂

omit hfalse in
/-- A gap of the side of the mirror pulls back to one of the side. -/
theorem pullPlace_spec {z : Place T.mirrorCount} (hk : C.kind z.1 = .lake)
    (hz : col' z = true) :
    (C.unglue hW).kind (h.pullPlace z).1 = .lake ∧
      col' (T.mirrorPlace (h.pullPlace z)) = true ∧ h.sideLift (h.pullPlace z) = z := by
  have hzW : z.1 ∉ W := fun e => by
    have := hW.kind _ e
    rw [hk] at this
    cases this
  suffices hmain : h.sideLift (h.pullPlace z) = z ∧
      (C.unglue hW).kind (h.pullPlace z).1 = .lake by
    refine ⟨hmain.2, ?_, hmain.1⟩
    rw [hc.segment _ _ (h.gapSetoid_sideLift _), hmain.1, hz]
  by_cases e : T.mirrorCount z.1 = T.count z.1
  · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_eq e
    refine ⟨?_, (congrArg _ a₁).trans ((kind_unglue_of_not_mem hW hzW).trans hk)⟩
    rw [sideLift, if_neg (a₁.symm ▸ hzW)]
    exact Place.ext_val a₁ a₂
  · obtain ⟨a₁, a₂⟩ := h.pullPlace_of_notMem e hzW
    rcases (h.changed_iff z.1 e).2 with ⟨hd, -⟩ | ⟨-, hf, -⟩
    · exact absurd hd hzW
    have hd : (h.pullPlace z).1 ∈ W := a₁ ▸ hW.glue_mem _ hf
    refine ⟨?_, kind_unglue_of_mem hW hd⟩
    rw [sideLift, if_pos hd]
    refine Place.ext_val ?_ a₂
    show C.flip (C.glue (h.pullPlace z).1) = z.1
    rw [a₁, C.glue_glue, C.flip_flip]

/-- The gaps of the two sides correspond. -/
noncomputable def sideEquiv :
    T.sideGaps (fun x => col' (T.mirrorPlace x)) ≃ h.mirror.sideGaps col' where
  toFun x := ⟨h.sideLift x.1, (h.sideLift_spec hc hfalse x.2.1 x.2.2).1,
    (h.sideLift_spec hc hfalse x.2.1 x.2.2).2.1⟩
  invFun z := ⟨h.pullPlace z.1, (h.pullPlace_spec hc z.2.1 z.2.2).1,
    (h.pullPlace_spec hc z.2.1 z.2.2).2.1⟩
  left_inv x := Subtype.ext (h.sideLift_spec hc hfalse x.2.1 x.2.2).2.2
  right_inv z := Subtype.ext (h.pullPlace_spec hc z.2.1 z.2.2).2.2

/-- Segments of the two sides correspond. -/
theorem gapSetoid_sideLift_iff {x y : T.sideGaps fun x => col' (T.mirrorPlace x)} :
    h.mirror.gapSetoid (h.sideLift x.1) (h.sideLift y.1) ↔ T.gapSetoid x.1 y.1 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h.segment_back hc hfalse e (h.sideLift_spec hc hfalse x.2.1 x.2.2).2.1
    rwa [(h.sideLift_spec hc hfalse x.2.1 x.2.2).2.2,
      (h.sideLift_spec hc hfalse y.2.1 y.2.2).2.2] at this
  · exact Setoid.trans' _ (Setoid.symm' _ (h.gapSetoid_sideLift _))
      (Setoid.trans' _ ((h.segment_forward hc hfalse e).2 x.2.2) (h.gapSetoid_sideLift _))

/-- The next gaps of the two sides correspond. -/
theorem nextGap_sideLift {x : Place T.count} (hk : (C.unglue hW).kind x.1 = .lake)
    (hx : col' (T.mirrorPlace x) = true) :
    h.mirror.nextGap (h.sideLift x) = h.sideLift (T.nextGap x) := by
  rcases h.side_cases hc hfalse hk hx with ⟨hd, hn, -, hlt⟩ | ⟨hd, hl, he⟩
  · let p : Point T.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
    obtain ⟨-, -, -, e₁, e₂, -⟩ := h.mirrored_spec (p := p) hd
    obtain ⟨-, -, -, a₁, a₂, -⟩ := h.mirrored_spec (h.arc_mem (p := p) hd)
    have hz : h.sideLift x = h.mirror.gapBefore (h.copied p) :=
      have hs := h.sideLift_of_mem hd
      Place.ext_val (hs.1.trans e₁.symm) (hs.2.trans e₂.symm)
    have h₁ : h.mirror.nextGap (h.mirror.gapBefore (h.copied p)) =
        (h.arcMirror (h.copied p)).place := dif_pos (h.copied p).2.2
    have h₂ : T.nextGap x = (T.arc p).place := dif_pos hlt
    obtain ⟨s₁, s₂⟩ := h.sideLift_of_mem (x := (T.arc p).place) (h.arc_mem (p := p) hd)
    rw [hz, h₁, h₂, h.arcMirror_copied hd]
    exact Place.ext_val (a₁.trans s₁.symm) ((congrArg (· + 1) a₂).trans s₂.symm)
  · rw [h.sideLift_of_notMem hd]
    by_cases hlt : x.2.1 < T.count x.1
    · have h₁ : h.mirror.nextGap (T.mirrorPlace x) =
          (h.arcMirror (T.mirrorPoint ⟨x.1, ⟨x.2.1, hlt⟩⟩)).place :=
        dif_pos (lt_of_lt_of_eq hlt he.symm)
      have h₂ : T.nextGap x = (T.arc ⟨x.1, ⟨x.2.1, hlt⟩⟩).place := dif_pos hlt
      have ha : (T.arc ⟨x.1, ⟨x.2.1, hlt⟩⟩).1 ∉ W := fun e => hd <| by
        have := h.arc_self _ e
        rw [T.arc_arc] at this
        exact this ▸ e
      rw [h₁, h₂, h.arcMirror_point,
        h.sideLift_of_notMem (x := (T.arc ⟨x.1, ⟨x.2.1, hlt⟩⟩).place) ha]
      rfl
    · have h₁ : h.mirror.nextGap (T.mirrorPlace x) = ⟨C.next x.1, 0⟩ :=
        dif_neg fun e => hlt (lt_of_lt_of_eq (e : x.2.1 < T.mirrorCount x.1) he)
      have h₂ : T.nextGap x = ⟨(C.unglue hW).next x.1, 0⟩ := dif_neg hlt
      rw [h₁, h₂, h.sideLift_of_notMem fun e => hd ((hW.next_mem_iff x.1).1 e)]
      exact Place.ext_val rfl rfl

/-- The next gap stays on the side of the first pattern. -/
theorem side_nextGap_iff (x : Place T.count) :
    ((C.unglue hW).kind (T.nextGap x).1 = .lake ∧ col' (T.mirrorPlace (T.nextGap x)) = true) ↔
      ((C.unglue hW).kind x.1 = .lake ∧ col' (T.mirrorPlace x) = true) := by
  rw [T.kind_nextGap]
  exact and_congr_right fun hk => by
    rw [(h.isColouring_of_mirror hc hfalse).apply_nextGap hk]

/-- Pieces of the two sides correspond. -/
theorem faceSetoid_sideLift_iff {x y : T.sideGaps fun x => col' (T.mirrorPlace x)} :
    h.mirror.faceSetoid (h.sideLift x.1) (h.sideLift y.1) ↔ T.faceSetoid x.1 y.1 := by
  classical
  have hstep : ∀ u, C.kind (h.mirror.nextGap u).1 = .lake ∧ col' (h.mirror.nextGap u) = true ↔
      C.kind u.1 = .lake ∧ col' u = true := fun u => by
    rw [h.mirror.kind_nextGap]
    exact and_congr_right fun hk => by rw [hc.apply_nextGap hk]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · let key : Place T.mirrorCount → Option (Quotient T.faceSetoid) := fun u =>
      if C.kind u.1 = .lake ∧ col' u = true then some (Quotient.mk _ (h.pullPlace u)) else none
    have hle : h.mirror.faceSetoid ≤ Setoid.ker key := by
      refine Setoid.eqvGen_le ?_
      rintro u w rfl
      show key u = key (h.mirror.nextGap u)
      by_cases hu : C.kind u.1 = .lake ∧ col' u = true
      · simp only [key, if_pos hu, if_pos ((hstep u).2 hu)]
        obtain ⟨hk, ht, hl⟩ := h.pullPlace_spec hc hu.1 hu.2
        conv_rhs => rw [← hl, h.nextGap_sideLift hc hfalse hk ht]
        have hn := (h.side_nextGap_iff hc hfalse _).2 ⟨hk, ht⟩
        rw [(h.sideLift_spec hc hfalse hn.1 hn.2).2.2]
        exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _ rfl))
      · simp only [key, if_neg hu, if_neg (fun e => hu ((hstep u).1 e))]
    have := hle e
    have hx := h.sideLift_spec hc hfalse x.2.1 x.2.2
    have hy := h.sideLift_spec hc hfalse y.2.1 y.2.2
    simp only [Setoid.ker_def, key, if_pos (And.intro hx.1 hx.2.1),
      if_pos (And.intro hy.1 hy.2.1), hx.2.2, hy.2.2] at this
    exact Quotient.exact (Option.some.inj this)
  · let key : Place T.count → Option (Quotient h.mirror.faceSetoid) := fun u =>
      if (C.unglue hW).kind u.1 = .lake ∧ col' (T.mirrorPlace u) = true then
        some (Quotient.mk _ (h.sideLift u)) else none
    have hle : T.faceSetoid ≤ Setoid.ker key := by
      refine Setoid.eqvGen_le ?_
      rintro u w rfl
      show key u = key (T.nextGap u)
      by_cases hu : (C.unglue hW).kind u.1 = .lake ∧ col' (T.mirrorPlace u) = true
      · simp only [key, if_pos hu, if_pos ((h.side_nextGap_iff hc hfalse u).2 hu)]
        exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _
          (h.nextGap_sideLift hc hfalse hu.1 hu.2).symm))
      · simp only [key, if_neg hu, if_neg (fun e => hu ((h.side_nextGap_iff hc hfalse u).1 e))]
    have := hle e
    simp only [Setoid.ker_def, key, if_pos (show (C.unglue hW).kind x.1.1 = .lake ∧
      col' (T.mirrorPlace x.1) = true from x.2), if_pos (show (C.unglue hW).kind y.1.1 = .lake ∧
      col' (T.mirrorPlace y.1) = true from y.2)] at this
    exact Quotient.exact (Option.some.inj this)

omit hc h in
/-- The tails of the two sides are the same. -/
theorem side_tail_iff (d : Fin C.size) :
    ((C.unglue hW).kind d = .lake ∧ col' (T.mirrorPlace ⟨d, 0⟩) = true) ↔
      (C.kind d = .lake ∧ col' ⟨d, 0⟩ = true) := by
  have hp : T.mirrorPlace (⟨d, 0⟩ : Place T.count) = ⟨d, 0⟩ := Place.ext_val rfl rfl
  rw [hp]
  by_cases hd : d ∈ W
  · simp only [(hfalse d hd).1]
    simp
  · exact and_congr_left' (Eq.congr_left (kind_unglue_of_not_mem hW hd))

omit hfalse in
/-- An end of an edge on the side stays one along the edge. -/
theorem exists_end_gap_of_edge {a b : Fin C.size} (e : circleSetoid C.flip C.glue a b) :
    (∃ z : Place T.mirrorCount, z.1 = a ∧ col' z = true ∧
        (z.2.1 = 0 ∨ z.2.1 = T.mirrorCount a)) ↔
      ∃ z : Place T.mirrorCount, z.1 = b ∧ col' z = true ∧
        (z.2.1 = 0 ∨ z.2.1 = T.mirrorCount b) := by
  have key : ∀ (f : Perm (Fin C.size)) (hf : ∀ d, T.mirrorCount (f d) = T.mirrorCount d) (z),
      h.mirror.gapSetoid z (h.mirror.reverseGap f hf z) → col' z = true →
      (z.2.1 = 0 ∨ z.2.1 = T.mirrorCount z.1) →
      ∃ u : Place T.mirrorCount, u.1 = f z.1 ∧ col' u = true ∧
        (u.2.1 = 0 ∨ u.2.1 = T.mirrorCount (f z.1)) := by
    intro f hf z hz ht hend
    refine ⟨_, rfl, (hc.segment _ _ hz).symm.trans ht, ?_⟩
    show T.mirrorCount z.1 - z.2.1 = 0 ∨ T.mirrorCount z.1 - z.2.1 = T.mirrorCount (f z.1)
    have := hf z.1
    omega
  have step : ∀ (f : Perm (Fin C.size)) (hf : ∀ d, T.mirrorCount (f d) = T.mirrorCount d),
      (∀ d, f (f d) = d) → (∀ z, f z.1 ≠ z.1 → h.mirror.gapSetoid z (h.mirror.reverseGap f hf z)) →
      ∀ d, ((∃ z : Place T.mirrorCount, z.1 = d ∧ col' z = true ∧
          (z.2.1 = 0 ∨ z.2.1 = T.mirrorCount d)) ↔
        ∃ z : Place T.mirrorCount, z.1 = f d ∧ col' z = true ∧
          (z.2.1 = 0 ∨ z.2.1 = T.mirrorCount (f d))) := by
    intro f hf hff hgap d
    by_cases hd : f d = d
    · rw [hd]
    refine ⟨fun ⟨z, hz, ht, hend⟩ => ?_, fun ⟨z, hz, ht, hend⟩ => ?_⟩
    · subst hz
      exact key f hf z (hgap z hd) ht hend
    · have := key f hf z (hgap z (by rw [hz, hff]; exact Ne.symm hd)) ht
        (hend.imp id fun e => e.trans (congrArg T.mirrorCount hz).symm)
      rwa [hz, hff] at this
  induction e with
  | rel a b e =>
    rcases e with rfl | rfl
    · exact step C.flip T.mirrorCount_flip C.flip_flip
        (fun z _ => Relation.EqvGen.rel _ _ (Or.inl rfl)) a
    · exact step C.glue h.mirrorCount_glue C.glue_glue
        (fun z hz => Relation.EqvGen.rel _ _ (Or.inr ⟨hz, rfl⟩)) a
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The edge at a tail of the side keeps off the unglued regions. -/
theorem notMem_of_edge {a b : Fin C.size} (ha : col' ⟨a, 0⟩ = true)
    (e : circleSetoid C.flip C.glue a b) : b ∉ W := fun hb => by
  obtain ⟨z, hz, ht, hend⟩ :=
    (h.exists_end_gap_of_edge hc e).1 ⟨⟨a, 0⟩, rfl, ha, .inl rfl⟩
  subst hz
  rcases hend with e' | e'
  · rw [show z = ⟨z.1, 0⟩ from Place.ext_val rfl e', (hfalse _ hb).1] at ht
    cases ht
  · rw [show z = ⟨z.1, Fin.last _⟩ from Place.ext_val rfl e', (hfalse _ hb).2] at ht
    cases ht

/-- The edge at a tail of the side is one of the unglued complex. -/
theorem splitEdgeSetoid_of_edge {a b : Fin C.size} (ha : col' ⟨a, 0⟩ = true)
    (e : circleSetoid C.flip C.glue a b) : hW.splitEdgeSetoid a b := by
  let R : Setoid (Fin C.size) :=
    { r := fun u v => (circleSetoid C.flip C.glue a u ↔ circleSetoid C.flip C.glue a v) ∧
        (circleSetoid C.flip C.glue a u → hW.splitEdgeSetoid u v)
      iseqv :=
        ⟨fun u => ⟨Iff.rfl, fun _ => Setoid.refl' _ u⟩,
          fun h => ⟨h.1.symm, fun hv => Setoid.symm' _ (h.2 (h.1.2 hv))⟩,
          fun h h' => ⟨h.1.trans h'.1, fun hu => Setoid.trans' _ (h.2 hu) (h'.2 (h.1.1 hu))⟩⟩ }
  have hle : circleSetoid C.flip C.glue ≤ R := circleSetoid_le
    (fun u => ⟨⟨fun hu => Setoid.trans' _ hu (circleSetoid_left _ _ u),
      fun hu => Setoid.trans' _ hu (Setoid.symm' _ (circleSetoid_left _ _ u))⟩,
      fun _ => circleSetoid_left _ _ u⟩)
    (fun u => ⟨⟨fun hu => Setoid.trans' _ hu (circleSetoid_right _ _ u),
      fun hu => Setoid.trans' _ hu (Setoid.symm' _ (circleSetoid_right _ _ u))⟩,
      fun hu => by
        have := circleSetoid_right C.flip hW.keptGlue u
        rwa [hW.keptGlue_apply, if_neg (h.notMem_of_edge hc hfalse ha hu)] at this⟩)
  exact (hle e).2 (Setoid.refl' _ a)

/-- On the side the marks are those from before ungluing. -/
theorem mark_iff_of_side {d : Fin C.size} (hd : col' ⟨d, 0⟩ = true) :
    (C.unglue hW).mark d = true ↔ C.mark d = true := by
  rw [mark_unglue]
  refine ⟨fun e => e.elim id ?_, Or.inl⟩
  rintro ⟨x, -, hx, -, hxW, -, -⟩
  refine absurd hxW (h.notMem_of_edge hc hfalse hd ?_)
  exact circleSetoid_le (r := circleSetoid C.flip C.glue) (fun u => circleSetoid_left _ _ u)
    (fun u => by
      rw [hW.keptGlue_apply]
      split_ifs
      exacts [Setoid.refl' _ u, circleSetoid_right _ _ u]) hx

omit hfalse in
/-- Turning round a vertex keeps the colour of the tails. -/
theorem col_turn (hsep : C.HasSeparateCaps) {d : Fin C.size} (hd : C.kind d = .lake) :
    col' ⟨C.turn d, 0⟩ = col' ⟨d, 0⟩ := by
  rw [← h.mirror.nextGap_mateGap_zero d,
    hc.apply_nextGap (x := h.mirror.mateGap ⟨d, 0⟩) (hsep d hd)]
  exact (hc.segment _ _ ((h.mirror.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (by rw [hd]; decide)
    (by rw [fst_mateGap]; exact kind_boundaryMate_ne (by rw [hd]; decide))).2 (Or.inr rfl))).symm

/-- A tail of the side turns to one at the same vertex of the unglued complex. -/
theorem vertexSetoid_turn {d : Fin C.size} (hd : C.kind d = .lake) (ht : col' ⟨d, 0⟩ = true) :
    (C.unglue hW).vertexSetoid d (C.turn d) := by
  have hng : C.kind d ≠ .glued := by rw [hd]; decide
  have hdW : d ∉ W := fun e => hng (hW.kind d e)
  have hfix : C.glue d = d := C.glue_eq_self hng
  have hedge : circleSetoid C.flip C.glue d (C.boundaryMate d) :=
    circleSetoid_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix
  have hsplit : circleSetoid (C.unglue hW).flip (C.unglue hW).glue d (C.boundaryMate d) :=
    h.splitEdgeSetoid_of_edge hc hfalse ht hedge
  have hng' : (C.unglue hW).kind d ≠ .glued := by
    rw [kind_unglue_of_not_mem hW hdW]
    exact hng
  have hmate : C.boundaryMate d = (C.unglue hW).boundaryMate d := by
    refine (eq_or_eq_chainEnd (C.unglue hW).flip_flip (C.unglue hW).flip_ne
      (C.unglue hW).glue_glue ((C.unglue hW).glue_eq_self hng') ?_ hsplit).resolve_left
      (boundaryMate_ne hng)
    exact (hW.keptGlue_eq_self_iff _).2 (Or.inr (kind_boundaryMate_ne hng))
  have := vertexSetoid_next_boundaryMate (C := C.unglue hW) hng'
  rw [← hmate] at this
  exact this

/-- Vertices of the two sides correspond. -/
theorem vertexSetoid_side_iff (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {d e : Fin C.size} (hd : C.kind d = .lake) (ht : col' ⟨d, 0⟩ = true)
    (he : C.kind e = .lake) :
    (C.unglue hW).vertexSetoid d e ↔ C.vertexSetoid d e := by
  refine ⟨fun hde => ?_, fun hde => ?_⟩
  · refine Setoid.eqvGen_le (s := C.vertexSetoid) ?_ hde
    rintro a b (rfl | ⟨hk, rfl⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · by_cases ha : a ∈ W
      · rw [kind_unglue_of_mem hW ha] at hk
        cases hk
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨(kind_unglue_of_not_mem hW ha).symm.trans hk, ?_⟩)
        show C.next ((C.unglue hW).glue a) = _
        rw [glue_unglue, if_neg ha]
  · obtain ⟨n, rfl⟩ := ((vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide)
      (by rw [he]; decide)).1 hde).exists_nat_pow_eq
    clear he hde
    suffices C.kind ((C.turn ^ n) d) = .lake ∧
        col' ⟨(C.turn ^ n) d, 0⟩ = true ∧
        (C.unglue hW).vertexSetoid d ((C.turn ^ n) d) from this.2.2
    induction n with
    | zero => exact ⟨hd, ht, Setoid.refl' _ _⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ⟨?_, (h.col_turn hc hsep ih.1).trans ih.2.1,
        Setoid.trans' _ ih.2.2 (h.vertexSetoid_turn hc hfalse ih.1 ih.2.1)⟩
      rw [turn_apply]
      exact (C.kind_next _).trans (hsep _ ih.1)

/-- The marked tails of the two sides are the same. -/
theorem isMarkedTail_iff (d : Fin C.size) :
    T.IsMarkedTail (fun x => col' (T.mirrorPlace x)) d ↔ h.mirror.IsMarkedTail col' d := by
  constructor
  · rintro ⟨hm, hk, ht⟩
    obtain ⟨hk', ht'⟩ := (side_tail_iff hfalse d).1 ⟨hk, ht⟩
    exact ⟨(h.mark_iff_of_side hc hfalse ht').1 hm, hk', ht'⟩
  · rintro ⟨hm, hk', ht'⟩
    obtain ⟨hk, ht⟩ := (side_tail_iff hfalse d).2 ⟨hk', ht'⟩
    exact ⟨(h.mark_iff_of_side hc hfalse ht').2 hm, hk, ht⟩

/-- Branches of the two sides are the same. -/
theorem isBranch_iff (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) (d : Fin C.size) :
    T.IsBranch (fun x => col' (T.mirrorPlace x)) d ↔ h.mirror.IsBranch col' d := by
  refine (and_congr_left' (h.isMarkedTail_iff hc hfalse d)).trans (and_congr_right fun hd => ?_)
  refine Eq.to_iff (congrArg (3 ≤ ·) (Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)))
  refine (and_congr_left' (h.isMarkedTail_iff hc hfalse e)).trans (and_congr_right fun he => ?_)
  exact h.vertexSetoid_side_iff hc hfalse hsep hreg hd.2.1 hd.2.2 he.2.1

/-- **A disc side of the mirror is one of the first pattern.** -/
theorem isDiscSide_of_mirror (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hside : h.mirror.IsDiscSide col') : T.IsDiscSide fun x => col' (T.mirrorPlace x) := by
  obtain ⟨hconn, hcount⟩ := hside
  let Φ := h.sideEquiv hc hfalse
  refine ⟨fun x y => ?_, ?_⟩
  · have key : ∀ a b, Relation.EqvGen
        (fun a b : h.mirror.sideGaps col' =>
          h.mirror.gapSetoid a.1 b.1 ∨ h.mirror.faceSetoid a.1 b.1) a b →
        Relation.EqvGen (fun a b : T.sideGaps fun x => col' (T.mirrorPlace x) =>
          T.gapSetoid a.1 b.1 ∨ T.faceSetoid a.1 b.1) (Φ.symm a) (Φ.symm b) := by
      intro a b e
      induction e with
      | rel a b e =>
        obtain ⟨a, rfl⟩ := Φ.surjective a
        obtain ⟨b, rfl⟩ := Φ.surjective b
        rw [Φ.symm_apply_apply, Φ.symm_apply_apply]
        exact Relation.EqvGen.rel _ _ (e.imp (h.gapSetoid_sideLift_iff hc hfalse).1
          (h.faceSetoid_sideLift_iff hc hfalse).1)
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    simpa only [Φ.symm_apply_apply] using key _ _ (hconn (Φ x) (Φ y))
  · refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg Nat.cast ?_)
      (congrArg Nat.cast ?_)) (congrArg Nat.cast ?_)) hcount
    · exact Nat.card_congr (Quotient.congr
        (Equiv.subtypeEquivRight (side_tail_iff hfalse))
        fun a b => h.vertexSetoid_side_iff hc hfalse hsep hreg
          ((side_tail_iff hfalse a.1).1 a.2).1 ((side_tail_iff hfalse a.1).1 a.2).2
          ((side_tail_iff hfalse b.1).1 b.2).1)
    · exact Nat.card_congr (Quotient.congr Φ
        fun a b => (h.gapSetoid_sideLift_iff hc hfalse (x := a) (y := b)).symm)
    · exact Nat.card_congr (Quotient.congr Φ
        fun a b => (h.faceSetoid_sideLift_iff hc hfalse (x := a) (y := b)).symm)

end Colour

/-- **A trivial side of the mirror off the ends of the unglued edges gives one of the first
pattern.** -/
theorem isTrivialSide_of_mirror (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hside : h.mirror.IsTrivialSide col')
    (hfalse : ∀ w ∈ W, col' ⟨w, 0⟩ = false ∧ col' ⟨w, Fin.last _⟩ = false) :
    T.IsTrivialSide fun x => col' (T.mirrorPlace x) := by
  have hc := hside.isColouring
  refine ⟨h.isColouring_of_mirror hc hfalse,
    h.isDiscSide_of_mirror hc hfalse hsep hreg hside.isDiscSide, fun d e hd he => ?_,
    fun A hA hEven => ?_⟩
  · have hd' := (h.isBranch_iff hc hfalse hsep hreg d).1 hd
    have he' := (h.isBranch_iff hc hfalse hsep hreg e).1 he
    exact (h.vertexSetoid_side_iff hc hfalse hsep hreg hd'.1.2.1 hd'.1.2.2 he'.1.2.1).2
      (hside.branch_unique d e hd' he')
  · have hz : ∀ d ∈ A, T.mirrorCount d = 0 ∧ h.mirror.IsMarkedTail col' d := fun d hd => by
      obtain ⟨hm, hn, -⟩ := hA d hd
      rcases h.side_cases hc hfalse (x := ⟨d, 0⟩) hm.2.1 hm.2.2 with ⟨-, hne, -, -⟩ | ⟨-, -, he⟩
      · exact absurd hn hne
      · exact ⟨he.trans hn, (h.isMarkedTail_iff hc hfalse d).1 hm⟩
    refine hside.no_circle A (fun d hd => ?_) fun d hd => ?_
    · obtain ⟨hm, -, e, he, hne, hgap⟩ := hA d hd
      refine ⟨(hz d hd).2, (hz d hd).1, e, he, hne, ?_⟩
      have := (h.segment_forward hc hfalse hgap).2 hm.2.2
      exact Setoid.trans' _ (Setoid.trans' _ (show h.mirror.gapSetoid ⟨d, 0⟩ (T.mirrorPlace ⟨d, 0⟩)
        from (Place.ext_val rfl rfl : (⟨d, 0⟩ : Place T.mirrorCount) = _) ▸ Setoid.refl' _ _) this)
        ((Place.ext_val rfl rfl : T.mirrorPlace ⟨e, 0⟩ = ⟨e, 0⟩) ▸ Setoid.refl' _ _)
    · convert hEven d hd using 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun he => ?_)
      exact (h.vertexSetoid_side_iff hc hfalse hsep hreg (hz d hd).2.2.1 (hz d hd).2.2.2
        (hz e he).2.2.1).symm

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable
