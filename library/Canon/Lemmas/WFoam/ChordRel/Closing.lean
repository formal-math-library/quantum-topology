import Canon.Lemmas.WFoam.ChordRel.Switch
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# Joining edges and renaming ends

An unzip, an insertion and a stick-on of trivalent graphs all end in the same way: some edges
are joined at ends that disappear, the ends that remain are renamed, and the vertices and the
tangle ends are counted anew. Such a closing step (`WFoamB.ChordRel.Closing`) commutes with
every change of the words that respects concatenation and with putting a mark next to an end
that stays, keeps the equality of two writings of a diagram, and does not see on which of two
edges that it joins a mark next to the joined end is put.

## Main definitions

* `WFoamB.ChordRel.Closing`: a closing step, applied by `WFoamB.ChordRel.Closing.finish`.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow

variable {σ : Type}

/-! ### Two writings of one diagram -/

/-- A diagram is a writing of itself. -/
theorem relisted_refl (d : Diagram σ) : Relisted d d :=
  ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩

/-- Being writings of one diagram is symmetric. -/
theorem relisted_symm {d d' : Diagram σ} (h : Relisted d d') : Relisted d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Being writings of one diagram is transitive. -/
theorem relisted_trans {d d' d'' : Diagram σ} (h : Relisted d d') (h' : Relisted d' d'') :
    Relisted d d'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- Renaming the ends keeps two writings of one diagram writings of one. -/
theorem relisted_mapEnds {d d' : Diagram σ} (h : Relisted d d') (f : End → End) :
    Relisted (d.mapEnds f) (d'.mapEnds f) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- Joining at an end keeps two writings of one diagram writings of one. -/
theorem relisted_fuse {d d' : Diagram σ} (h : Relisted d d') (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (ε : End) : Relisted (Diagram.fuse ε d) (Diagram.fuse ε d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (relisted_iff d d').1 h
  have hI : d'.strandInto ε = d.strandInto ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map ht ha hb
        ((of_decide_eq_true pa : a.2.2 = ε).trans (of_decide_eq_true pb : b.2.2 = ε).symm)).symm
  have hF : d'.strandFrom ε = d.strandFrom ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map hs ha hb
        ((of_decide_eq_true pa : a.1 = ε).trans (of_decide_eq_true pb : b.1 = ε).symm)).symm
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (hI.trans hx)]
    exact h
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (hF.trans hy)]
      exact h
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        rw [Diagram.fuse_of_eq hx hy, Diagram.fuse_of_eq (hI.trans hx) (hF.trans hy)]
        exact (relisted_iff _ _).2 ⟨h1, h2, h3, h4, h5.erase x,
          congrArg (fun L => (x.2.1 : Cycle Mark) :: L) h6⟩
      · rw [Diagram.fuse_of_ne hx hy hxy, Diagram.fuse_of_ne (hI.trans hx) (hF.trans hy) hxy]
        exact (relisted_iff _ _).2 ⟨h1, h2, h3, h4, ((h5.erase x).erase y).cons _, h6⟩

/-- Joining at several ends keeps two writings of one diagram writings of one. -/
theorem relisted_foldr_fuse {d d' : Diagram σ} (h : Relisted d d') (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (εs : List End) :
    Relisted (εs.foldr Diagram.fuse d) (εs.foldr Diagram.fuse d') := by
  induction εs with
  | nil => exact h
  | cons ε εs ih =>
    exact relisted_fuse ih (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2 ε

/-- Joining at an end lists at most one closed component before those of the diagram. -/
theorem loops_fuse_cases (ε : End) (d : Diagram σ) :
    (Diagram.fuse ε d).loops = d.loops ∨ ∃ w, (Diagram.fuse ε d).loops = w :: d.loops := by
  unfold Diagram.fuse
  split
  · split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- A mark put last on the edge that stops at an end or first on the edge that starts there
gives, once the edges are joined, two writings of one diagram. -/
theorem relisted_fuse_appendAt_prependAt {ε : End} {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (h1 : ε ∈ d.stops) (h2 : ε ∈ d.starts) (m : Mark) :
    Relisted (Diagram.fuse ε (appendAt ε m d)) (Diagram.fuse ε (prependAt ε m d)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := same_fuse_appendAt_prependAt hs ht h1 h2 m
  have k6' : ((Diagram.fuse ε (prependAt ε m d)).loops.map fun w : List Mark =>
      (w : Cycle Mark)).Perm
        ((Diagram.fuse ε (appendAt ε m d)).loops.map fun w : List Mark => (w : Cycle Mark)) := by
    rw [← cycles_eq, ← cycles_eq]
    exact k6
  refine (relisted_iff _ _).2 ⟨k1, k2, k3, k4, k5, ?_⟩
  have hl := k6'.length_eq
  rcases loops_fuse_cases ε (appendAt ε m d) with e | ⟨u, e⟩ <;>
    rcases loops_fuse_cases ε (prependAt ε m d) with e' | ⟨u', e'⟩ <;>
    rw [e, e'] at k6' hl ⊢
  · rfl
  · simp [appendAt, prependAt] at hl
  · simp [appendAt, prependAt] at hl
  · have e0 : (prependAt ε m d).loops = (appendAt ε m d).loops := rfl
    rw [e0] at k6' ⊢
    rw [List.map_cons, List.map_cons] at k6' ⊢
    have hc := Multiset.coe_eq_coe.2 k6'
    rw [← Multiset.cons_coe, ← Multiset.cons_coe] at hc
    rw [(Multiset.cons_inj_left _).1 hc]

/-! ### The joining and the ends -/

/-- The ends left after joining at ends at each of which an edge stops and an edge starts. -/
theorem strandEnds_foldr_fuse {εs : List End} (hn : εs.Nodup) {d : Diagram σ}
    (hs : d.starts.Nodup) (ht : d.stops.Nodup) (hm : ∀ e ∈ εs, e ∈ d.starts ∧ e ∈ d.stops)
    {R : List End} (h : d.strandEnds.Perm (εs ++ εs ++ R)) :
    (εs.foldr Diagram.fuse d).strandEnds.Perm R := by
  rw [List.perm_iff_count]
  intro e
  have h' := h.count_eq e
  rw [List.count_append, List.count_append, count_strandEnds] at h'
  rw [count_strandEnds]
  obtain ⟨hs', ht'⟩ := nodup_foldr_fuse εs hs ht
  obtain ⟨hA, hB⟩ := mem_foldr_fuse hn hs ht hm e
  rw [hs'.count, ht'.count]
  rw [hs.count, ht.count, hn.count] at h'
  by_cases he : e ∈ εs
  · rw [if_pos he, if_pos (hm e he).1, if_pos (hm e he).2] at h'
    rw [if_neg fun x => (hA.1 x).2 he, if_neg fun x => (hB.1 x).2 he]
    omega
  · rw [if_neg he] at h'
    simp only [hA, hB, he, not_false_eq_true, and_true]
    omega

/-- An edge stops at an end that is not joined after the joining exactly when one did
before. -/
theorem isOut_foldr_fuse {εs : List End} (hn : εs.Nodup) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (hm : ∀ e ∈ εs, e ∈ d.starts ∧ e ∈ d.stops) {e : End} (he : e ∉ εs) :
    (εs.foldr Diagram.fuse d).isOut e = d.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, (mem_foldr_fuse hn hs ht hm e).2]
  exact and_iff_left he

/-! ### Closing steps -/

/-- The data of a closing step: the ends at which edges are joined, the new names of the
remaining ends, the number of tangle ends and the signs of the vertices that result. -/
structure Closing where
  /-- The ends at which edges are joined, the last one first. -/
  fused : List End
  /-- The new names of the ends that remain. -/
  ren : End → End
  /-- The number of tangle ends of the result. -/
  ends : ℕ
  /-- The signs of the vertices of the result. -/
  vertices : List Bool

namespace Closing

variable (P : Closing)

/-- The closing step applied to a diagram. -/
def finish (C : Diagram σ) : Diagram σ :=
  (((P.fused.foldr Diagram.fuse C).mapEnds P.ren).setVertices P.vertices).setEnds P.ends

/-- A diagram is ready for the closing step: its edges start at different ends and stop at
different ends, and at every end that is to be joined one edge stops and one starts. -/
def Ready (C : Diagram σ) : Prop :=
  C.starts.Nodup ∧ C.stops.Nodup ∧ P.fused.Nodup ∧
    ∀ e ∈ P.fused, e ∈ C.starts ∧ e ∈ C.stops

/-- The end `ε` stays: it is not joined, and no other end of the diagram that stays gets its
new name. -/
def Stays (ε : End) (C : Diagram σ) : Prop :=
  ε ∉ P.fused ∧ ∀ e ∈ C.starts ++ C.stops, e ∉ P.fused → P.ren e = P.ren ε → e = ε

/-- Being ready depends on the ends of the edges only, up to their order. -/
theorem Ready.congr {P : Closing} {C C' : Diagram σ} (h : P.Ready C)
    (e : (C'.strands.map fun s => (s.1, s.2.2)).Perm (C.strands.map fun s => (s.1, s.2.2))) :
    P.Ready C' := by
  have e1 : C'.starts.Perm C.starts := by
    have := e.map (fun p : End × End => p.1)
    simpa [Diagram.starts, List.map_map, Function.comp_def] using this
  have e2 : C'.stops.Perm C.stops := by
    have := e.map (fun p : End × End => p.2)
    simpa [Diagram.stops, List.map_map, Function.comp_def] using this
  exact ⟨e1.nodup_iff.2 h.1, e2.nodup_iff.2 h.2.1, h.2.2.1,
    fun x hx => ⟨e1.mem_iff.2 (h.2.2.2 x hx).1, e2.mem_iff.2 (h.2.2.2 x hx).2⟩⟩

/-- The chords are not changed by a closing step. -/
@[simp] theorem chords_finish (C : Diagram σ) : (P.finish C).chords = C.chords :=
  chords_foldr_fuse P.fused C

/-- The caps are not changed by a closing step. -/
@[simp] theorem caps_finish (C : Diagram σ) : (P.finish C).caps = C.caps :=
  (counts_foldr_fuse P.fused C).2.2

/-- The marks are not changed by a closing step, but for their order. -/
theorem marks_finish_perm (C : Diagram σ) : (P.finish C).marks.Perm C.marks := by
  have e : (P.finish C).marks = (P.fused.foldr Diagram.fuse C).marks := marks_mapEnds' _ _
  rw [e]
  exact marks_foldr_fuse_perm P.fused C

/-- A closing step commutes with a change of the words that respects concatenation. -/
theorem finish_reword {τ : Type} {φ : List Mark → List Mark}
    (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (cs : List τ) (C : Diagram σ) :
    P.finish (C.reword φ cs) = (P.finish C).reword φ cs := by
  have e : P.fused.foldr Diagram.fuse (C.reword φ cs) =
      (P.fused.foldr Diagram.fuse C).reword φ cs := by
    induction P.fused with
    | nil => rfl
    | cons ε εs ih => rw [List.foldr_cons, List.foldr_cons, ih, fuse_reword φ cs happ]
  unfold finish
  rw [e, mapEnds_reword]
  rfl

/-- A closing step commutes with replacing every mark by a word. -/
theorem finish_bindMarks (f : Mark → List Mark) (C : Diagram σ) :
    P.finish (C.bindMarks f) = (P.finish C).bindMarks f := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword, chords_finish,
    finish_reword P fun u v => List.flatMap_append]

/-- A closing step keeps two writings of one diagram writings of one. -/
theorem relisted_finish {C C' : Diagram σ} (h : Relisted C C') (hC : P.Ready C) :
    Relisted (P.finish C) (P.finish C') := by
  have h' := relisted_mapEnds (relisted_foldr_fuse h hC.1 hC.2.1 P.fused) P.ren
  exact ⟨rfl, rfl, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩

variable {P}

/-- A closing step commutes with putting a mark first at an end that stays. -/
theorem finish_prependAt {C : Diagram σ} (hC : P.Ready C) {ε : End} (hε : P.Stays ε C)
    (m : Mark) : P.finish (prependAt ε m C) = prependAt (P.ren ε) m (P.finish C) := by
  unfold finish
  rw [foldr_fuse_prependAt hε.1, mapEnds_prependAt fun e he h =>
    have he' := (mem_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2 e).1.1 he
    hε.2 e (List.mem_append_left _ he'.1) he'.2 h]
  rfl

/-- A closing step commutes with putting a mark last at an end that stays. -/
theorem finish_appendAt {C : Diagram σ} (hC : P.Ready C) {ε : End} (hε : P.Stays ε C)
    (m : Mark) : P.finish (appendAt ε m C) = appendAt (P.ren ε) m (P.finish C) := by
  unfold finish
  rw [foldr_fuse_appendAt hε.1, mapEnds_appendAt fun e he h =>
    have he' := (mem_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2 e).2.1 he
    hε.2 e (List.mem_append_right _ he'.1) he'.2 h]
  rfl

/-- The direction of an end that stays. -/
theorem isOut_finish {C : Diagram σ} (hC : P.Ready C) {ε : End} (hε : P.Stays ε C) :
    (P.finish C).isOut (P.ren ε) = C.isOut ε := by
  have e : ∀ X : Diagram σ, ∀ vs n x, ((X.setVertices vs).setEnds n).isOut x = X.isOut x :=
    fun _ _ _ _ => rfl
  unfold finish
  rw [e, Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_mapEnds, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨hx', hxf⟩ := (mem_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2 x).2.1 hx
    exact hε.2 x (List.mem_append_right _ hx') hxf hxe ▸ hx'
  · exact fun h => ⟨ε, (mem_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2 ε).2.2 ⟨h, hε.1⟩, rfl⟩

/-- A mark put last or first at an end that is joined gives two writings of one diagram. -/
theorem relisted_finish_appendAt_prependAt {C : Diagram σ} (hC : P.Ready C) {ε : End}
    (hε : ε ∈ P.fused) (m : Mark) :
    Relisted (P.finish (appendAt ε m C)) (P.finish (prependAt ε m C)) := by
  have key : ∀ εs : List End, εs.Nodup → ε ∈ εs → (∀ e ∈ εs, e ∈ C.starts ∧ e ∈ C.stops) →
      Relisted (εs.foldr Diagram.fuse (appendAt ε m C))
        (εs.foldr Diagram.fuse (prependAt ε m C)) := by
    intro εs
    induction εs with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons ε₁ εs ih =>
      intro hn hmem hm
      have hn' := List.nodup_cons.1 hn
      have hm' := fun e he => hm e (List.mem_cons_of_mem _ he)
      rw [List.foldr_cons, List.foldr_cons]
      by_cases h : ε ∈ εs
      · have hA := nodup_foldr_fuse εs (d := appendAt ε m C)
          (by rw [starts_appendAt]; exact hC.1) (by rw [stops_appendAt]; exact hC.2.1)
        exact relisted_fuse (ih hn'.2 h hm') hA.1 hA.2 ε₁
      · have he : ε = ε₁ := (List.mem_cons.1 hmem).resolve_right h
        subst he
        rw [foldr_fuse_appendAt h, foldr_fuse_prependAt h]
        have hnd := nodup_foldr_fuse εs hC.1 hC.2.1
        have hx := mem_foldr_fuse hn'.2 hC.1 hC.2.1 hm' ε
        exact relisted_fuse_appendAt_prependAt hnd.1 hnd.2
          (hx.2.2 ⟨(hm ε List.mem_cons_self).2, h⟩) (hx.1.2 ⟨(hm ε List.mem_cons_self).1, h⟩) m
  have hset : ∀ {A B : Diagram σ}, Relisted A B →
      Relisted ((A.setVertices P.vertices).setEnds P.ends)
        ((B.setVertices P.vertices).setEnds P.ends) :=
    fun h => ⟨rfl, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  exact hset (relisted_mapEnds (key P.fused hC.2.2.1 hε hC.2.2.2) P.ren)

/-- A closing step gives a diagram with its skeleton when the ends that are not joined are
renamed to the ends of the resulting skeleton. -/
theorem hasSkeleton_finish {C : Diagram σ} (hC : P.Ready C) {R : List End}
    (h : C.strandEnds.Perm (P.fused ++ P.fused ++ R))
    (hR : (R.map P.ren).Perm (skelEnds P.ends P.vertices.length C.caps)) :
    (P.finish C).HasSkeleton := by
  unfold HasSkeleton
  rw [skeletonEnds_eq]
  have e : (P.finish C).strandEnds =
      (P.fused.foldr Diagram.fuse C).strandEnds.map P.ren := strandEnds_mapEnds _ _
  rw [e, caps_finish]
  exact ((strandEnds_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2 h).map P.ren).trans hR

end Closing

end WFoamB.ChordRel
