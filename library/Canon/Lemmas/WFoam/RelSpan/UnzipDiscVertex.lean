import Canon.Lemmas.WFoam.RelSpan.DiscGlue
import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.RelSpan.Frame

/-!
# The unzip of a capped edge, equal diagrams and the relation VI

The unzip of the capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`), on formal combinations of arrow diagrams, sends the difference
of two diagrams that are equal as diagrams on a skeleton and the relation VI into the linear
span of the relations of arrow diagrams on foam skeleta.

A change of the strands of a diagram that keeps their ends, made before the unzip, is a change
of the strands of the unzipped diagram (`WFoamB.Diagram.DiscFrame.discGlue_edit`). For the
relation VI at another vertex the three unzipped diagrams are those of a relation VI at the
renumbered vertex; at the vertex of the unzipped edge the arrow end on the stem goes to one of
the two copies, where it is the arrow end on the inner or on the outer edge, and the three
terms cancel.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- Diagrams that are equal as diagrams on a skeleton have equal unzips of a capped edge. -/
theorem Same.discGlue {d d' : Diagram σ} (h : Same d d') (v c : ℕ) (x1 x2 : Strand)
    (a b : List Mark) : Same (discGlue v c x1 x2 a b d) (discGlue v c x1 x2 a b d') := by
  obtain ⟨he, hv, hc, hch, hs, hl⟩ := h
  unfold Diagram.discGlue
  rw [he, hv, hc, hch]
  exact Same.setVertices _ (Same.mapEnds _
    ⟨rfl, rfl, rfl, rfl, ((hs.filter _).cons _).cons _, hl⟩)

/-- The renumbering of the ends after the removal of the vertex `v` is injective on the ends
that are not legs of `v`. -/
theorem map_shiftDown_inj {v : ℕ} {e e' : End} (he : ∀ l, e ≠ End.leg v l)
    (he' : ∀ l, e' ≠ End.leg v l)
    (h : End.map id (shiftDown [v]) id e = End.map id (shiftDown [v]) id e') : e = e' := by
  rcases e with i | ⟨u, l⟩ | k <;> rcases e' with i' | ⟨u', l'⟩ | k'
  · exact h
  · cases h
  · cases h
  · cases h
  · have h' : End.leg (shiftDown [v] u) l = End.leg (shiftDown [v] u') l' := h
    obtain ⟨h1, h2⟩ := leg_inj.1 h'
    have hu : u ≠ v := fun e => he l (by rw [e]; rfl)
    have hu' : u' ≠ v := fun e => he' l' (by rw [e]; rfl)
    rw [shiftDown_one_inj h1 hu hu', h2]
  · cases h
  · cases h
  · cases h
  · exact h

/-- The renumbering of the ends after the removal of a vertex sends only a cap to this cap. -/
theorem map_shiftDown_eq_cap {v k : ℕ} {e : End}
    (h : End.map id (shiftDown [v]) id e = End.cap k) : e = End.cap k := by
  rcases e with i | ⟨u, l⟩ | k'
  · cases h
  · cases h
  · exact h

/-- An end away from the unzip of the capped edge from the stem of the vertex `v` to the cap
`c`, in a diagram with `n` caps: no leg of `v`, neither the cap `c` nor the new cap `n`. -/
def Away (v c n : ℕ) (e : End) : Prop :=
  (∀ l, e ≠ End.leg v l) ∧ e ≠ End.cap c ∧ e ≠ End.cap n

/-- The configuration in which a capped edge is unzipped: a diagram with its skeleton in which
the strand with the word `w` runs from the stem of the vertex `v` to the cap `c`, and the
strands `y1` and `y2` stop at the inner and at the outer leg of `v`. -/
structure DiscFrame (v c : ℕ) (X : Diagram σ) (w : List Mark) (y1 y2 : Strand) : Prop where
  /-- The diagram has its skeleton. -/
  skeleton : X.HasSkeleton
  /-- The capped edge starts at the stem of the vertex. -/
  stem : X.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)
  /-- The strand that stops at the inner leg of the vertex. -/
  inner : X.strandInto (End.leg v 1) = some y1
  /-- The strand that stops at the outer leg of the vertex. -/
  outer : X.strandInto (End.leg v 2) = some y2

namespace DiscFrame

variable {v c : ℕ} {X : Diagram σ} {w : List Mark} {y1 y2 : Strand}

/-- The unzip of the capped edge of the configuration, in closed form. -/
theorem discUnzipWith_eq (h : DiscFrame v c X w y1 y2) (a b : List Mark) :
    discUnzipWith v c a b X = discGlue v c y1 y2 a b X :=
  Diagram.discUnzipWith_eq h.skeleton h.stem h.inner h.outer a b

/-- In the configuration of an unzip of a capped edge, the edge from the stem of the vertex `v` to
the cap `c` is a strand of the diagram. -/
theorem mem_stem (h : DiscFrame v c X w y1 y2) : (End.leg v 0, w, End.cap c) ∈ X.strands :=
  List.mem_of_find?_eq_some h.stem

/-- In the configuration of an unzip of a capped edge, `y1` is a strand of the diagram. -/
theorem mem_inner (h : DiscFrame v c X w y1 y2) : y1 ∈ X.strands :=
  List.mem_of_find?_eq_some h.inner

/-- In the configuration of an unzip of a capped edge, `y2` is a strand of the diagram. -/
theorem mem_outer (h : DiscFrame v c X w y1 y2) : y2 ∈ X.strands :=
  List.mem_of_find?_eq_some h.outer

/-- In the configuration of an unzip of a capped edge, the strand `y1` stops at the inner leg of the
vertex `v`. -/
theorem stop_inner (h : DiscFrame v c X w y1 y2) : y1.2.2 = End.leg v 1 := by
  simpa using List.find?_some h.inner

/-- In the configuration of an unzip of a capped edge, the strand `y2` stops at the outer leg of the
vertex `v`. -/
theorem stop_outer (h : DiscFrame v c X w y1 y2) : y2.2.2 = End.leg v 2 := by
  simpa using List.find?_some h.outer

/-- No strand starts at the inner leg, at the outer leg or at the cap of the configuration,
and no strand stops at the stem. -/
theorem ends_ne (h : DiscFrame v c X w y1 y2) {t : Strand} (ht : t ∈ X.strands) :
    t.1 ≠ End.leg v 1 ∧ t.1 ≠ End.leg v 2 ∧ t.1 ≠ End.cap c ∧ t.2.2 ≠ End.leg v 0 := by
  have hst : t.1 ∈ X.starts := List.mem_map.2 ⟨t, ht, rfl⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact h.skeleton.not_mem_stops hst (List.mem_map.2 ⟨y1, h.mem_inner, h.stop_inner.trans e.symm⟩)
  · exact h.skeleton.not_mem_stops hst (List.mem_map.2 ⟨y2, h.mem_outer, h.stop_outer.trans e.symm⟩)
  · exact h.skeleton.not_mem_stops hst (List.mem_map.2 ⟨_, h.mem_stem, e.symm⟩)
  · exact h.skeleton.not_mem_stops (List.mem_map.2 ⟨_, h.mem_stem, rfl⟩)
      (List.mem_map.2 ⟨t, ht, e⟩)

/-- No strand has the new cap as an end. -/
theorem ne_cap_caps (h : DiscFrame v c X w y1 y2) {t : Strand} (ht : t ∈ X.strands) :
    t.1 ≠ End.cap X.caps ∧ t.2.2 ≠ End.cap X.caps := by
  have key : ∀ e, (t.1 = e ∨ t.2.2 = e) → e ≠ End.cap X.caps := fun e he hc =>
    cap_caps_not_mem_skeletonEnds X (hc ▸ (h.skeleton.mem_iff.1 (mem_strandEnds.2 ⟨t, ht, he⟩)))
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-- The strand that starts at the stem is the capped edge. -/
theorem eq_stem_of_start (h : DiscFrame v c X w y1 y2) {t : Strand} (ht : t ∈ X.strands)
    (e : t.1 = End.leg v 0) : t = (End.leg v 0, w, End.cap c) := by
  have h1 := strandFrom_eq_some_of_mem h.skeleton.nodup_starts ht
  rw [e, h.stem] at h1
  exact (Option.some.inj h1).symm

/-- The strand that stops at the cap is the capped edge. -/
theorem eq_stem_of_stop (h : DiscFrame v c X w y1 y2) {t : Strand} (ht : t ∈ X.strands)
    (e : t.2.2 = End.cap c) : t = (End.leg v 0, w, End.cap c) :=
  List.inj_on_of_nodup_map h.skeleton.nodup_stops ht h.mem_stem e

/-- The strands that the unzip keeps have their ends away from the unzip. -/
theorem away_of_mem_discRest (h : DiscFrame v c X w y1 y2) {t : Strand}
    (ht : t ∈ discRest v X.strands) :
    t ∈ X.strands ∧ Away v c X.caps t.1 ∧ Away v c X.caps t.2.2 := by
  unfold discRest at ht
  obtain ⟨htm, hp⟩ := List.mem_filter.1 ht
  obtain ⟨p0, p1, p2⟩ := of_decide_eq_true hp
  obtain ⟨q1, q2, q3, q4⟩ := h.ends_ne htm
  obtain ⟨r1, r2⟩ := h.ne_cap_caps htm
  refine ⟨htm, ⟨fun l => ?_, q3, r1⟩, ⟨fun l => ?_, fun e => ?_, r2⟩⟩
  · fin_cases l
    · exact p0
    · exact q1
    · exact q2
  · fin_cases l
    · exact q4
    · exact p1
    · exact p2
  · exact p0 (congrArg Prod.fst (h.eq_stem_of_stop htm e))

/-- The strand into the inner leg starts away from the unzip. -/
theorem away_inner (h : DiscFrame v c X w y1 y2) : Away v c X.caps y1.1 := by
  obtain ⟨q1, q2, q3, -⟩ := h.ends_ne h.mem_inner
  refine ⟨fun l => ?_, q3, (h.ne_cap_caps h.mem_inner).1⟩
  fin_cases l
  · intro e
    have := h.eq_stem_of_start h.mem_inner e
    have h2 := h.stop_inner
    rw [this] at h2
    exact leg_ne_cap _ _ _ h2.symm
  · exact q1
  · exact q2

/-- The strand into the outer leg starts away from the unzip. -/
theorem away_outer (h : DiscFrame v c X w y1 y2) : Away v c X.caps y2.1 := by
  obtain ⟨q1, q2, q3, -⟩ := h.ends_ne h.mem_outer
  refine ⟨fun l => ?_, q3, (h.ne_cap_caps h.mem_outer).1⟩
  fin_cases l
  · intro e
    have := h.eq_stem_of_start h.mem_outer e
    have h2 := h.stop_outer
    rw [this] at h2
    exact leg_ne_cap _ _ _ h2.symm
  · exact q1
  · exact q2

/-- A change of the strands that keeps their ends, made before the unzip of a capped edge, is
a change of the strands of the unzipped diagram: by `E'` on the renumbered strands away from
the unzip, and on the two new strands as prescribed. -/
theorem discGlue_edit (h : DiscFrame v c X w y1 y2) {E E' : Strand → Strand}
    (φ : List Mark → List Mark) (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2)
    {a b a' b' : List Mark}
    (hrest : ∀ t : Strand, Away v c X.caps t.1 → Away v c X.caps t.2.2 →
      E' (End.map id (shiftDown [v]) id t.1, t.2.1, End.map id (shiftDown [v]) id t.2.2) =
        (End.map id (shiftDown [v]) id t.1, (E t).2.1, End.map id (shiftDown [v]) id t.2.2))
    (h1 : E' (End.map id (shiftDown [v]) id y1.1, y1.2.1 ++ a, End.cap c) =
      (End.map id (shiftDown [v]) id y1.1, (E y1).2.1 ++ a', End.cap c))
    (h2 : E' (End.map id (shiftDown [v]) id y2.1, y2.2.1 ++ b, End.cap X.caps) =
      (End.map id (shiftDown [v]) id y2.1, (E y2).2.1 ++ b', End.cap X.caps)) :
    (discGlue v c y1 y2 a b X).edit E' φ = discGlue v c (E y1) (E y2) a' b' (X.edit E φ) := by
  unfold Diagram.discGlue edit mapEnds setStrands setVertices
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [discRest_map v hE, (hE y1).1, (hE y2).1]
  simp only [List.map_cons, List.map_map]
  congr 1
  refine congrArg₂ List.cons h2 (congrArg₂ List.cons h1 (List.map_congr_left fun t ht => ?_))
  obtain ⟨-, a1, a2⟩ := h.away_of_mem_discRest ht
  simp only [Function.comp_apply, (hE t).1, (hE t).2]
  exact hrest t a1 a2

/-- A change of the strands that keeps their ends keeps the configuration. -/
theorem edit (h : DiscFrame v c X w y1 y2) {E : Strand → Strand} (φ : List Mark → List Mark)
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) :
    DiscFrame v c (X.edit E φ) (E (End.leg v 0, w, End.cap c)).2.1 (E y1) (E y2) := by
  refine ⟨h.skeleton.edit φ hE, ?_, ?_, ?_⟩
  · rw [strandFrom_edit φ hE, h.stem, Option.map_some]
    refine congrArg some (Prod.ext ?_ (Prod.ext rfl ?_))
    · exact (hE _).1
    · exact (hE _).2
  · rw [strandInto_edit φ hE, h.inner, Option.map_some]
  · rw [strandInto_edit φ hE, h.outer, Option.map_some]

/-- In the configuration the capped edge can be unzipped. -/
theorem discUnzippable (h : DiscFrame v c X w y1 y2) : DiscUnzippable v c X :=
  ⟨by unfold isOut; rw [h.inner]; rfl, by unfold isOut; rw [h.outer]; rfl, w, h.stem⟩

/-- The direction of an end away from the unzip of a capped edge is the direction of the
renumbered end in the unzipped diagram. -/
theorem isOut_discGlue (h : DiscFrame v c X w y1 y2) (a b : List Mark) {ε : End}
    (hε : Away v c X.caps ε) :
    (discGlue v c y1 y2 a b X).isOut (End.map id (shiftDown [v]) id ε) = X.isOut ε := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  unfold Diagram.discGlue stops mapEnds setStrands setVertices
  simp only [strands_mk, List.map_cons, List.map_map, List.mem_cons, List.mem_map,
    Function.comp_apply]
  constructor
  · rintro (e | e | ⟨t, ht, e⟩)
    · exact absurd (map_shiftDown_eq_cap (k := X.caps) e) hε.2.2
    · exact absurd (map_shiftDown_eq_cap (k := c) e) hε.2.1
    · obtain ⟨htm, -, a2⟩ := h.away_of_mem_discRest ht
      exact ⟨t, htm, map_shiftDown_inj a2.1 hε.1 e⟩
  · rintro ⟨t, ht, e⟩
    refine Or.inr (Or.inr ⟨t, ?_, by rw [e]⟩)
    unfold discRest
    refine List.mem_filter.2 ⟨ht, decide_eq_true ⟨fun e0 => ?_, ?_, ?_⟩⟩
    · have := h.eq_stem_of_start ht e0
      rw [this] at e
      exact hε.2.1 e.symm
    · rw [e]
      exact hε.1 1
    · rw [e]
      exact hε.1 2

end DiscFrame

/-! ### An arrow end moved next to an end of the skeleton -/

/-- A strand that does not have the end `ε` is not changed when a mark is put next to `ε`. -/
theorem insertStrand_of_ne {ε p q : End} (x : Mark) (W : List Mark) (h1 : p ≠ ε) (h2 : q ≠ ε) :
    insertStrand ε x (p, W, q) = (p, W, q) := by
  unfold insertStrand
  rw [if_neg h1, if_neg h2]

/-- A mark put next to the end where a strand starts is its first mark. -/
theorem insertStrand_of_start {ε p : End} (x : Mark) (W : List Mark) (q : End) (h : p = ε) :
    insertStrand ε x (p, W, q) = (p, x :: W, q) := by
  unfold insertStrand
  rw [if_pos h]

/-- A mark put next to the end where a strand stops is its last mark. -/
theorem insertStrand_of_stop {ε p q : End} (x : Mark) (W : List Mark) (h1 : p ≠ ε)
    (h2 : q = ε) : insertStrand ε x (p, W, q) = (p, W ++ [x], q) := by
  unfold insertStrand
  rw [if_neg h1, if_pos h2]

/-- The strand `s` in which the mark `m` is removed and then put next to the end `ε`, if `ε`
is an end of `s`. -/
def moveStrand (ε : End) (m : Mark) (s : Strand) : Strand := insertStrand ε m (rmS m s)

/-- Moving a mark on a strand keeps the ends of the strand. -/
theorem moveStrand_ends (ε : End) (m : Mark) (s : Strand) :
    (moveStrand ε m s).1 = s.1 ∧ (moveStrand ε m s).2.2 = s.2.2 :=
  insertStrand_ends ε m (rmS m s)

/-- A diagram in which a mark is removed and then put next to an end is the diagram with its
strands changed accordingly. -/
theorem insertAt_bindMarks_rmF (ε : End) (m : Mark) (X : Diagram σ) :
    insertAt ε m (X.bindMarks (rmF m)) =
      X.edit (moveStrand ε m) (fun w => w.flatMap (rmF m)) := by
  rw [insertAt_eq_edit]
  unfold edit bindMarks setStrands setLoops
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  rfl

/-- Removing a mark from a word twice is removing it once. -/
theorem flatMap_rmF_flatMap_rmF (m : Mark) (u : List Mark) :
    (u.flatMap (rmF m)).flatMap (rmF m) = u.flatMap (rmF m) := by
  rw [flatMap_rmF, flatMap_rmF, List.filter_filter]
  simp only [Bool.and_self]

/-- Moving a mark on a strand that carries it next to an end forgets where it was. -/
theorem moveStrand_moveStrand (ε ε' : End) (m : Mark) (s : Strand) :
    moveStrand ε m (moveStrand ε' m s) = moveStrand ε m s := by
  have key : rmS m (insertStrand ε' m (rmS m s)) = rmS m s := by
    unfold insertStrand rmS
    split_ifs
    · simp only [List.flatMap_cons, ArrowOp.rmF_self, List.nil_append, flatMap_rmF_flatMap_rmF]
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, ArrowOp.rmF_self,
        List.append_nil, flatMap_rmF_flatMap_rmF]
    · simp only [flatMap_rmF_flatMap_rmF]
  unfold moveStrand
  rw [key]

/-- Two changes of the strands, one after the other. -/
theorem edit_edit (E E' : Strand → Strand) (φ φ' : List Mark → List Mark) (X : Diagram σ) :
    (X.edit E φ).edit E' φ' = X.edit (fun s => E' (E s)) (fun u => φ' (φ u)) := by
  unfold edit
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  rfl

/-- Moving a mark next to an end that is no leg of the vertex `v`, on a strand with no end at
`v` whose ends are renumbered after the removal of `v`. -/
theorem moveStrand_map_shiftDown {v : ℕ} {ε : End} (hε : ∀ l, ε ≠ End.leg v l) (m : Mark)
    {t : Strand} (h1 : ∀ l, t.1 ≠ End.leg v l) (h2 : ∀ l, t.2.2 ≠ End.leg v l) :
    moveStrand (End.map id (shiftDown [v]) id ε) m
        (End.map id (shiftDown [v]) id t.1, t.2.1, End.map id (shiftDown [v]) id t.2.2) =
      (End.map id (shiftDown [v]) id t.1, (moveStrand ε m t).2.1,
        End.map id (shiftDown [v]) id t.2.2) := by
  change insertStrand (End.map id (shiftDown [v]) id ε) m
      (End.map id (shiftDown [v]) id t.1, t.2.1.flatMap (rmF m),
        End.map id (shiftDown [v]) id t.2.2) =
    (End.map id (shiftDown [v]) id t.1,
      (insertStrand ε m (t.1, t.2.1.flatMap (rmF m), t.2.2)).2.1,
      End.map id (shiftDown [v]) id t.2.2)
  by_cases e1 : t.1 = ε
  · rw [insertStrand_of_start m _ _ (congrArg _ e1), insertStrand_of_start m _ _ e1]
  · have e1' : End.map id (shiftDown [v]) id t.1 ≠ End.map id (shiftDown [v]) id ε :=
      fun e => e1 (map_shiftDown_inj h1 hε e)
    by_cases e2 : t.2.2 = ε
    · rw [insertStrand_of_stop m _ e1' (congrArg _ e2), insertStrand_of_stop m _ e1 e2]
    · have e2' : End.map id (shiftDown [v]) id t.2.2 ≠ End.map id (shiftDown [v]) id ε :=
        fun e => e2 (map_shiftDown_inj h2 hε e)
      rw [insertStrand_of_ne m _ e1' e2', insertStrand_of_ne m _ e1 e2]

/-- Moving a mark next to an end that is no leg of the vertex `v`, on a strand that starts away
from `v`, is continued by a word without the mark and stops at another end. -/
theorem moveStrand_append {v : ℕ} {ε : End} (hε : ∀ l, ε ≠ End.leg v l) {m : Mark}
    {t : Strand} (h1 : ∀ l, t.1 ≠ End.leg v l) (h2 : t.2.2 ≠ ε) {a : List Mark} (ha : m ∉ a)
    {q : End} (hq : q ≠ End.map id (shiftDown [v]) id ε) :
    moveStrand (End.map id (shiftDown [v]) id ε) m
        (End.map id (shiftDown [v]) id t.1, t.2.1 ++ a, q) =
      (End.map id (shiftDown [v]) id t.1, (moveStrand ε m t).2.1 ++ a, q) := by
  have hψ : (t.2.1 ++ a).flatMap (rmF m) = t.2.1.flatMap (rmF m) ++ a := by
    rw [List.flatMap_append, flatMap_rmF m a, List.filter_eq_self.2]
    intro x hx
    exact decide_eq_true fun e : x = m => ha (e ▸ hx)
  change insertStrand (End.map id (shiftDown [v]) id ε) m
      (End.map id (shiftDown [v]) id t.1, (t.2.1 ++ a).flatMap (rmF m), q) =
    (End.map id (shiftDown [v]) id t.1,
      (insertStrand ε m (t.1, t.2.1.flatMap (rmF m), t.2.2)).2.1 ++ a, q)
  rw [hψ]
  by_cases e1 : t.1 = ε
  · rw [insertStrand_of_start m _ _ (congrArg _ e1), insertStrand_of_start m _ _ e1]
    rfl
  · have e1' : End.map id (shiftDown [v]) id t.1 ≠ End.map id (shiftDown [v]) id ε :=
      fun e => e1 (map_shiftDown_inj h1 hε e)
    rw [insertStrand_of_ne m _ e1' hq, insertStrand_of_ne m _ e1 h2]

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The unzip of a capped edge sends the difference of two diagrams that are equal as diagrams
on a skeleton into the span of the relations. -/
theorem opLin_discTerms_same_mem_span (v c : ℕ) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : Same d d') :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 - Finsupp.single d' 1) ∈
      Submodule.span K (ArrowRel K o) := by
  have hiff := ParityEq.discUnzippable_iff hd.1 hd'.1 h.parityEq v c
  by_cases hD : DiscUnzippable v c d
  · have hD' := hiff.1 hD
    obtain ⟨w, x1, x2, hs, hx1, hx2⟩ := exists_of_discUnzippable hD
    have hmem : ∀ {s : Strand}, s ∈ d.strands → s ∈ d'.strands := fun hs =>
      h.2.2.2.2.1.mem_iff.2 hs
    have hs' : d'.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) :=
      strandFrom_eq_some (sep2_of_valid hd') (hmem (List.mem_of_find?_eq_some hs)) rfl
    have hx1' : d'.strandInto (End.leg v 1) = some x1 :=
      strandInto_eq_some (sep2_of_valid hd') (hmem (List.mem_of_find?_eq_some hx1))
        (by simpa using List.find?_some hx1)
    have hx2' : d'.strandInto (End.leg v 2) = some x2 :=
      strandInto_eq_some (sep2_of_valid hd') (hmem (List.mem_of_find?_eq_some hx2))
        (by simpa using List.find?_some hx2)
    rw [map_sub, opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs',
      ← ArrowOp.splitSum_sub]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    refine single_sub_single_mem_span_of_same K o (valid_discUnzipWith hd hD hs hp)
      (valid_discUnzipWith hd' hD' hs' hp) ?_
    rw [discUnzipWith_eq hd.1 hs hx1 hx2, discUnzipWith_eq hd'.1 hs' hx1' hx2']
    exact h.discGlue v c x1 x2 p.1 p.2
  · have hD' : ¬DiscUnzippable v c d' := fun h' => hD (hiff.2 h')
    rw [map_sub, opLin_discTerms_single_of_not K hd hD, opLin_discTerms_single_of_not K hd' hD']
    exact single_sub_single_mem_span_of_same K o hd hd' h

/-- The three diagrams of a relation VI, with their signs. -/
theorem formalSum_viTerms_eq (d : Diagram Unit) (u : ℕ) (m : Mark) :
    ArrowRel.formalSum K (ArrowRel.viTerms d u m) =
      (if d.isOut (End.leg u 0) = true then (1 : K) else -1) • Finsupp.single
          (d.edit (moveStrand (End.leg u 0) m) fun w => w.flatMap (rmF m)) 1 +
        ((if d.isOut (End.leg u 1) = true then (1 : K) else -1) • Finsupp.single
          (d.edit (moveStrand (End.leg u 1) m) fun w => w.flatMap (rmF m)) 1 +
        (if d.isOut (End.leg u 2) = true then (1 : K) else -1) • Finsupp.single
          (d.edit (moveStrand (End.leg u 2) m) fun w => w.flatMap (rmF m)) 1) := by
  have key : ∀ l : Leg, insertAt (End.leg u l) m
      (d.bindMarks fun e => if e = m then [] else [e]) =
        d.edit (moveStrand (End.leg u l) m) (fun w => w.flatMap (rmF m)) :=
    fun l => insertAt_bindMarks_rmF _ m d
  have hc : ∀ (b : Bool) (x : Diagram Unit),
      Finsupp.single x (((if b = true then (1 : ℤ) else -1 : ℤ)) : K) =
        (if b = true then (1 : K) else -1) • Finsupp.single x 1 := by
    intro b x
    cases b <;> simp
  have h3 : List.finRange 3 = [0, 1, 2] := rfl
  unfold ArrowRel.viTerms ArrowRel.formalSum
  rw [h3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, key, hc]

/-- The unzip of a capped edge sends the relation VI at another vertex into the span of the
relations: the three unzipped diagrams of each distribution are those of the relation VI at
the renumbered vertex. -/
theorem opLin_discTerms_viTerms_of_ne (v c : ℕ) {d : Diagram Unit} {u : ℕ} {m : Mark}
    (hd : d.Valid) (hu : u < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen)
    (hD : DiscUnzippable v c d) (huv : u ≠ v) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.viTerms d u m)) ∈
      Submodule.span K (ArrowRel K o) := by
  obtain ⟨w, x1, x2, hs, hx1, hx2⟩ := exists_of_discUnzippable hD
  have hF : DiscFrame v c d w x1 x2 := ⟨hd.1, hs, hx1, hx2⟩
  have hv : v < d.vertices.length := (hd.lt_of_strandFrom hs).2.2.1 v 0 rfl
  have hE : ∀ (ε : End) (s : Strand),
      (moveStrand ε m s).1 = s.1 ∧ (moveStrand ε m s).2.2 = s.2.2 :=
    fun ε s => moveStrand_ends ε m s
  have hTv : ∀ l : Leg,
      (d.edit (moveStrand (End.leg u l) m) fun w => w.flatMap (rmF m)).Valid := fun l => by
    rw [← insertAt_bindMarks_rmF]
    exact valid_insertAt_rmF hd hw hm (hd.exists_strand_leg hu l)
  have hFl := fun l : Leg =>
    hF.edit (E := moveStrand (End.leg u l) m) (fun w => w.flatMap (rmF m)) (hE _)
  have hAw : ∀ l : Leg, Away v c d.caps (End.leg u l) := fun l =>
    ⟨fun l' e => huv (leg_inj.1 e).1, leg_ne_cap _ _ _, leg_ne_cap _ _ _⟩
  have hstem : ∀ l : Leg, (moveStrand (End.leg u l) m (End.leg v 0, w, End.cap c)).2.1 =
      w.flatMap (rmF m) := fun l => by
    change (insertStrand (End.leg u l) m (End.leg v 0, w.flatMap (rmF m), End.cap c)).2.1 = _
    rw [insertStrand_of_ne m _ (fun e => (hAw l).1 0 e.symm) (fun e => (hAw l).2.1 e.symm)]
  have hsl : ∀ l : Leg, (d.edit (moveStrand (End.leg u l) m)
      fun w => w.flatMap (rmF m)).strandFrom (End.leg v 0) =
        some (End.leg v 0, w.flatMap (rmF m), End.cap c) := fun l => by
    have := (hFl l).stem
    rwa [hstem l] at this
  have hU : ∀ (l : Leg) (p : List Mark × List Mark),
      p ∈ ArrowOp.splitWord (w.flatMap (rmF m)) →
      discUnzipWith v c p.1 p.2 (d.edit (moveStrand (End.leg u l) m)
          fun w => w.flatMap (rmF m)) =
        (discGlue v c x1 x2 p.1 p.2 d).edit (moveStrand (End.leg (shiftDown [v] u) l) m)
          fun w => w.flatMap (rmF m) := by
    intro l p hp
    have hmem := ArrowOp.mem_of_mem_splitWord hp m
    have hm1 : m ∉ p.1 := fun h => ArrowOp.not_mem_flatMap_rmF m w (hmem.1 (Or.inl h))
    have hm2 : m ∉ p.2 := fun h => ArrowOp.not_mem_flatMap_rmF m w (hmem.1 (Or.inr h))
    rw [(hFl l).discUnzipWith_eq]
    refine (hF.discGlue_edit (fun w => w.flatMap (rmF m)) (hE _) ?_ ?_ ?_).symm
    · intro t a1 a2
      exact moveStrand_map_shiftDown (hAw l).1 m a1.1 a2.1
    · refine moveStrand_append (hAw l).1 hF.away_inner.1 ?_ hm1 ?_
      · rw [hF.stop_inner]
        exact fun e => (hAw l).1 1 e.symm
      · exact fun e => (hAw l).2.1 (map_shiftDown_eq_cap e.symm)
    · refine moveStrand_append (hAw l).1 hF.away_outer.1 ?_ hm2 ?_
      · rw [hF.stop_outer]
        exact fun e => (hAw l).1 2 e.symm
      · exact fun e => (hAw l).2.2 (map_shiftDown_eq_cap e.symm)
  rw [formalSum_viTerms_eq, map_add, map_add, map_smul, map_smul, map_smul,
    opLin_discTerms_single K (hTv 0) (hFl 0).discUnzippable (hsl 0),
    opLin_discTerms_single K (hTv 1) (hFl 1).discUnzippable (hsl 1),
    opLin_discTerms_single K (hTv 2) (hFl 2).discUnzippable (hsl 2),
    ArrowOp.smul_splitSum, ArrowOp.smul_splitSum, ArrowOp.smul_splitSum,
    ← ArrowOp.splitSum_add, ← ArrowOp.splitSum_add]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  simp only [hU _ p hp]
  -- the relation VI of the first unzipped diagram
  have hZ : ((discGlue v c x1 x2 p.1 p.2 d).edit (moveStrand (End.leg (shiftDown [v] u) 0) m)
      fun w => w.flatMap (rmF m)).Valid := by
    rw [← hU 0 p hp]
    exact valid_discUnzipWith (hTv 0) (hFl 0).discUnzippable (hsl 0) hp
  have hu' : shiftDown [v] u < ((discGlue v c x1 x2 p.1 p.2 d).edit
      (moveStrand (End.leg (shiftDown [v] u) 0) m) fun w => w.flatMap (rmF m)).vertices.length := by
    change shiftDown [v] u < (d.vertices.eraseIdx v).length
    rw [List.length_eraseIdx, if_pos hv]
    exact shiftDown_one_lt hv hu huv
  have hmZ : m ∈ ((discGlue v c x1 x2 p.1 p.2 d).edit
      (moveStrand (End.leg (shiftDown [v] u) 0) m) fun w => w.flatMap (rmF m)).marks := by
    rcases mark_cases m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · exact over_mem_marks hZ (hd.chord_lt hm rfl)
    · exact under_mem_marks hZ (hd.chord_lt hm rfl)
    · exact absurd rfl hw
  have key := formalSum_viTerms_mem_span K o hZ hu' hmZ hw
  rw [formalSum_viTerms_eq] at key
  have hZe : ∀ l : Leg, ((discGlue v c x1 x2 p.1 p.2 d).edit
      (moveStrand (End.leg (shiftDown [v] u) 0) m) fun w => w.flatMap (rmF m)).edit
        (moveStrand (End.leg (shiftDown [v] u) l) m) (fun w => w.flatMap (rmF m)) =
      (discGlue v c x1 x2 p.1 p.2 d).edit (moveStrand (End.leg (shiftDown [v] u) l) m)
        fun w => w.flatMap (rmF m) := fun l => by
    rw [edit_edit]
    congr 1
    · funext s
      exact moveStrand_moveStrand _ _ m s
    · funext x
      exact flatMap_rmF_flatMap_rmF m x
  have hZs : ∀ l : Leg, ((discGlue v c x1 x2 p.1 p.2 d).edit
      (moveStrand (End.leg (shiftDown [v] u) 0) m) fun w => w.flatMap (rmF m)).isOut
        (End.leg (shiftDown [v] u) l) = d.isOut (End.leg u l) := fun l => by
    rw [isOut_edit _ (hE _)]
    exact hF.isOut_discGlue p.1 p.2 (hAw l)
  simp only [hZe, hZs] at key
  exact key

/-- The unzip of a capped edge sends the relation VI at the vertex of the edge to zero: the
arrow end on the stem goes to one of the two copies, where it is the arrow end on the inner or
on the outer edge. -/
theorem opLin_discTerms_viTerms_self (v c : ℕ) {d : Diagram Unit} {m : Mark} (hd : d.Valid)
    (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) (hD : DiscUnzippable v c d) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  obtain ⟨w, x1, x2, hs, hx1, hx2⟩ := exists_of_discUnzippable hD
  have hF : DiscFrame v c d w x1 x2 := ⟨hd.1, hs, hx1, hx2⟩
  have hv : v < d.vertices.length := (hd.lt_of_strandFrom hs).2.2.1 v 0 rfl
  have hE : ∀ (ε : End) (s : Strand),
      (moveStrand ε m s).1 = s.1 ∧ (moveStrand ε m s).2.2 = s.2.2 :=
    fun ε s => moveStrand_ends ε m s
  have hTv : ∀ l : Leg,
      (d.edit (moveStrand (End.leg v l) m) fun w => w.flatMap (rmF m)).Valid := fun l => by
    rw [← insertAt_bindMarks_rmF]
    exact valid_insertAt_rmF hd hw hm (hd.exists_strand_leg hv l)
  have hFl := fun l : Leg =>
    hF.edit (E := moveStrand (End.leg v l) m) (fun w => w.flatMap (rmF m)) (hE _)
  have hne : ∀ {l l' : Leg}, l ≠ l' → (End.leg v l : End) ≠ End.leg v l' :=
    fun h e => h (leg_inj.1 e).2
  -- the words of the capped edge in the three diagrams
  have hst0 : (moveStrand (End.leg v 0) m (End.leg v 0, w, End.cap c)).2.1 =
      m :: w.flatMap (rmF m) := by
    change (insertStrand (End.leg v 0) m (End.leg v 0, w.flatMap (rmF m), End.cap c)).2.1 = _
    rw [insertStrand_of_start m _ _ rfl]
  have hst : ∀ l : Leg, l ≠ 0 → (moveStrand (End.leg v l) m (End.leg v 0, w, End.cap c)).2.1 =
      w.flatMap (rmF m) := fun l hl => by
    change (insertStrand (End.leg v l) m (End.leg v 0, w.flatMap (rmF m), End.cap c)).2.1 = _
    rw [insertStrand_of_ne m _ (hne (Ne.symm hl)) (fun e => leg_ne_cap _ _ _ e.symm)]
  have hs0 := (hFl 0).stem
  rw [hst0] at hs0
  have hs1 := (hFl 1).stem
  rw [hst 1 (by decide)] at hs1
  have hs2 := (hFl 2).stem
  rw [hst 2 (by decide)] at hs2
  -- the signs
  have hσ0 : d.isOut (End.leg v 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨t, ht, e⟩ := List.mem_map.1 (isOut_iff.1 h)
    exact (hF.ends_ne ht).2.2.2 e
  have hσ1 : d.isOut (End.leg v 1) = true := by
    unfold isOut
    rw [hx1]
    rfl
  have hσ2 : d.isOut (End.leg v 2) = true := by
    unfold isOut
    rw [hx2]
    rfl
  -- the strands that are kept
  have hR : ∀ l : Leg, discRest v (d.edit (moveStrand (End.leg v l) m)
      fun w => w.flatMap (rmF m)).strands = (discRest v d.strands).map (rmS m) := fun l => by
    change discRest v (d.strands.map (moveStrand (End.leg v l) m)) = _
    rw [discRest_map v (hE _)]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨-, a1, a2⟩ := hF.away_of_mem_discRest ht
    change insertStrand (End.leg v l) m (t.1, t.2.1.flatMap (rmF m), t.2.2) = _
    rw [insertStrand_of_ne m _ (a1.1 l) (a2.1 l)]
    rfl
  -- the words of the strands into the inner and the outer leg
  have hx1w : ∀ l : Leg, l ≠ 1 → (moveStrand (End.leg v l) m x1).2.1 =
      x1.2.1.flatMap (rmF m) := fun l hl => by
    change (insertStrand (End.leg v l) m (x1.1, x1.2.1.flatMap (rmF m), x1.2.2)).2.1 = _
    rw [insertStrand_of_ne m _ (hF.away_inner.1 l) (by rw [hF.stop_inner]; exact hne (Ne.symm hl))]
  have hx1w1 : (moveStrand (End.leg v 1) m x1).2.1 = x1.2.1.flatMap (rmF m) ++ [m] := by
    change (insertStrand (End.leg v 1) m (x1.1, x1.2.1.flatMap (rmF m), x1.2.2)).2.1 = _
    rw [insertStrand_of_stop m _ (hF.away_inner.1 1) hF.stop_inner]
  have hx2w : ∀ l : Leg, l ≠ 2 → (moveStrand (End.leg v l) m x2).2.1 =
      x2.2.1.flatMap (rmF m) := fun l hl => by
    change (insertStrand (End.leg v l) m (x2.1, x2.2.1.flatMap (rmF m), x2.2.2)).2.1 = _
    rw [insertStrand_of_ne m _ (hF.away_outer.1 l) (by rw [hF.stop_outer]; exact hne (Ne.symm hl))]
  have hx2w2 : (moveStrand (End.leg v 2) m x2).2.1 = x2.2.1.flatMap (rmF m) ++ [m] := by
    change (insertStrand (End.leg v 2) m (x2.1, x2.2.1.flatMap (rmF m), x2.2.2)).2.1 = _
    rw [insertStrand_of_stop m _ (hF.away_outer.1 2) hF.stop_outer]
  have k1 : ∀ a b, discUnzipWith v c (m :: a) b (d.edit (moveStrand (End.leg v 0) m)
      fun w => w.flatMap (rmF m)) = discUnzipWith v c a b (d.edit (moveStrand (End.leg v 1) m)
        fun w => w.flatMap (rmF m)) := fun a b => by
    rw [(hFl 0).discUnzipWith_eq, (hFl 1).discUnzipWith_eq]
    refine discGlue_congr rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · rw [hR 0, hR 1]
    · exact ((hE _ _).1).trans ((hE _ _).1).symm
    · rw [hx1w 0 (by decide), hx1w1, List.append_assoc]
      rfl
    · exact ((hE _ _).1).trans ((hE _ _).1).symm
    · rw [hx2w 0 (by decide), hx2w 1 (by decide)]
  have k2 : ∀ a b, discUnzipWith v c a (m :: b) (d.edit (moveStrand (End.leg v 0) m)
      fun w => w.flatMap (rmF m)) = discUnzipWith v c a b (d.edit (moveStrand (End.leg v 2) m)
        fun w => w.flatMap (rmF m)) := fun a b => by
    rw [(hFl 0).discUnzipWith_eq, (hFl 2).discUnzipWith_eq]
    refine discGlue_congr rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · rw [hR 0, hR 2]
    · exact ((hE _ _).1).trans ((hE _ _).1).symm
    · rw [hx1w 0 (by decide), hx1w 2 (by decide)]
    · exact ((hE _ _).1).trans ((hE _ _).1).symm
    · rw [hx2w 0 (by decide), hx2w2, List.append_assoc]
      rfl
  rw [formalSum_viTerms_eq, map_add, map_add, map_smul, map_smul, map_smul, hσ0, hσ1, hσ2,
    opLin_discTerms_single K (hTv 0) (hFl 0).discUnzippable hs0,
    opLin_discTerms_single K (hTv 1) (hFl 1).discUnzippable hs1,
    opLin_discTerms_single K (hTv 2) (hFl 2).discUnzippable hs2, ArrowOp.splitSum_cons hw]
  simp only [k1, k2, Bool.false_eq_true, if_false, if_true, neg_smul, one_smul]
  abel

/-- The unzip of a capped edge sends the relation VI into the span of the relations. -/
theorem opLin_discTerms_viTerms_mem_span (v c : ℕ) {d : Diagram Unit} {u : ℕ} {m : Mark}
    (hd : d.Valid) (hu : u < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen)
    (hD : DiscUnzippable v c d) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.viTerms d u m)) ∈
      Submodule.span K (ArrowRel K o) := by
  by_cases huv : u = v
  · subst huv
    rw [opLin_discTerms_viTerms_self K u c hd hm hw hD]
    exact Submodule.zero_mem _
  · exact opLin_discTerms_viTerms_of_ne K o v c hd hu hm hw hD huv

end ArrowSpace

end WFoamB
