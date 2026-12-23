import Canon.Lemmas.WFoam.RelSpan.UnzipBasic
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscArrow

/-!
# The unzip of an edge between two vertices and the relations between arrows

The unzip of the edge from the stem of a vertex to the stem of another vertex
(`WFoamB.ArrowOp.edgeTerms`), on formal combinations of arrow diagrams, sends the relations TC,
4T and RI and the renumbering of the arrows, on a diagram in which the edge can be unzipped,
into the linear span of the relations of arrow diagrams on foam skeleta.

On such a diagram the unzip is the sum of the unzipped diagrams over the distributions of the
marks of the edge between its two copies
(`WFoamB.ArrowSpace.opLin_edgeTerms_single_of_strandFrom`), and the unzipped diagram only
depends on the diagram without the edge (`WFoamB.Diagram.edgeUnzipWith_congr`). So an arrow end
moved next to another one, before it or after it, gives two diagrams whose unzips differ by the
sum of the same differences on the unzipped diagrams
(`WFoamB.ArrowSpace.opLin_edgeTerms_reattach_sub`): the terms in which the two ends lie on
different copies of the edge cancel.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- The unzip of the edge that starts at the stem of a vertex only depends on the diagram
without this edge. -/
theorem edgeUnzipWith_congr {d d' : Diagram σ} {v : ℕ} {s s' : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (hs' : d'.strandFrom (End.leg v 0) = some s')
    (h : d.setStrands (d.strands.erase s) = d'.setStrands (d'.strands.erase s')) (v' : ℕ)
    (wi wo : List Mark) : edgeUnzipWith v v' wi wo d = edgeUnzipWith v v' wi wo d' := by
  have e : ∀ (x : Diagram σ) (t : Strand),
      x.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
          x.strands.erase t) =
        (x.setStrands (x.strands.erase t)).setStrands ((End.leg v 1, wi, End.leg v' 1) ::
          (End.leg v 2, wo, End.leg v' 2) :: (x.setStrands (x.strands.erase t)).strands) :=
    fun _ _ => rfl
  have ev : ∀ (x : Diagram σ) (t : Strand),
      x.vertices = (x.setStrands (x.strands.erase t)).vertices := fun _ _ => rfl
  rw [edgeUnzipWith_of hs, edgeUnzipWith_of hs', e d s, e d' s', ev d s, ev d' s', h]

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

variable {K} in
/-- The terms of the unzip of an edge between two vertices of a valid diagram are valid. -/
theorem valid_edgeUnzipWith {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    {p : List Mark × List Mark} (hp : p ∈ ArrowOp.splitWord w) :
    (edgeUnzipWith v v' p.1 p.2 d).Valid := by
  refine ArrowOp.valid_of_mem_edgeTerms hd v v' (t := (1, edgeUnzipWith v v' p.1 p.2 d)) ?_
  rw [ArrowOp.edgeTerms_of_unzippable hs hu]
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- The unzip of an edge between two vertices of a valid diagram in which the edge can be
unzipped: the sum of the unzipped diagrams over the distributions of the marks of the edge
between its two copies. -/
theorem opLin_edgeTerms_single_of_strandFrom {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1) =
      ArrowOp.splitSum (fun a b => Finsupp.single (edgeUnzipWith v v' a b d) (1 : K)) w := by
  rw [opLin_single_of_valid K hd (fun t ht => ArrowOp.valid_of_mem_edgeTerms hd v v' ht),
    one_smul, ArrowOp.edgeTerms_of_unzippable hs hu]
  unfold ArrowRel.formalSum ArrowOp.splitSum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp

/-- An arrow end `m` moved next to another end `m'`, before it or after it, in a valid diagram
in which an edge between two vertices can be unzipped: the difference of the unzips of the two
diagrams is the sum, over the distributions of the marks of the edge other than `m`, of the
differences of the two unzipped diagrams in which `m` is moved next to `m'`; and these diagrams
are valid. -/
theorem opLin_edgeTerms_reattach_sub {v v' : ℕ} {d : Diagram Unit} (hd : d.Valid)
    (hu : EdgeUnzippable v v' d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) {m m' : Mark}
    (hne : m ≠ m') (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single (ArrowRel.reattach d m m' true) 1 -
          Finsupp.single (ArrowRel.reattach d m m' false) 1) =
        ArrowOp.splitSum (fun a b =>
          Finsupp.single ((edgeUnzipWith v v' a b d).bindMarks (reF m m' true)) (1 : K) -
            Finsupp.single ((edgeUnzipWith v v' a b d).bindMarks (reF m m' false)) 1)
          (w.flatMap (rmF m)) ∧
      ∀ p ∈ ArrowOp.splitWord (w.flatMap (rmF m)), ∀ β,
        ((edgeUnzipWith v v' p.1 p.2 d).bindMarks (reF m m' β)).Valid := by
  have hv : ∀ β, (ArrowRel.reattach d m m' β).Valid := valid_reattach hd hne hm hm' h1 h2
  have hwen : ∀ (β : Bool) (u : List Mark),
      wenCount (u.flatMap (reF m m' β)) = wenCount u := fun β u => by
    refine wenCount_flatMap _ (fun z => ?_) u
    by_cases hz : z = Mark.wen
    · subst hz
      rw [ArrowOp.reF_of_ne (Ne.symm hm) (Ne.symm hm'), if_pos rfl]
      rfl
    · rw [if_neg hz]
      by_cases h1 : z = m
      · rw [h1, ArrowOp.reF_self]
        rfl
      · by_cases h2 : z = m'
        · rw [h2, ArrowOp.reF_right (Ne.symm hne)]
          cases β <;> simp [wenCount, hm, hm']
        · rw [ArrowOp.reF_of_ne h1 h2]
          simp [wenCount, hz]
  have huβ : ∀ β, EdgeUnzippable v v' (ArrowRel.reattach d m m' β) := fun β =>
    (edgeUnzippable_reword (fun w => w.flatMap (reF m m' β)) d.chords (hwen β) v v' d).2 hu
  have hsβ : ∀ β, (ArrowRel.reattach d m m' β).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.flatMap (reF m m' β), End.leg v' 0) := fun β => by
    rw [reattach_eq, bindMarks_eq_reword, strandFrom_reword, hs]
    rfl
  have hU : ∀ β a b, edgeUnzipWith v v' (a.flatMap (reF m m' β)) (b.flatMap (reF m m' β))
      (ArrowRel.reattach d m m' β) = (edgeUnzipWith v v' a b d).bindMarks (reF m m' β) :=
    fun β a b => by
      rw [reattach_eq, bindMarks_eq_reword,
        edgeUnzipWith_reword (fun w => w.flatMap (reF m m' β)) d.chords
          (fun _ _ => List.flatMap_append), bindMarks_eq_reword, chords_edgeUnzipWith]
  have hwm : w ∈ d.words :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)
  refine ⟨?_, fun p hp β => ?_⟩
  · rw [map_sub, opLin_edgeTerms_single_of_strandFrom K (hv true) (huβ true) (hsβ true),
      opLin_edgeTerms_single_of_strandFrom K (hv false) (huβ false) (hsβ false),
      ArrowOp.splitSum_reF_sub hm hm' hne (fun β a b => Finsupp.single
        (edgeUnzipWith v v' a b (ArrowRel.reattach d m m' β)) (1 : K))
        (hd.count_le_one hwm hm') ?_]
    · refine ArrowOp.splitSum_congr fun p _ => ?_
      simp only [hU]
    · intro hmw a b
      obtain ⟨k1, k2⟩ := hd.not_mem_of_mem_strandFrom hs hm' hmw
      have hE : ∀ β, (ArrowRel.reattach d m m' β).strands.erase
          (End.leg v 0, w.flatMap (reF m m' β), End.leg v' 0) =
          (d.strands.filter fun t => decide (t.1 ≠ End.leg v 0)).map fun s : Strand =>
            (s.1, s.2.1.flatMap (reF m m' β), s.2.2) := fun β => by
        rw [erase_eq_filter_of_nodup_map (fun t : Strand => t.1)
          (HasSkeleton.nodup_starts (hv β).1) (List.mem_of_find?_eq_some (hsβ β))]
        change (d.strands.map fun s : Strand =>
          (s.1, s.2.1.flatMap (reF m m' β), s.2.2)).filter _ = _
        rw [List.filter_map]
        rfl
      have hL : ((d.strands.filter fun t => decide (t.1 ≠ End.leg v 0)).map fun s : Strand =>
            (s.1, s.2.1.flatMap (reF m m' true), s.2.2)) =
          (d.strands.filter fun t => decide (t.1 ≠ End.leg v 0)).map fun s : Strand =>
            (s.1, s.2.1.flatMap (reF m m' false), s.2.2) :=
        List.map_congr_left fun t ht => by
          obtain ⟨htm, hp⟩ := List.mem_filter.1 ht
          have hp' : t.1 ≠ End.leg v 0 := of_decide_eq_true hp
          simp only [flatMap_reF_true_eq_false (k1 t htm hp')]
      have hloops : (d.loops.map fun l => l.flatMap (reF m m' true)) =
          d.loops.map fun l => l.flatMap (reF m m' false) :=
        List.map_congr_left fun l hl => flatMap_reF_true_eq_false (k2 l hl)
      refine congrArg (fun X => Finsupp.single X (1 : K))
        (edgeUnzipWith_congr (hsβ true) (hsβ false) ?_ v' a b)
      rw [hE true, hE false, hL]
      change Diagram.mk d.ends d.vertices d.caps _
          (d.loops.map fun l => l.flatMap (reF m m' true)) d.chords =
        Diagram.mk d.ends d.vertices d.caps _
          (d.loops.map fun l => l.flatMap (reF m m' false)) d.chords
      rw [hloops]
  · rw [← hU β]
    exact valid_edgeUnzipWith (hv β) (huβ β) (hsβ β)
      (p := (p.1.flatMap (reF m m' β), p.2.flatMap (reF m m' β)))
      (ArrowOp.mem_splitWord_flatMap_reF hm hm' hne β hp)

/-- The unzip of an edge between two vertices that can be unzipped sends the relation TC into
the span of the relations. -/
theorem opLin_edgeTerms_tcTerms_mem_span {v v' : ℕ} {d : Diagram Unit} {a b : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    (hu : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne : Mark.over a ≠ Mark.over b := fun h => hab (over_inj.1 h)
  have h1 := (hd.mem_marks ha).1
  have h2 := (hd.mem_marks hb).1
  have e : ArrowRel.formalSum K (ArrowRel.tcTerms d a b) =
      Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) false) 1 :=
    formalSum_pair K _ _
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  obtain ⟨hE, hV⟩ := opLin_edgeTerms_reattach_sub K hd hu hs hne (over_ne_wen a)
    (over_ne_wen b) h1 h2
  rw [e, hE]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hch : ((edgeUnzipWith v v' p.1 p.2 d).bindMarks
      (reF (Mark.over a) (Mark.over b) true)).chords = d.chords :=
    chords_edgeUnzipWith v v' p.1 p.2 d
  have hr := formalSum_tcTerms_mem_span K o (hV p hp true) (a := a) (b := b)
    (by rw [hch]; exact ha) (by rw [hch]; exact hb) hab
  rw [show ArrowRel.formalSum K (ArrowRel.tcTerms _ a b) = _ from formalSum_pair K _ _,
    reattach_bindMarks_reF, reattach_bindMarks_reF] at hr
  exact hr

/-- The unzip of an edge between two vertices that can be unzipped sends the relation RI into
the span of the relations. -/
theorem opLin_edgeTerms_riTerms_mem_span {v v' : ℕ} {d : Diagram Unit} {a : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hu : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (ArrowRel.formalSum K (ArrowRel.riTerms d a)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne : Mark.under a ≠ Mark.over a := under_ne_over a a
  have h1 := (hd.mem_marks ha).2
  have h2 := (hd.mem_marks ha).1
  have e : ArrowRel.formalSum K (ArrowRel.riTerms d a) =
      Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) false) 1 :=
    formalSum_pair K _ _
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  obtain ⟨hE, hV⟩ := opLin_edgeTerms_reattach_sub K hd hu hs hne (under_ne_wen a)
    (over_ne_wen a) h1 h2
  rw [e, hE]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hch : ((edgeUnzipWith v v' p.1 p.2 d).bindMarks
      (reF (Mark.under a) (Mark.over a) true)).chords = d.chords :=
    chords_edgeUnzipWith v v' p.1 p.2 d
  have hr := formalSum_riTerms_mem_span K o (hV p hp true) (a := a) (by rw [hch]; exact ha)
  rw [show ArrowRel.formalSum K (ArrowRel.riTerms _ a) = _ from formalSum_pair K _ _,
    reattach_bindMarks_reF, reattach_bindMarks_reF] at hr
  exact hr

/-- The unzip of an edge between two vertices that can be unzipped sends the relation 4T into
the span of the relations. -/
theorem opLin_edgeTerms_fourTTerms_mem_span {v v' : ℕ} {d : Diagram Unit} {a b : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    (hu : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne1 : Mark.under a ≠ Mark.over b := under_ne_over a b
  have hne2 : Mark.under a ≠ Mark.under b := fun h => hab (Sum.inr.inj (Sum.inl.inj h))
  have h1 := (hd.mem_marks ha).2
  have h2 := (hd.mem_marks hb).1
  have h3 := (hd.mem_marks hb).2
  have e : ArrowRel.formalSum K (ArrowRel.fourTTerms d a b) =
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) false) 1) +
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) false) 1) :=
    formalSum_four K _ _ _ _
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  obtain ⟨hE1, hV⟩ := opLin_edgeTerms_reattach_sub K hd hu hs hne1 (under_ne_wen a)
    (over_ne_wen b) h1 h2
  obtain ⟨hE2, -⟩ := opLin_edgeTerms_reattach_sub K hd hu hs hne2 (under_ne_wen a)
    (under_ne_wen b) h1 h3
  rw [e, map_add, hE1, hE2, ← ArrowOp.splitSum_add]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hch : ((edgeUnzipWith v v' p.1 p.2 d).bindMarks
      (reF (Mark.under a) (Mark.over b) true)).chords = d.chords :=
    chords_edgeUnzipWith v v' p.1 p.2 d
  have hr := formalSum_fourTTerms_mem_span K o (hV p hp true) (a := a) (b := b)
    (by rw [hch]; exact ha) (by rw [hch]; exact hb) hab
  rw [show ArrowRel.formalSum K (ArrowRel.fourTTerms _ a b) = _ from
      formalSum_four K _ _ _ _,
    reattach_bindMarks_reF, reattach_bindMarks_reF, reattach_bindMarks_reF,
    reattach_bindMarks_reF] at hr
  exact hr

/-- The unzip of an edge between two vertices that can be unzipped sends the difference of a
diagram and a renumbering of its arrows into the span of the relations. -/
theorem opLin_edgeTerms_rename_mem_span {v v' : ℕ} {d : Diagram Unit} (f : ℕ → ℕ)
    (hd : d.Valid) (hd' : (d.mapMarks (Mark.map f)).Valid) (hu : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v')
        (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map f)) 1) ∈
      Submodule.span K (ArrowRel K o) := by
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  have hu' : EdgeUnzippable v v' (d.mapMarks (Mark.map f)) :=
    (edgeUnzippable_reword (fun w => w.map (Mark.map f)) d.chords (ArrowFlow.wenCount_map f)
      v v' d).2 hu
  have hs' : (d.mapMarks (Mark.map f)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.map (Mark.map f), End.leg v' 0) := by
    rw [mapMarks_eq_reword, strandFrom_reword, hs]
    rfl
  have hU : ∀ a b, edgeUnzipWith v v' (a.map (Mark.map f)) (b.map (Mark.map f))
      (d.mapMarks (Mark.map f)) = (edgeUnzipWith v v' a b d).mapMarks (Mark.map f) :=
    fun a b => by
      rw [mapMarks_eq_reword, edgeUnzipWith_reword (fun w => w.map (Mark.map f)) d.chords
        (fun _ _ => List.map_append), mapMarks_eq_reword, chords_edgeUnzipWith]
  rw [map_sub, opLin_edgeTerms_single_of_strandFrom K hd hu hs,
    opLin_edgeTerms_single_of_strandFrom K hd' hu' hs', ArrowOp.splitSum_map,
    ← ArrowOp.splitSum_sub]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  simp only [hU]
  refine single_sub_single_mem_span_of_rename K o (valid_edgeUnzipWith hd hu hs hp) f ?_
  rw [← hU]
  exact valid_edgeUnzipWith hd' hu' hs' (p := (p.1.map (Mark.map f), p.2.map (Mark.map f)))
    (by rw [ArrowOp.splitWord_map]; exact List.mem_map_of_mem hp)

end ArrowSpace

end WFoamB
