import Canon.Lemmas.WFoam.RelSpan.Basic
import Canon.Lemmas.WFoam.CongParity

/-!
# The span of the relations of arrow diagrams: the frame of a relation

All diagrams that occur in a relation of arrow diagrams are valid and have the same numbers
of tangle ends, of vertices and of caps and the same edges with the same reduced wen parities
as one of them (`WFoamB.ArrowSpace.exists_parityEq_of_mem_arrowRel`). The unzip at an end of
such diagrams is therefore one and the same partial operation on all of them: the identity,
the unzip of an edge between two vertices, of a capped edge that starts at the vertex or of a
capped edge that stops at it (`WFoamB.ArrowSpace.exists_terms_unzip_eq`). Hence the unzip
preserves the span of the relations as soon as the three partial operations send every
relation into the span (`WFoamB.ArrowSpace.auxLin_unzip_mem_span_arrowRel_of`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- Two diagrams with the same edges and parities have, at every end, edges that start there
with the same ends. -/
theorem ParityEq.strandFrom_ends {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : (a.strandFrom ε).map (fun s => (s.1, s.2.2)) =
      (b.strandFrom ε).map (fun s => (s.1, s.2.2)) := by
  have h' := congrArg (Option.map (fun e : End × Bool × End => (e.1, e.2.2)))
    (h.strandFrom_map ha ε)
  rw [Option.map_map, Option.map_map] at h'
  exact h'

/-- Two diagrams with the same edges and parities have, at every end, edges that stop there
with the same ends. -/
theorem ParityEq.strandInto_ends {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : (a.strandInto ε).map (fun s => (s.1, s.2.2)) =
      (b.strandInto ε).map (fun s => (s.1, s.2.2)) := by
  have h' := congrArg (Option.map (fun e : End × Bool × End => (e.1, e.2.2)))
    (h.strandInto_map ha ε)
  rw [Option.map_map, Option.map_map] at h'
  exact h'

/-- A diagram with the types of vertices and the edges of another one, with the same numbers
of wens modulo two, and the same numbers of tangle ends and caps, has the same edges and
parities. -/
theorem parityEq_of_wenSame {d d' : Diagram σ} (h : WenSame d d') (he : d'.ends = d.ends)
    (hc : d'.caps = d.caps) : ParityEq d d' :=
  ⟨he.symm, by rw [h.1], hc.symm, List.Perm.of_eq h.edgeParities_eq.symm⟩

/-- Diagrams that are equal as diagrams on a skeleton have the same edges and parities. -/
theorem Same.parityEq {d d' : Diagram σ} (h : Same d d') : ParityEq d d' := by
  obtain ⟨he, hv, hc, -, hs, -⟩ := h
  refine ⟨he.symm, by rw [hv], hc.symm, ?_⟩
  unfold Diagram.edgeParities
  rw [hv]
  exact (hs.map _).symm

/-- Removing three wens, one next to each leg of a vertex, and changing the type of the vertex
does not change the reduced wen parities. -/
theorem edgeParities_dropAt_legs {d : Diagram σ} (hn : d.strandEnds.Nodup) {v : ℕ}
    (hv : v < d.vertices.length) (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) :
    ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).edgeParities = d.edgeParities := by
  have hn1 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by rwa [strandEnds_dropAt]
  have hn2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
    rwa [strandEnds_dropAt]
  change edgeParitiesOf (End.twist (d.vertices.modify v not))
    (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).strands = _
  rw [edgeParitiesOf_dropAt _ _ _ hn2 h2, edgeParitiesOf_dropAt _ _ _ hn1 h1,
    edgeParitiesOf_dropAt _ _ _ hn h0]
  unfold Diagram.edgeParities
  congr 1
  funext x
  have hleg : ∀ {v v' : ℕ} {l l' : Leg}, End.leg v l = End.leg v' l' → v = v' ∧ l = l' :=
    fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  rcases x with i | ⟨v', l⟩ | c
  · rfl
  · change flipAt (flipAt (flipAt _ _) _) _ (End.leg v' l) = End.twist _ (End.leg v' l)
    by_cases hvv : v' = v
    · subst hvv
      have hget : (Option.map not d.vertices[v']?).getD true = !d.vertices[v']?.getD true := by
        rw [List.getElem?_eq_getElem hv]
        rfl
      have e01 : (End.leg v' 0 : End) ≠ End.leg v' 1 := fun h => absurd (hleg h).2 (by decide)
      have e02 : (End.leg v' 0 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      have e12 : (End.leg v' 1 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      fin_cases l
      · simp [flipAt, End.twist, hget, e01, e02]
      · simp [flipAt, End.twist, hget, e01.symm, e12]
      · simp [flipAt, End.twist, hget, e02.symm, e12.symm]
    · have hne : ∀ l', (End.leg v' l : End) ≠ End.leg v l' := fun l' h => hvv (hleg h).1
      have hget : (d.vertices.modify v not)[v']?.getD true = d.vertices[v']?.getD true := by
        rw [List.getElem?_modify]
        simp [Ne.symm hvv]
      simp [flipAt, End.twist, hget, hne]
  · rfl

end Diagram

namespace ArrowOp

/-- A valid arrow diagram has as many arrow tails among its marks as arrows. -/
theorem countP_isTail_marks_of_valid {d : Diagram Unit} (hd : d.Valid) :
    d.marks.countP isTail = d.chords.length := by
  rw [← countP_isTail_filter, hd.2.countP_eq, List.countP_flatMap]
  have h : (List.countP isTail ∘ fun c => [Mark.over c, Mark.under c]) = fun _ => 1 :=
    funext fun c => rfl
  rw [h, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_one]

/-- The distributions of the marks of a word made of two parts: a distribution of the first
part followed by a distribution of the second, listed by the distributions of the second
part first. -/
theorem splitWord_append (l r : List Mark) :
    splitWord (l ++ r) = (splitWord r).flatMap fun q =>
      (splitWord l).map fun p => (p.1 ++ q.1, p.2 ++ q.2) := by
  induction l with
  | nil => simp [splitWord]
  | cons x t ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      rw [List.cons_append, splitWord_cons_wen, splitWord_cons_wen, ih, List.map_flatMap]
      simp only [List.map_map]
      rfl
    · rw [List.cons_append, splitWord_cons_of_ne hx, splitWord_cons_of_ne hx, ih,
        List.flatMap_assoc]
      simp [List.flatMap_map, List.map_flatMap]

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The image of a formal sum of diagrams under a map of diagrams, extended linearly, is the
formal sum of the images. -/
theorem mapDomain_formalSum (f : Diagram Unit → Diagram Unit) (ts : List (ℤ × Diagram Unit)) :
    Finsupp.mapDomain f (ArrowRel.formalSum K ts) =
      ArrowRel.formalSum K (ts.map (Prod.map id f)) := by
  induction ts with
  | nil => exact Finsupp.mapDomain_zero
  | cons t ts ih =>
    rw [List.map_cons, formalSum_cons, formalSum_cons, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, ih]
    rfl

/-- In a valid diagram, taking an arrow end that is the mark next to an end of the skeleton
from its place and putting it next to this end changes nothing. -/
theorem insertAt_bindMarks_of_nextTo {σ : Type} {X : Diagram σ} (hX : X.Valid) {m : Mark}
    (hm : m ≠ Mark.wen) {ε : End} (h : NextTo m ε X) :
    insertAt ε m (X.bindMarks fun e => if e = m then [] else [e]) = X := by
  obtain ⟨s, hs, hs'⟩ := h
  have hms : m ∈ s.2.1 := by
    rcases hs' with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact List.mem_of_mem_head? h1
    · exact List.mem_of_getLast? h1
  have hmem : m ∈ X.marks :=
    mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)) hms
  have hc := ArrowFlow.count_marks_of_valid hX hm hmem
  have hp : X.marks.Perm (s.2.1 ++ marksOf (X.strands.erase s) X.loops) :=
    marksOf_perm (List.perm_cons_erase hs) X.loops
  rw [hp.count_eq, List.count_append] at hc
  have hpos : 0 < s.2.1.count m := List.count_pos_iff.2 hms
  have hs1 : s.2.1.count m = 1 := by omega
  have hrest : m ∉ marksOf (X.strands.erase s) X.loops := fun hh => by
    have := List.count_pos_iff.2 hh
    omega
  have hfm : ∀ w : List Mark, m ∉ w → w.flatMap (ArrowFlow.rmF m) = w := by
    intro w hw
    rw [ArrowFlow.flatMap_rmF]
    exact List.filter_eq_self.2 fun x hx => decide_eq_true fun e => hw (e ▸ hx)
  have hloops : (X.loops.map fun w => w.flatMap (ArrowFlow.rmF m)) = X.loops := by
    conv_rhs => rw [← List.map_id X.loops]
    refine List.map_congr_left fun w hw => hfm w fun hh => hrest ?_
    exact List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hh⟩
  have hends := ArrowFlow.ends_erase_of_valid hX hs
  have hstr : (X.strands.map (ArrowFlow.rmS m)).map (ArrowFlow.insS ε m) = X.strands := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id X.strands]
    refine List.map_congr_left fun t ht => ?_
    by_cases hts : t = s
    · subst hts
      rcases hs' with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨a, w, b⟩ := t
        cases w with
        | nil => cases h1
        | cons x tl =>
          have hx : x = m := Option.some.inj h1
          subst hx
          have htl : x ∉ tl := fun hh => by
            have := List.count_pos_iff.2 hh
            rw [List.count_cons_self] at hs1
            omega
          change ArrowFlow.insS ε x (a, (x :: tl).flatMap (ArrowFlow.rmF x), b) = (a, x :: tl, b)
          rw [List.flatMap_cons, hfm tl htl]
          unfold ArrowFlow.insS ArrowFlow.rmF
          simp only [if_true]
          rw [if_pos h0]
          rfl
      · obtain ⟨a, w, b⟩ := t
        have hne : a ≠ ε := fun e => hends.1 (e.trans h0.symm)
        obtain ⟨ini, hini⟩ : ∃ ini, w = ini ++ [m] := by
          rcases List.eq_nil_or_concat w with rfl | ⟨ini, x, rfl⟩
          · cases h1
          · refine ⟨ini, ?_⟩
            rw [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton] at h1
            have hx : x = m := Option.some.inj h1
            rw [hx, List.concat_eq_append]
        subst hini
        have hini' : m ∉ ini := fun hh => by
          have := List.count_pos_iff.2 hh
          rw [List.count_append, List.count_singleton_self] at hs1
          omega
        change ArrowFlow.insS ε m (a, (ini ++ [m]).flatMap (ArrowFlow.rmF m), b) =
          (a, ini ++ [m], b)
        rw [List.flatMap_append, hfm ini hini']
        unfold ArrowFlow.insS ArrowFlow.rmF
        simp only [List.flatMap_cons, List.flatMap_nil, if_true, List.append_nil]
        rw [if_neg hne, if_pos h0]
    · have hte : t ∈ X.strands.erase s := (List.mem_erase_of_ne hts).2 ht
      obtain ⟨h1, h2, h3, h4⟩ := hends.2 t hte
      have hmt : m ∉ t.2.1 := fun hh => hrest
        (List.mem_flatten.2 ⟨t.2.1, List.mem_append_left _ (List.mem_map.2 ⟨t, hte, rfl⟩), hh⟩)
      have e1 : ArrowFlow.rmS m t = t := by
        unfold ArrowFlow.rmS
        rw [hfm t.2.1 hmt]
      have hε : t.1 ≠ ε ∧ t.2.2 ≠ ε := by
        rcases hs' with ⟨h0, -⟩ | ⟨h0, -⟩
        · exact ⟨h0 ▸ h1, h0 ▸ h3⟩
        · exact ⟨h0 ▸ h2, h0 ▸ h4⟩
      change ArrowFlow.insS ε m (ArrowFlow.rmS m t) = t
      rw [e1, ArrowFlow.insS_of_ne m hε.1 hε.2]
  change Diagram.mk X.ends X.vertices X.caps
    ((X.strands.map (ArrowFlow.rmS m)).map (ArrowFlow.insS ε m))
    (X.loops.map fun w => w.flatMap (ArrowFlow.rmF m)) X.chords = X
  rw [hstr, hloops]
  rfl

/-- CP in the form in which it is recognised: a valid diagram with the head of an arrow next
to a cap lies in the span of the relations. -/
theorem single_mem_span_of_nextTo_cap {X : Diagram Unit} (hX : X.Valid) {k a : ℕ}
    (hk : k < X.caps) (ha : a < X.chords.length) (h : NextTo (Mark.under a) (End.cap k) X) :
    Finsupp.single X (1 : K) ∈ Submodule.span K (ArrowRel K o) := by
  have e : ArrowRel.cpTerm X k a = X :=
    insertAt_bindMarks_of_nextTo hX (fun h => by cases h) h
  have h' := single_cpTerm_mem_span K o hX hk ha
  rwa [e] at h'

/-- A formal sum of diagrams of a set, with integer coefficients, is supported in the set. -/
theorem formalSum_mem_supported {S : Set (Diagram Unit)} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, t.2 ∈ S) : ArrowRel.formalSum K ts ∈ Finsupp.supported K K S := by
  unfold ArrowRel.formalSum
  refine list_sum_mem fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact Finsupp.single_mem_supported K _ (h t ht)

/-- Every relation of arrow diagrams has a valid base diagram: all diagrams that occur in the
relation have the same numbers of tangle ends, of vertices and of caps and the same edges with
the same reduced wen parities as the base, and a property of a diagram and a combination holds
for the base and the relation as soon as it holds for each form of relation with its
diagram. -/
theorem exists_base_of_mem_arrowRel {P : Diagram Unit → (Diagram Unit →₀ K) → Prop}
    (same : ∀ d d' : Diagram Unit, d.Valid → d'.Valid → Same d d' →
      P d (Finsupp.single d 1 - Finsupp.single d' 1))
    (rename : ∀ (d : Diagram Unit) (σ : ℕ → ℕ), d.Valid → (d.mapMarks (Mark.map σ)).Valid →
      P d (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map σ)) 1))
    (tc : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → P d (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)))
    (fourT : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → P d (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)))
    (ri : ∀ (d : Diagram Unit) (a : ℕ), d.Valid → a < d.chords.length →
      P d (ArrowRel.formalSum K (ArrowRel.riTerms d a)))
    (vi : ∀ (d : Diagram Unit) (v : ℕ) (m : Mark), d.Valid → v < d.vertices.length →
      m ∈ d.marks → m ≠ Mark.wen → P d (ArrowRel.formalSum K (ArrowRel.viTerms d v m)))
    (cp : ∀ (d : Diagram Unit) (k a : ℕ), d.Valid → k < d.caps → a < d.chords.length →
      P d (Finsupp.single (ArrowRel.cpTerm d k a) 1))
    (frHead : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid →
      P d (Finsupp.single d 1 - Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under c))) 1))
    (w2 : o = false → ∀ d : Diagram Unit, d.Valid → (d.mapWords dropWens).Valid →
      P d (Finsupp.single d 1 - Finsupp.single (d.mapWords dropWens) 1))
    (cw : o = false → ∀ (d : Diagram Unit) (k : ℕ), d.Valid → k < d.caps →
      NextTo Mark.wen (End.cap k) d → (dropAt (End.cap k) d).Valid →
      P d (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1))
    (tv : o = false → ∀ (d : Diagram Unit) (v : ℕ), d.Valid → v < d.vertices.length →
      NextTo Mark.wen (End.leg v 0) d →
      NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) →
      NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) →
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)).Valid →
      P d (Finsupp.single d 1 - Finsupp.single
        ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
          (d.vertices.modify v not)) 1))
    (frTail : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      Before Mark.wen (Mark.over c) d →
      P d (Finsupp.single d 1 + Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over c))) 1))
    {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    ∃ d : Diagram Unit, d.Valid ∧ r ∈ Finsupp.supported K K {e | ParityEq d e} ∧ P d r := by
  have hre : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool), m ≠ Mark.wen → m' ≠ Mark.wen →
      ParityEq d (ArrowRel.reattach d m m' b) := by
    intro d m m' b hm hm'
    refine parityEq_of_wenSame (wenSame_bindMarks d _ fun z => ?_) rfl rfl
    by_cases hz : z = Mark.wen
    · subst hz
      rw [if_neg (Ne.symm hm), if_neg (Ne.symm hm'), if_pos rfl]
      rfl
    · rw [if_neg hz]
      by_cases h1 : z = m
      · rw [if_pos h1]
        rfl
      · rw [if_neg h1]
        by_cases h2 : z = m'
        · rw [if_pos h2]
          cases b
          · simpa [wenCount, List.count_cons] using ⟨hm, hm'⟩
          · simpa [wenCount, List.count_cons] using ⟨hm', hm⟩
        · rw [if_neg h2]
          simpa [wenCount, List.count_cons] using hz
  have hrm : ∀ (d : Diagram Unit) (m : Mark) (ε : End), m ≠ Mark.wen →
      ParityEq d (insertAt ε m (d.bindMarks fun e => if e = m then [] else [e])) := by
    intro d m ε hm
    refine parityEq_of_wenSame ((wenSame_bindMarks d _ fun z => ?_).trans
      (wenSame_insertAt _ ε m hm)) rfl rfl
    by_cases hz : z = Mark.wen
    · subst hz
      rw [if_neg (Ne.symm hm), if_pos rfl]
      rfl
    · rw [if_neg hz]
      by_cases h1 : z = m
      · rw [if_pos h1]
        rfl
      · rw [if_neg h1]
        simpa [wenCount, List.count_cons] using hz
  have hsub : ∀ (d d' : Diagram Unit), ParityEq d d' →
      Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈
        Finsupp.supported K K {e | ParityEq d e} := fun d d' h =>
    Submodule.sub_mem _ (Finsupp.single_mem_supported K _ (ParityEq.refl d))
      (Finsupp.single_mem_supported K _ h)
  refine forall_mem_arrowRel K o (P := fun r => ∃ d : Diagram Unit, d.Valid ∧
    r ∈ Finsupp.supported K K {e | ParityEq d e} ∧ P d r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' h
    exact ⟨d, hd, hsub d d' h.parityEq, same d d' hd hd' h⟩
  · intro d σ hd hd'
    exact ⟨d, hd, hsub d _ (parityEq_of_wenSame
      (wenSame_mapMarks d _ (mark_map_eq_wen σ)) rfl rfl), rename d σ hd hd'⟩
  · intro d a b hd ha hb hab
    refine ⟨d, hd, formalSum_mem_supported K fun t ht => ?_, tc d a b hd ha hb hab⟩
    unfold ArrowRel.tcTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hre d _ _ _ (over_ne_wen a) (over_ne_wen b)
  · intro d a b hd ha hb hab
    refine ⟨d, hd, formalSum_mem_supported K fun t ht => ?_, fourT d a b hd ha hb hab⟩
    unfold ArrowRel.fourTTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hre d _ _ _ (under_ne_wen a) (over_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (over_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (under_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (under_ne_wen b)
  · intro d a hd ha
    refine ⟨d, hd, formalSum_mem_supported K fun t ht => ?_, ri d a hd ha⟩
    unfold ArrowRel.riTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hre d _ _ _ (under_ne_wen a) (over_ne_wen a)
  · intro d v m hd hv hmem hm
    refine ⟨d, hd, formalSum_mem_supported K fun t ht => ?_, vi d v m hd hv hmem hm⟩
    unfold ArrowRel.viTerms at ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact hrm d m _ hm
  · intro d k a hd hk ha
    exact ⟨d, hd, Finsupp.single_mem_supported K _ (hrm d _ _ (under_ne_wen a)),
      cp d k a hd hk ha⟩
  · intro ho d c hd hc hd'
    exact ⟨d, hd, hsub d _ (parityEq_of_wenSame
      (wenSame_mapWords d _ fun w => by rw [wenCount_swapAdj]) rfl rfl), frHead ho d c hd hc hd'⟩
  · intro ho d hd hd'
    exact ⟨d, hd, hsub d _ (parityEq_of_wenSame
      (wenSame_mapWords d _ wenCount_dropWens) rfl rfl), w2 ho d hd hd'⟩
  · intro ho d k hd hk hnext hd'
    exact ⟨d, hd, hsub d _ ⟨rfl, rfl, rfl,
      List.Perm.of_eq (edgeParities_dropAt_cap k d).symm⟩, cw ho d k hd hk hnext hd'⟩
  · intro ho d v hd hv h0 h1 h2 hd'
    have hn : d.strandEnds.Nodup := (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
    refine ⟨d, hd, hsub d _ ⟨rfl, ?_, rfl,
      List.Perm.of_eq (edgeParities_dropAt_legs hn hv h0 h1 h2).symm⟩,
      tv ho d v hd hv h0 h1 h2 hd'⟩
    change d.vertices.length = (d.vertices.modify v not).length
    rw [List.length_modify]
  · intro ho d c hd hc hb
    exact ⟨d, hd, Submodule.add_mem _ (Finsupp.single_mem_supported K _ (ParityEq.refl d))
      (Finsupp.single_mem_supported K _ (parityEq_of_wenSame
        (wenSame_mapWords d _ fun w => by rw [wenCount_swapAdj]) rfl rfl)),
      frTail ho d c hd hc hb⟩

/-- All diagrams that occur in a relation of arrow diagrams have the same numbers of tangle
ends, of vertices and of caps and the same edges with the same reduced wen parities as one
valid diagram. -/
theorem exists_parityEq_of_mem_arrowRel {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    ∃ d₀ : Diagram Unit, d₀.Valid ∧ ∀ d ∈ r.support, ParityEq d₀ d := by
  obtain ⟨d, hd, hs, -⟩ := exists_base_of_mem_arrowRel K o (P := fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) hr
  exact ⟨d, hd, fun e he => (Finsupp.mem_supported K r).1 hs he⟩

/-- All diagrams that occur in a relation of arrow diagrams are valid and have the same number
of caps and the same starts and stops of edges, up to the order of the edges. -/
theorem exists_frame_of_mem_arrowRel {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    ∃ (N : ℕ) (F : List (End × End)), ∀ d ∈ r.support,
      d.Valid ∧ d.caps = N ∧ (d.strands.map fun s => (s.1, s.2.2)).Perm F := by
  obtain ⟨d₀, _, hp⟩ := exists_parityEq_of_mem_arrowRel K o hr
  have hv := ArrowFlow.mem_validSpan.1 (ArrowFlow.rel_subset_validSpan K o hr)
  refine ⟨d₀.caps, d₀.strands.map fun s => (s.1, s.2.2), fun d hd =>
    ⟨hv d hd, (hp d hd).2.2.1.symm, ?_⟩⟩
  have h := ((hp d hd).2.2.2.map fun e : End × Bool × End => (e.1, e.2.2)).symm
  unfold Diagram.edgeParities edgeParitiesOf at h
  rw [List.map_map, List.map_map] at h
  exact h

/-! ### The unzip on diagrams with the same edges -/

variable {K} in
/-- The unzip at an end is, on all valid diagrams with the edges and parities of a valid
diagram, one and the same partial operation: the identity, the unzip of an edge between two
vertices, of a capped edge that starts at the vertex, or of a capped edge that stops at the
vertex. -/
theorem exists_terms_unzip_eq (ε : End) {a : Diagram Unit} (ha : a.Valid) :
    ∃ T : Diagram Unit → List (ℤ × Diagram Unit),
      (T = (fun d => [(1, d)]) ∨ (∃ v v', T = ArrowOp.edgeTerms v v') ∨
        (∃ v c, T = ArrowOp.discTerms v c) ∨ ∃ v c, T = ArrowOp.revDiscTerms v c) ∧
      ∀ b : Diagram Unit, b.Valid → ParityEq a b → ArrowOp.unzip ε b = T b := by
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    cases hF : a.strandFrom (End.leg v 0) with
    | some s =>
      obtain ⟨x, w, y⟩ := s
      have hFb : ∀ b : Diagram Unit, ParityEq a b →
          ∃ x' w', b.strandFrom (End.leg v 0) = some (x', w', y) := by
        intro b hab
        have h := hab.strandFrom_ends ha.1 (End.leg v 0)
        rw [hF] at h
        cases hb : b.strandFrom (End.leg v 0) with
        | none => rw [hb] at h; cases h
        | some s' =>
          rw [hb] at h
          obtain ⟨x', w', y'⟩ := s'
          have h2 : y = y' := congrArg Prod.snd (Option.some.inj h)
          subst h2
          exact ⟨x', w', rfl⟩
      rcases y with k | (⟨v', l⟩ | c)
      · refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ hab => ?_⟩
        obtain ⟨x', w', hb⟩ := hFb b hab
        rw [ArrowOp.unzip_stem_of_some hb, ArrowOp.unzipFrom_of_tangle hb]
      · by_cases hl : l = 0
        · subst hl
          refine ⟨ArrowOp.edgeTerms v v', Or.inr (Or.inl ⟨v, v', rfl⟩), fun b _ hab => ?_⟩
          obtain ⟨x', w', hb⟩ := hFb b hab
          rw [ArrowOp.unzip_stem_of_some hb, ArrowOp.unzipFrom_of_leg hb]
          unfold ArrowOp.edgeTerms
          rw [hb]
          have e : (Sum.inr (Sum.inl (v', 0)) : End) = End.leg v' 0 := rfl
          simp only [e, true_and]
        · refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ hab => ?_⟩
          obtain ⟨x', w', hb⟩ := hFb b hab
          rw [ArrowOp.unzip_stem_of_some hb, ArrowOp.unzipFrom_of_leg hb,
            if_neg fun h => hl h.1]
      · refine ⟨ArrowOp.discTerms v c, Or.inr (Or.inr (Or.inl ⟨v, c, rfl⟩)), fun b _ hab => ?_⟩
        obtain ⟨x', w', hb⟩ := hFb b hab
        rw [ArrowOp.unzip_stem_of_some hb, ArrowOp.unzipFrom_of_cap hb]
        unfold ArrowOp.discTerms
        rw [hb]
        have e : (Sum.inr (Sum.inr c) : End) = End.cap c := rfl
        simp only [e, true_and]
    | none =>
      have hFb : ∀ b : Diagram Unit, ParityEq a b → b.strandFrom (End.leg v 0) = none := by
        intro b hab
        have h := hab.strandFrom_ends ha.1 (End.leg v 0)
        rw [hF] at h
        cases hb : b.strandFrom (End.leg v 0) with
        | none => rfl
        | some s' => rw [hb] at h; cases h
      cases hI : a.strandInto (End.leg v 0) with
      | none =>
        refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ hab => ?_⟩
        have h := hab.strandInto_ends ha.1 (End.leg v 0)
        rw [hI] at h
        have hIb : b.strandInto (End.leg v 0) = none := by
          cases hb : b.strandInto (End.leg v 0) with
          | none => rfl
          | some s' => rw [hb] at h; cases h
        exact ArrowOp.unzip_stem_of_none_none (hFb b hab) hIb
      | some s =>
        obtain ⟨x, w, y⟩ := s
        have hIb : ∀ b : Diagram Unit, ParityEq a b →
            ∃ w', b.strandInto (End.leg v 0) = some (x, w', End.leg v 0) := by
          intro b hab
          have h := hab.strandInto_ends ha.1 (End.leg v 0)
          rw [hI] at h
          cases hb : b.strandInto (End.leg v 0) with
          | none => rw [hb] at h; cases h
          | some s' =>
            rw [hb] at h
            obtain ⟨x', w', y'⟩ := s'
            have h1 : x = x' := congrArg Prod.fst (Option.some.inj h)
            have h2 : y' = End.leg v 0 := by simpa using List.find?_some hb
            subst h1 h2
            exact ⟨w', rfl⟩
        rcases x with k | (⟨v', l'⟩ | c)
        · refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ hab => ?_⟩
          obtain ⟨w', hb⟩ := hIb b hab
          exact ArrowOp.unzip_stem_of_none_tangle (hFb b hab) hb
        · by_cases hl : l' = 0
          · subst hl
            refine ⟨ArrowOp.edgeTerms v' v, Or.inr (Or.inl ⟨v', v, rfl⟩), fun b hbv hab => ?_⟩
            obtain ⟨w', hb⟩ := hIb b hab
            have hb' : b.strandFrom (End.leg v' 0) = some (End.leg v' 0, w', End.leg v 0) :=
              strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts (d := b) hbv.1)
                (List.mem_of_find?_eq_some hb)
            rw [ArrowOp.unzip_stem_of_none_leg (hFb b hab) hb, if_pos rfl,
              ArrowOp.unzipFrom_of_leg hb']
            unfold ArrowOp.edgeTerms
            rw [hb']
            simp only [true_and]
          · refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ hab => ?_⟩
            obtain ⟨w', hb⟩ := hIb b hab
            rw [ArrowOp.unzip_stem_of_none_leg (hFb b hab) hb, if_neg hl]
        · refine ⟨ArrowOp.revDiscTerms v c, Or.inr (Or.inr (Or.inr ⟨v, c, rfl⟩)),
            fun b _ hab => ?_⟩
          obtain ⟨w', hb⟩ := hIb b hab
          rw [ArrowOp.unzip_stem_of_none_cap (hFb b hab) hb]
          unfold ArrowOp.revDiscTerms ArrowOp.switchLegs
          rw [hFb b hab, hb]
          have e : (Sum.inr (Sum.inr c) : End) = End.cap c := rfl
          simp only [e, true_and]
  · refine ⟨fun d => [(1, d)], Or.inl rfl, fun b _ _ => ?_⟩
    exact ArrowOp.unzip_of_not_stem (fun v h => hε ⟨v, h⟩) b

/-- The operation that returns every diagram unchanged is the identity on the combinations of
valid diagrams. -/
theorem opLin_id_of_valid {x : Diagram Unit →₀ K} (hx : ∀ d ∈ x.support, d.Valid) :
    opLin K (fun d => [(1, d)]) x = x := by
  unfold opLin
  rw [Finsupp.linearCombination_apply]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finsupp.sum_congr fun d hd => ?_
  unfold guard
  rw [if_pos (hx d hd)]
  simp [ArrowRel.formalSum]

/-- The unzip at an end sends every relation of arrow diagrams into the span of the relations
as soon as the unzips of the edges between two vertices, of the capped edges that start at a
vertex and of the capped edges that stop at a vertex do. -/
theorem auxLin_unzip_mem_span_arrowRel_of
    (hE : ∀ (v v' : ℕ), ∀ r ∈ ArrowRel K o,
      opLin K (ArrowOp.edgeTerms v v') r ∈ Submodule.span K (ArrowRel K o))
    (hD : ∀ (v c : ℕ), ∀ r ∈ ArrowRel K o,
      opLin K (ArrowOp.discTerms v c) r ∈ Submodule.span K (ArrowRel K o))
    (hR : ∀ (v c : ℕ), ∀ r ∈ ArrowRel K o,
      opLin K (ArrowOp.revDiscTerms v c) r ∈ Submodule.span K (ArrowRel K o))
    (ε : End) {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    auxLin K (Sum.inl (Sum.inr (Sum.inl ε))) r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨d₀, h₀, hp⟩ := exists_parityEq_of_mem_arrowRel K o hr
  have hv : ∀ d ∈ r.support, d.Valid :=
    ArrowFlow.mem_validSpan.1 (ArrowFlow.rel_subset_validSpan K o hr)
  obtain ⟨T, hT, hTb⟩ := exists_terms_unzip_eq ε h₀
  have e : auxLin K (Sum.inl (Sum.inr (Sum.inl ε))) r = opLin K T r :=
    opLin_congr K fun d hd hdv => hTb d hdv (hp d hd)
  rw [e]
  rcases hT with rfl | ⟨v, v', rfl⟩ | ⟨v, c, rfl⟩ | ⟨v, c, rfl⟩
  · rw [opLin_id_of_valid K hv]
    exact Submodule.subset_span hr
  · exact hE v v' r hr
  · exact hD v c r hr
  · exact hR v c r hr

end ArrowSpace

end WFoamB
