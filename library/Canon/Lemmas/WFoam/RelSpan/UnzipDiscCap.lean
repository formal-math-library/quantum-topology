import Canon.Lemmas.WFoam.RelSpan.DiscGlue
import Canon.Lemmas.WFoam.RelSpan.Frame

/-!
# The unzip of a capped edge and the relation CP

The unzip of the capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`), on formal combinations of arrow diagrams, sends the relation CP
into the linear span of the relations of arrow diagrams on foam skeleta
(`WFoamB.ArrowSpace.opLin_discTerms_cp`).

In the diagram of a CP relation the head of an arrow is the mark next to a cap. If the cap is
not the cap of the unzipped edge, the head is still next to it in every unzipped diagram. If
it is, the head is the last mark of the edge, so it is the last mark of one of the two copies
of the edge in every distribution of the marks, next to the cap of that copy. In both cases
every unzipped diagram is the diagram of a CP relation.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace ArrowOp

/-- In a distribution of a word that ends with an arrow end, the arrow end is the last mark of
one of the two copies. -/
private theorem getLast?_of_mem_splitWord_append {m : Mark} (hm : m ≠ Mark.wen) {u : List Mark}
    {p : List Mark × List Mark} (hp : p ∈ splitWord (u ++ [m])) :
    p.1.getLast? = some m ∨ p.2.getLast? = some m := by
  rw [splitWord_append] at hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', hq⟩ := (mem_splitWord_cons_of_ne hm).1 hq
  have e : q' = ([], []) := by simpa [splitWord] using hq'
  subst e
  rcases hq with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- A mark that is next to a cap on one of the strands of the closed form of the unzip of a
capped edge is next to this cap in the unzipped diagram. -/
private theorem nextTo_discGlue {X : Diagram Unit} {v c : ℕ} {x1 x2 : Strand}
    {wi wo : List Mark} {m : Mark} {k : ℕ} {t : Strand}
    (ht : t ∈ (x2.1, x2.2.1 ++ wo, End.cap X.caps) :: (x1.1, x1.2.1 ++ wi, End.cap c) ::
      discRest v X.strands)
    (h : (t.1 = End.cap k ∧ t.2.1.head? = some m) ∨
      (t.2.2 = End.cap k ∧ t.2.1.getLast? = some m)) :
    NextTo m (End.cap k) (discGlue v c x1 x2 wi wo X) := by
  refine ⟨(End.map id (shiftDown [v]) id t.1, t.2.1, End.map id (shiftDown [v]) id t.2.2),
    List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1]; rfl, h2⟩
  · exact Or.inr ⟨by rw [h1]; rfl, h2⟩

/-- The unzip of a capped edge sends the relation CP of a valid diagram in which the edge can
be unzipped into the span of the relations. -/
theorem opLin_discTerms_cp (v c : ℕ) {d : Diagram Unit} {k a : ℕ} (hd : d.Valid)
    (hk : k < d.caps) (ha : a < d.chords.length) (hD : DiscUnzippable v c d) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single (ArrowRel.cpTerm d k a) 1) ∈
      Submodule.span K (ArrowRel K o) := by
  obtain ⟨w, x1, x2, hs, h1, h2⟩ := exists_of_discUnzippable hD
  obtain ⟨hsm, -⟩ := strandFrom_some hs
  obtain ⟨h1m, e1⟩ := strandInto_some h1
  obtain ⟨h2m, e2⟩ := strandInto_some h2
  have hm : Mark.under a ≠ Mark.wen := under_ne_wen a
  have hx : (ArrowRel.cpTerm d k a).Valid :=
    valid_insertAt_rmF hd hm (under_mem_marks hd ha) (hd.exists_strand_cap hk)
  have hsep := sep2_of_valid hx
  -- the strands of the diagram of the relation
  have hmem : ∀ s ∈ d.strands, insS (End.cap k) (Mark.under a) (rmS (Mark.under a) s) ∈
      (ArrowRel.cpTerm d k a).strands := fun s hs => by
    change _ ∈ (insertAt (End.cap k) (Mark.under a)
      (d.bindMarks (rmF (Mark.under a)))).strands
    rw [strands_insertAt, strands_bindMarks_rmF, List.map_map]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  have hgs : insS (End.cap k) (Mark.under a) (rmS (Mark.under a) (End.leg v 0, w, End.cap c)) =
      (End.leg v 0, (insS (End.cap k) (Mark.under a)
        (rmS (Mark.under a) (End.leg v 0, w, End.cap c))).2.1, End.cap c) :=
    Prod.ext (insS_fst _ _ _) (Prod.ext rfl (insS_snd _ _ _))
  have hsx := strandFrom_eq_some hsep (hmem _ hsm) (insS_fst _ _ _)
  rw [hgs] at hsx
  have h1x := strandInto_eq_some hsep (hmem _ h1m) ((insS_snd _ _ _).trans e1)
  have h2x := strandInto_eq_some hsep (hmem _ h2m) ((insS_snd _ _ _).trans e2)
  have hDx : DiscUnzippable v c (ArrowRel.cpTerm d k a) :=
    ⟨by unfold isOut; rw [h1x]; rfl, by unfold isOut; rw [h2x]; rfl, _, hsx⟩
  rw [opLin_discTerms_single K hx hDx hsx]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hT := valid_discUnzipWith hx hDx hsx hp
  rw [discUnzipWith_eq hx.1 hsx h1x h2x] at hT ⊢
  have key : ∀ k', k' < d.caps + 1 → NextTo (Mark.under a) (End.cap k')
      (discGlue v c (insS (End.cap k) (Mark.under a) (rmS (Mark.under a) x1))
        (insS (End.cap k) (Mark.under a) (rmS (Mark.under a) x2)) p.1 p.2
        (ArrowRel.cpTerm d k a)) →
      Finsupp.single (discGlue v c (insS (End.cap k) (Mark.under a) (rmS (Mark.under a) x1))
        (insS (End.cap k) (Mark.under a) (rmS (Mark.under a) x2)) p.1 p.2
        (ArrowRel.cpTerm d k a)) (1 : K) ∈ Submodule.span K (ArrowRel K o) :=
    fun k' hk' hn => single_mem_span_of_nextTo_cap K o hT hk' ha hn
  obtain ⟨sk, hskm, hsk⟩ := hd.exists_strand_cap hk
  by_cases hsk1 : sk.1 = End.cap k
  · -- the strand at the cap starts there: the head is its first mark
    have hgk : insS (End.cap k) (Mark.under a) (rmS (Mark.under a) sk) =
        (sk.1, Mark.under a :: sk.2.1.flatMap (rmF (Mark.under a)), sk.2.2) := by
      unfold insS rmS
      exact if_pos hsk1
    by_cases hl1 : sk.2.2 = End.leg v 1
    · have e : sk = x1 := (sep2_of_valid hd).eq_of_stop hskm h1m (hl1.trans e1.symm)
      subst e
      refine key k (Nat.lt_succ_of_lt hk) (nextTo_discGlue
        (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inl ⟨?_, ?_⟩))
      · rw [hgk]
        exact hsk1
      · rw [hgk]
        rfl
    · by_cases hl2 : sk.2.2 = End.leg v 2
      · have e : sk = x2 := (sep2_of_valid hd).eq_of_stop hskm h2m (hl2.trans e2.symm)
        subst e
        refine key k (Nat.lt_succ_of_lt hk) (nextTo_discGlue List.mem_cons_self
          (Or.inl ⟨?_, ?_⟩))
        · rw [hgk]
          exact hsk1
        · rw [hgk]
          rfl
      · refine key k (Nat.lt_succ_of_lt hk) (nextTo_discGlue
          (t := insS (End.cap k) (Mark.under a) (rmS (Mark.under a) sk))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.2 ⟨hmem sk hskm, ?_⟩))) (Or.inl ⟨?_, ?_⟩))
        · rw [hgk]
          refine decide_eq_true ⟨?_, hl1, hl2⟩
          change sk.1 ≠ End.leg v 0
          rw [hsk1]
          exact fun e => leg_ne_cap _ _ _ e.symm
        · rw [hgk]
          exact hsk1
        · rw [hgk]
          rfl
  · -- the strand at the cap stops there: the head is its last mark
    have hsk2 : sk.2.2 = End.cap k := hsk.resolve_left hsk1
    have hgk : insS (End.cap k) (Mark.under a) (rmS (Mark.under a) sk) =
        (sk.1, sk.2.1.flatMap (rmF (Mark.under a)) ++ [Mark.under a], sk.2.2) := by
      unfold insS rmS
      rw [if_neg hsk1, if_pos hsk2]
    by_cases h0 : sk.1 = End.leg v 0
    · -- it is the unzipped edge
      have e : sk = (End.leg v 0, w, End.cap c) := (sep2_of_valid hd).eq_of_start hskm hsm h0
      subst e
      rw [hgk] at hp
      rcases ArrowOp.getLast?_of_mem_splitWord_append hm hp with hl | hl
      · refine key k (Nat.lt_succ_of_lt hk) (nextTo_discGlue
          (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inr ⟨hsk2, ?_⟩))
        rw [List.getLast?_append, hl]
        rfl
      · refine key d.caps (Nat.lt_succ_self _) (nextTo_discGlue List.mem_cons_self
          (Or.inr ⟨rfl, ?_⟩))
        rw [List.getLast?_append, hl]
        rfl
    · refine key k (Nat.lt_succ_of_lt hk) (nextTo_discGlue
        (t := insS (End.cap k) (Mark.under a) (rmS (Mark.under a) sk))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_filter.2 ⟨hmem sk hskm, ?_⟩))) (Or.inr ⟨?_, ?_⟩))
      · rw [hgk]
        refine decide_eq_true ⟨h0, ?_, ?_⟩
        · change sk.2.2 ≠ End.leg v 1
          rw [hsk2]
          exact fun e => leg_ne_cap _ _ _ e.symm
        · change sk.2.2 ≠ End.leg v 2
          rw [hsk2]
          exact fun e => leg_ne_cap _ _ _ e.symm
      · rw [hgk]
        exact hsk2
      · rw [hgk]
        simp

end ArrowSpace

end WFoamB
