import Canon.Lemmas.WFoam.SKTG.OneChordGlue
import Canon.Lemmas.WFoam.SKTG.SkeletonSpace
import Canon.Lemmas.WFoam.SKTG.TwistValue
import Canon.Lemmas.WFoam.SKTG.Uniqueness
import Canon.Lemmas.WFoam.WirePass

/-!
# Steps that keep agreement on diagrams with one chord

Call a chord diagram good when its class is among the one chord terms on which two intertwining
families agree. The chord of the twisted bubble is good when the families agree on both twisted
bubbles. The operations on a good diagram and a graph give good diagrams, as do the ways to write
one diagram and every permutation of the closed components.

## Main results

* `WFoamB.SKTG.GoodChord`.
* `WFoamB.SKTG.goodChord_reglue`, `WFoamB.SKTG.goodChord_loops_perm`.
-/

namespace WFoamB

open Diagram ChordRel

namespace SKTG

theorem isDiagram_twistDiagram (up : Bool) : IsDiagram (twistDiagram up) := by
  cases up <;> decide

/-- A strand. -/
def strandGraph : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}
  {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- The class of the chord diagram `X` is among the one chord terms of its skeleton on which `F`
and `G` agree in degree `m`. -/
def GoodChord (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (F G : ∀ α, sKTG.Obj α → ℕ → W) (m : ℕ) (X : Diagram Unit) : Prop :=
  ∃ t : sKTGSig.Kind, ChordSpace.IsOn t X ∧ ChordSpace.of K X ∈ Agreeing Z F G m t

/-- A good diagram is among the terms of every kind on which it lies. -/
theorem GoodChord.mem {X : Diagram Unit} (h : GoodChord Z F G m X) {t : sKTGSig.Kind}
    (ht : ChordSpace.IsOn t X) : ChordSpace.of K X ∈ Agreeing Z F G m t := by
  obtain ⟨t', ht', hm⟩ := h
  obtain rfl : t' = t := Subtype.ext (ht'.2.symm.trans ht.2)
  exact hm

/-- Writing a good diagram differently keeps it good. -/
theorem GoodChord.of_rewritten {X Y : Diagram Unit} (h : GoodChord Z F G m X)
    (hr : Rewritten X Y) (hY : IsChordDiagram Y) : GoodChord Z F G m Y := by
  obtain ⟨t, ⟨hX, ht⟩, hm⟩ := h
  refine ⟨t, ⟨hY, (quot_skeleton_eq_of_sameShape hX hY hr.sameShape).trans ht⟩, ?_⟩
  rwa [show ChordSpace.of K Y = ChordSpace.of K X from
    ((respects_cls K).rewrite X Y trivial hX hY hr).symm]

/-- Listing the edges of a good diagram in another order keeps it good. -/
theorem GoodChord.of_relisted {X Y : Diagram Unit} (h : GoodChord Z F G m X)
    (hr : Relisted X Y) : GoodChord Z F G m Y :=
  h.of_rewritten (Or.inl hr) (isChordDiagram_of_relisted hr h.choose_spec.1.1)

variable (hZ : IsHomomorphicExpansionU K Z) (hF0 : Intertwines U B F 0) (hF : Intertwines U B F m)
  (hG : Intertwines U B G m) (h0 : ∀ α (x y : sKTG.Obj α), F α x 0 = F α y 0)
  (hm : ∀ j < m, ∀ α x, F α x j = G α x j) (hz : ∀ α x, F α x 0 = G α x 0)

include hZ in
/-- The chord of the twisted bubble is good when the families agree on both twisted bubbles. -/
theorem goodChord_twistChord
    (htw : ∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool),
      x.1 = Quot.mk _ (twistDiagram up) → F α x m = G α x m) :
    GoodChord Z F G m twistChord := by
  classical
  have hsk : ∀ up, skeletonOf (twistDiagram up) = skeletonOf (twistDiagram true) := fun up => by
    cases up <;> rfl
  let α : sKTGSig.Kind := (ofDiagram _ (isDiagram_twistDiagram true)).1
  have hres : ∀ T : Finset ℕ, IsHomomorphicExpansionU.resolve (twistDiagram true) T =
      twistDiagram (decide (0 ∉ T)) := fun T => by
    by_cases h : 0 ∈ T <;>
      simp [IsHomomorphicExpansionU.resolve, twistDiagram, mapMarks, setStrands, setLoops,
        setChords, flipMark, h]
  let g : IsHomomorphicExpansionU.Singular 1 α.1 :=
    ⟨(twistDiagram true, {0}), by decide, by simp [twistDiagram], rfl, fun T => by
      rw [hres T]
      exact ⟨⟨_, isDiagram_twistDiagram _, rfl⟩, hsk _⟩⟩
  have hr : Relisted (IsHomomorphicExpansionU.chords (twistDiagram true) {0}) twistChord := by
    decide
  obtain ⟨⟨π, hπ, -, hZπ⟩, -⟩ := hZ
  obtain ⟨hmem, hπr⟩ := hπ 1 α g
  refine GoodChord.of_relisted ⟨α, g.isOn.1, mem_agreeing.2 ⟨_, hmem, ?_, ?_⟩⟩ hr
  · refine Finsupp.sum_congr fun x hx => ?_
    have hx' := Finsupp.support_finsetSum hx
    obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.1 hx'
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hT)
    exact congrArg _ (htw α _ (decide (0 ∉ T)) (congrArg (Quot.mk _) (hres T)))
  · exact congrArg Subtype.val ((hZπ 1 α ⟨_, hmem⟩).2 _ hπr)

include hZ hF0 hF hG h0 hm hz in
/-- An operation with two inputs on a graph and a good diagram gives a good diagram. -/
theorem goodChord_glue_right {j : Op₂} {s : sKTGSig.Kind} {g c : Diagram Unit}
    (hg : (Quot.mk _ g : Skeleton) = s.1) (hc : GoodChord Z F G m c) (hf : Fits j g c) :
    GoodChord Z F G m (glue j g c) := by
  obtain ⟨t, ⟨hcd, ht⟩, hmem⟩ := hc
  obtain ⟨hgd, hgs⟩ := isOn_of_quot_eq s hg
  let i : Sym₂ := ⟨(j, s, t), _, _, ChordRel.isGraph_skeleton hgd, ChordRel.isGraph_skeleton hcd,
    (fits_skeleton j).2 hf, hgs, ht⟩
  refine ⟨sKTGSig.cod (Sum.inr i), ⟨isChordDiagram_glue j hgd hcd hf, ?_⟩, ?_⟩
  · rw [quot_skeleton_glue j hgd hcd hf, hgs, ht]
    rfl
  · have h := bin_mem_agreeing_right hZ hF0 hF hG h0 hm hz i hmem (of_mem_chordSpace_zero s hg)
    rw [show i.1.1 = j from rfl, ChordSpace.bin_of K j hgd hcd] at h
    rwa [ChordSpace.chordBinary, if_pos hf] at h

include hZ hF0 hF hG h0 hm hz in
/-- An operation with two inputs on a good diagram and a graph gives a good diagram. -/
theorem goodChord_glue_left {j : Op₂} {s : sKTGSig.Kind} {g c : Diagram Unit}
    (hg : (Quot.mk _ g : Skeleton) = s.1) (hc : GoodChord Z F G m c) (hf : Fits j c g) :
    GoodChord Z F G m (glue j c g) := by
  obtain ⟨t, ⟨hcd, ht⟩, hmem⟩ := hc
  obtain ⟨hgd, hgs⟩ := isOn_of_quot_eq s hg
  let i : Sym₂ := ⟨(j, t, s), _, _, ChordRel.isGraph_skeleton hcd, ChordRel.isGraph_skeleton hgd,
    (fits_skeleton j).2 hf, ht, hgs⟩
  refine ⟨sKTGSig.cod (Sum.inr i), ⟨isChordDiagram_glue j hcd hgd hf, ?_⟩, ?_⟩
  · rw [quot_skeleton_glue j hcd hgd hf, hgs, ht]
    rfl
  · have h := bin_mem_agreeing_left hZ hF0 hF hG h0 hm hz i hmem (of_mem_chordSpace_zero s hg)
    rw [show i.1.1 = j from rfl, ChordSpace.bin_of K j hcd hgd] at h
    rwa [ChordSpace.chordBinary, if_pos hf] at h

include hZ hF hG in
/-- An operation with one input that has one term on a good diagram gives a good diagram. -/
theorem goodChord_unary {i : Op₁} {X Y : Diagram Unit} (hX : GoodChord Z F G m X)
    (h : ChordSpace.chordUnary i X = [(1, Y)]) : GoodChord Z F G m Y := by
  obtain ⟨t, ⟨hXd, ht⟩, hmem⟩ := hX
  have hY : ((1 : ℤ), Y) ∈ ChordSpace.chordUnary i X := h ▸ List.mem_singleton_self _
  refine ⟨sKTGSig.cod (Sum.inl (i, t)), ⟨isChordDiagram_of_mem_chordUnary i hXd hY, ?_⟩, ?_⟩
  · rw [quot_skeleton_chordUnary i hXd hY, ht]
    rfl
  · have h' := aux_mem_agreeing hZ hF hG (i, t) hmem
    rwa [ChordSpace.aux_of K i hXd, h] at h'

variable {k : ℕ} {vs : List Bool} {R : List Strand} {loops : List (List Mark)} {a c : End}

include hZ hF0 hF hG h0 hm hz in
/-- The chord of the twisted bubble glued into a graph cut at two places is good. -/
theorem goodChord_reglue (hc : GoodChord Z F G m twistChord)
    (hh : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops
      ([] : List Unit)).HasSkeleton)
    (hout : ∀ l : Leg, l = 1 ∨ l = 2 → End.leg (vs.length + 1) l = a ∨
      End.leg (vs.length + 1) l = c ∨ ∃ s ∈ R, s.1 = End.leg (vs.length + 1) l)
    {s : sKTGSig.Kind} (hs : (Quot.mk _ (Diagram.mk k (vs ++ [true, false]) 0
      (cutStrands vs.length a c R) loops []) : Skeleton) = s.1) :
    GoodChord Z F G m (reglue vs.length
      (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops [])) := by
  obtain ⟨ha, hc', hR⟩ := cut_old hh
  have h1 : GoodChord Z F G m (insert (End.leg vs.length 0)
      (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops []) twistChord) :=
    goodChord_glue_right hZ hF0 hF hG h0 hm hz (j := Sum.inl (Sum.inl (End.leg vs.length 0))) hs hc
      ⟨by simp [cutStrands, strandAt], by decide⟩
  have h2 : GoodChord Z F G m (unzipWith vs.length (vs.length + 2) [] []
      (insert (End.leg vs.length 0)
        (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops []) twistChord)) :=
    goodChord_unary hZ hF hG (i := Sum.inr (End.leg vs.length 0)) h1 (by
      simp [ChordSpace.chordUnary, ChordSpace.chordUnzip, ChordSpace.chordUnzipFrom,
        insert_twistChord hh, ArrowOp.splitWord, Unzippable, strandFrom, strandInto, isOut,
        leg_inj, ha.ne_leg, hc'.ne_leg, List.find?_append])
  refine goodChord_unary hZ hF hG (i := Sum.inr (End.leg (vs.length + 1) 0)) h2 ?_
  have hsome : ∀ l : Leg, l = 1 ∨ l = 2 →
      ((unzipWith vs.length (vs.length + 2) [] [] (insert (End.leg vs.length 0)
        (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops [])
          twistChord)).strandFrom (End.leg vs.length l)).isSome := fun l hl => by
    have e : End.map id (shiftDown [vs.length, vs.length + 2]) id (End.leg (vs.length + 1) l) =
        End.leg vs.length l := by rw [map_leg', (shiftDown_new vs.length).1]
    rw [unzipWith_inserted hh, strandFrom, List.find?_isSome]
    rcases hout l hl with h | h | ⟨r, hr, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        decide_eq_true (by rw [← h, e])⟩
    · exact ⟨_, List.mem_cons_self .., decide_eq_true (by rw [← h, e])⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem hr))), decide_eq_true (by rw [h, e])⟩
  have hs1 := hsome 1 (Or.inl rfl)
  have hs2 := hsome 2 (Or.inr rfl)
  simp only [reglue, unzipWith_inserted hh] at hs1 hs2 ⊢
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  have hne : ∀ ε, OldEnd k vs.length ε →
      End.map id (shiftDown [vs.length, vs.length + 2]) id ε ≠ End.leg (vs.length + 1) 0 := by
    rintro ε (h | h | h)
    · rw [map_mem_skelEnds h (by simp)]
      exact ne_of_mem_skelEnds h _ (Nat.le_succ _)
    all_goals rw [h, map_leg', hsa]; simp [leg_inj]
  simp only [ChordSpace.chordUnary, ChordSpace.chordUnzip, ChordSpace.chordUnzipFrom, if_pos]
  have hf : ∀ X : List Strand, X = (End.map id (shiftDown [vs.length, vs.length + 2]) id c,
        [Mark.under 0], End.leg (vs.length + 1) 1) ::
      (End.map id (shiftDown [vs.length, vs.length + 2]) id a, [Mark.over 0],
        End.leg (vs.length + 1) 2) :: (End.leg (vs.length + 1) 0, [], End.leg vs.length 0) ::
      R.map (fun s => (End.map id (shiftDown [vs.length, vs.length + 2]) id s.1, s.2.1,
        End.map id (shiftDown [vs.length, vs.length + 2]) id s.2.2)) →
      (Diagram.mk k (vs ++ [false, true]) 0 X loops [()]).strandFrom
          (End.leg (vs.length + 1) 0) =
        some (End.leg (vs.length + 1) 0, [], End.leg vs.length 0) ∧
      (Diagram.mk k (vs ++ [false, true]) 0 X loops [()]).isOut (End.leg (vs.length + 1) 1) ∧
      (Diagram.mk k (vs ++ [false, true]) 0 X loops [()]).isOut (End.leg (vs.length + 1) 2) := by
    rintro X rfl
    simp [strandFrom, strandInto, isOut, leg_inj, hne _ ha, hne _ hc']
  obtain ⟨hfrom, ho1, ho2⟩ := hf _ rfl
  rw [hfrom]
  simp [ArrowOp.splitWord, Unzippable, hs1, hs2, ho1, ho2]

include hZ hF0 hF hG h0 hm hz in
/-- Moving a closed component of a good diagram to the front keeps it good. -/
theorem goodChord_move_loop {s : sKTGSig.Kind}
    (hs : (Quot.mk _ strandGraph : Skeleton) = s.1) {vs : List Bool} {S : List Strand}
    {A B : List (List Mark)} {w : List Mark} {cs : List Unit}
    (h : GoodChord Z F G m (Diagram.mk k vs 0 S (A ++ w :: B) cs)) :
    GoodChord Z F G m (Diagram.mk k vs 0 S (w :: (A ++ B)) cs) := by
  have hd := h.choose_spec.1.1.1.1
  have hlt : ∀ x ∈ S, ∀ l, x.1 = End.tangle l ∨ x.2.2 = End.tangle l → l < k := fun x hx l hl =>
    HasSkeleton.lt_ends_of_mem hd hx hl
  have n1 : ∀ x ∈ S, ∀ j, k ≤ j → x.1 ≠ End.tangle j ∧ x.2.2 ≠ End.tangle j := fun x hx j hj =>
    ⟨fun e => absurd (hlt x hx _ (Or.inl e)) (by omega),
      fun e => absurd (hlt x hx _ (Or.inr e)) (by omega)⟩
  have hf : Fits (Sum.inl (Sum.inr A.length)) (Diagram.mk k vs 0 S (A ++ w :: B) cs) strandGraph :=
    ⟨by simp, by decide⟩
  have := goodChord_glue_left hZ hF0 hF hG h0 hm hz hs h hf
  have e : glue (Sum.inl (Sum.inr A.length)) (Diagram.mk k vs 0 S (A ++ w :: B) cs) strandGraph =
      Diagram.mk k vs 0 S (w :: (A ++ B)) cs := by
    have hi : Insertable strandGraph := by decide
    have hN : ∀ j, k ≤ j → S.find? (fun x => decide (x.1 = End.tangle j)) = none ∧
        S.find? (fun x => decide (x.2.2 = End.tangle j)) = none := fun j hj =>
      ⟨List.find?_eq_none.2 fun x hx => by simp [(n1 x hx j hj).1],
        List.find?_eq_none.2 fun x hx => by simp [(n1 x hx j hj).2]⟩
    have hM : ∀ j, k ≤ j → ∀ w e, (End.tangle j, w, e) ∉ S ∧ (e, w, End.tangle j) ∉ S :=
      fun j hj w e => ⟨fun hx => (n1 _ hx j hj).1 rfl, fun hx => (n1 _ hx j hj).2 rfl⟩
    show insertLoop _ _ _ = _
    simp only [insertLoop, if_pos hi]
    simp [strandGraph, juxt, isOut, strandInto, strandFrom, fuse, map_tangle', tangle_inj',
      Nat.add_comm 1 k, List.erase_append, List.find?_append, hN k le_rfl,
      hM k le_rfl, List.eraseIdx_append_of_length_le]
  rwa [e] at this

include hZ hF0 hF hG h0 hm hz in
/-- **Every order of the closed components of a good diagram is good.** -/
theorem goodChord_loops_perm {s : sKTGSig.Kind}
    (hs : (Quot.mk _ strandGraph : Skeleton) = s.1) {vs : List Bool} {S : List Strand}
    {cs : List Unit} {L L' : List (List Mark)} (hp : L.Perm L')
    (h : GoodChord Z F G m (Diagram.mk k vs 0 S L cs)) :
    GoodChord Z F G m (Diagram.mk k vs 0 S L' cs) := by
  have key : ∀ R A D : List (List Mark), A.Perm R →
      GoodChord Z F G m (Diagram.mk k vs 0 S (D ++ A) cs) →
      GoodChord Z F G m (Diagram.mk k vs 0 S (R.reverse ++ D) cs) := fun R => by
    induction R with
    | nil => intro A D hA hD; simpa [hA.eq_nil] using hD
    | cons w R ih =>
      intro A D hA hD
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem (hA.symm.subset (List.mem_cons_self ..))
      rw [← List.append_assoc] at hD
      have h' := goodChord_move_loop hZ hF0 hF hG h0 hm hz hs hD
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      refine ih (A₁ ++ A₂) (w :: D) ((List.perm_middle.symm.trans hA).cons_inv) ?_
      rwa [List.cons_append, ← List.append_assoc]
  simpa using key L'.reverse L [] (hp.trans L'.reverse_perm.symm) h

end SKTG

end WFoamB
