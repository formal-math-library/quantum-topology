import Canon.Lemmas.WFoam.SKTG.Agreement
import Canon.Lemmas.WFoam.SKTG.OpenedUnary
import Canon.Lemmas.WFoam.SKTG.BubbleValue
import Canon.Lemmas.WFoam.SKTG.GeneratorsAgree
import Canon.Lemmas.WFoam.SKTG.TwistComposite

/-!
# Agreement on the strand and on the bubble

A homomorphic expansion of knotted graphs has the value `1` on the strand, which is its own
insertion into itself, and on the bubble, so its image under `α` is the value of their foams.

## Main results

* `WFoamB.SKTG.alphaFamily_bubbleDiagram`, `WFoamB.SKTG.alphaFamily_strandDiagram`.
-/

open GradedCompletion (component)

namespace WFoamB

open WFoamB.Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf
open IsHomomorphicExpansionU (resolve chords Singular resolution)

variable {K : Type*} [Field K] [CharZero K]
  {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- **Agreement on the bubble.** -/
theorem alphaFamily_bubbleDiagram (hZu : IsHomomorphicExpansionU K Zu) {V : Series K 2}
    (hV : IsVertexSeries V) (C : Series K 1) (k : ℕ) :
    alphaFamily Zu _ (ofDiagram _ isDiagram_bubbleDiagram).2 k =
      openedValue K (BoxValues.standard (fun _ => V) C) bubbleDiagram k := by
  obtain ⟨c, hc, -⟩ := exists_representative (Zu _ (ofDiagram _ isDiagram_bubbleDiagram).2 k).2
  rw [alphaFamily_eq_toOpened Zu _ (g := bubbleDiagram) rfl
      (by exact Quot.sound ⟨⟨by decide, by decide⟩, by decide⟩) hc,
    (isDrawn_bubbleDiagram hZu _ _ rfl).mk_alphaLin
      (ChordSpace.isChordFrame_middleFrame (Or.inl ⟨rfl, rfl⟩))
      ⟨by unfold HasSkeleton; decide, by decide, by decide⟩ hc,
    openedValue, openLoops_of_loops_eq_nil (by decide), value_toFoam_bubbleDiagram true hV]
  refine congrArg (toOpened K) ?_
  rw [fillSeries, fillSeries]
  exact fill_eq_of_same K true ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
    isFrame_bubbleFrame (by decide +kernel) _

omit [CharZero K] in
/-- The chord diagrams on the strand. -/
theorem eq_of_isOn_strand {d : Diagram Unit} (hd : ChordSpace.IsOn
    (ofDiagram _ isDiagram_strandDiagram).1 d) :
    ∃ w, d = Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] d.chords := by
  have h : SameEdges (strandDiagram.skeleton : Diagram Unit) d := sameEdges_of_skeleton_eq (by
    have h' := hd.2
    rw [show (ofDiagram _ isDiagram_strandDiagram).1.1 =
      Quot.mk _ (strandDiagram.skeleton : Diagram Unit) from Quot.sound
        ⟨⟨by decide, by decide⟩, by decide⟩] at h'
    exact h'.symm)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [show ((strandDiagram.skeleton : Diagram Unit).strands.map fun s => (s.1, s.2.2)) =
    [(End.tangle 0, End.tangle 1)] from rfl] at h4
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 (show d.strands.length = 1 by
    simpa using h4.length_eq)
  rw [hs] at h4
  have h6 : (s.1, s.2.2) = (End.tangle 0, End.tangle 1) := by simpa using h4
  simp only [Prod.mk.injEq] at h6
  refine ⟨s.2.1, ?_⟩
  conv_lhs => rw [← mk_eta d]
  rw [hs, h1, h2, h3, List.eq_nil_of_length_eq_zero h5, ← h6.1, ← h6.2]
  rfl

omit [CharZero K] in
/-- The strand is a unit of the insertion into the strand. -/
theorem insert_strandDiagram (w : List Mark) (cs : List Unit) :
    insert (End.tangle 0) (Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] cs)
        (strandDiagram.skeleton : Diagram Unit) =
      Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] cs ∧
    insert (End.tangle 0) (strandDiagram.skeleton : Diagram Unit)
        (Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] cs) =
      Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] cs := by
  have e : Mark.map (fun x => x) = id := by
    funext z
    rcases z with (k | k) | _ <;> rfl
  constructor
  · simp +decide [insert, strandDiagram, Diagram.skeleton, strandAt, Diagram.juxt, fuse,
      strandInto, Diagram.setStrands, Diagram.setEnds, List.find?, End.map, strandFrom]
  · simp +decide [insert, strandDiagram, Diagram.skeleton, strandAt, Diagram.juxt, fuse,
      strandInto, Diagram.setStrands, Diagram.setEnds, List.find?, End.map, strandFrom, e,
      Insertable, isOut]

omit [CharZero K] in
/-- An expansion has the value `1` on the strand. -/
theorem apply_strandDiagram (hZu : IsHomomorphicExpansionU K Zu) (m : ℕ) :
    (Zu _ (ofDiagram _ isDiagram_strandDiagram).2 m).1 =
      if m = 0 then ChordSpace.of K (strandDiagram.skeleton : Diagram Unit) else 0 := by
  set α := (ofDiagram _ isDiagram_strandDiagram).1
  set z := (ofDiagram _ isDiagram_strandDiagram).2
  have hres : ∀ T, resolve strandDiagram T = strandDiagram := fun T => by
    simp [resolve, strandDiagram, Diagram.mapMarks, setStrands, setLoops, setChords]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · let g := singularOf isDiagram_strandDiagram (k := 0) ∅ (Finset.empty_subset _)
        Finset.card_empty (fun T => by rw [hres]; exact ⟨isDiagram_strandDiagram, rfl⟩)
      have hz := extend_resolution hZu (α := α) g
      have hr : resolution K 0 α.1 g = Finsupp.single z (1 : K) := by
        refine (Finset.sum_singleton _ _).trans ?_
        congr 1
      rw [hr] at hz
      simp [AlgStructure.extend] at hz
      rw [if_pos rfl, hz]
      exact congrArg (ChordSpace.of K) (show chords strandDiagram ∅ = _ by decide +kernel)
    · rw [if_neg hm.ne']
      have hf : Fits (Sum.inl (Sum.inl (End.tangle 0))) (strandDiagram.skeleton : Diagram Unit)
          strandDiagram.skeleton := show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩
      let i : Sym₂ := ⟨(Sum.inl (Sum.inl (End.tangle 0)), α, α),
        applies_ofDiagram isDiagram_strandDiagram isDiagram_strandDiagram hf⟩
      let x : sKTG.Obj (sKTGSig.cod (Sum.inr i)) :=
        sKTG.op (Sum.inr i) (fun l => match l with | ⟨0, _⟩ => z | ⟨1, _⟩ => z)
      have e : x.1 = z.1 :=
        (Class.binary_mk _ isDiagram_strandDiagram isDiagram_strandDiagram).trans
        (congrArg (Quot.mk _) (show glue (Sum.inl (Sum.inl (End.tangle 0)))
          strandDiagram strandDiagram = strandDiagram by decide +kernel))
      have h := ((coe_apply_eq x z e m).symm.trans ((hZu.intertwines m).binary i _))
      have h0 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          p ∉ ({(0, m), (m, 0)} : Finset (ℕ × ℕ)) →
          ChordSpace.bin K i.1.1 (Zu α z p.1).1 (Zu α z p.2).1 = 0 := fun p hp hp' => by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp'
        have h1 : p.1 ≠ 0 := fun e => hp'.1 (Prod.ext e (by omega))
        have h2 : p.1 ≠ m := fun e => hp'.2 (Prod.ext e (by omega))
        rw [ih p.1 (by omega), if_neg h1, map_zero, LinearMap.zero_apply]
      rw [← Finset.sum_subset (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.2 (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp)) h0,
        Finset.sum_pair (fun e => hm.ne' (congrArg Prod.fst e).symm)] at h
      dsimp only at h
      rw [ih 0 hm, if_pos rfl] at h
      have hunit : ∀ y ∈ ChordSpace K α m,
          ChordSpace.bin K i.1.1 (ChordSpace.of K (strandDiagram.skeleton : Diagram Unit)) y = y ∧
          ChordSpace.bin K i.1.1 y (ChordSpace.of K (strandDiagram.skeleton : Diagram Unit)) = y :=
        fun y hy => by
        have hs : ChordRel.IsChordDiagram (strandDiagram.skeleton : Diagram Unit) :=
          ⟨(isGraph_skeleton isDiagram_strandDiagram.1).1, rfl, by decide, Or.inr rfl⟩
        induction hy using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => simp [hu.1, hu.2, hv.1, hv.2]
        | smul c u _ hu => simp [hu.1, hu.2]
        | mem u hu =>
          obtain ⟨d, hd, -, rfl⟩ := hu
          obtain ⟨w, hw⟩ := eq_of_isOn_strand hd
          obtain ⟨h1, h2⟩ := insert_strandDiagram w d.chords
          rw [← hw] at h1 h2
          have hi : Insertable d := by
            rw [hw]; exact ⟨rfl, by simp +decide [isOut, strandInto, strands_mk]⟩
          refine ⟨?_, ?_⟩
          · rw [ChordSpace.bin_of K _ hs hd.1, ChordSpace.chordBinary, if_pos (show Fits i.1.1
              (strandDiagram.skeleton : Diagram Unit) d from ⟨by decide, hi⟩),
            show glue i.1.1 (strandDiagram.skeleton : Diagram Unit) d = d
              from h2]
            rfl
          · rw [ChordSpace.bin_of K _ hd.1 hs, ChordSpace.chordBinary, if_pos (show Fits i.1.1 d
              (strandDiagram.skeleton : Diagram Unit) from ⟨by rw [hw]; rfl, by decide⟩),
              show glue i.1.1 d (strandDiagram.skeleton : Diagram Unit) = d from h1]
            rfl
      rw [(hunit _ (Zu α z m).2).1, (hunit _ (Zu α z m).2).2] at h
      exact left_eq_add.1 h

/-- **Agreement on the strand.** -/
theorem alphaFamily_strandDiagram (hZu : IsHomomorphicExpansionU K Zu) (V : Series K 2)
    (C : Series K 1) (k : ℕ) :
    alphaFamily Zu _ (ofDiagram _ isDiagram_strandDiagram).2 k =
      openedValue K (BoxValues.standard (fun _ => V) C) strandDiagram k := by
  have hs : ChordRel.IsChordDiagram (strandDiagram.skeleton : Diagram Unit) :=
    ⟨(isGraph_skeleton isDiagram_strandDiagram.1).1, rfl, by decide, Or.inr rfl⟩
  have hv : value K true (BoxValues.standard (fun _ => V) C) (toFoam strandDiagram) k =
      if k = 0 then ArrowSpace.of K true (strandDiagram.skeleton : Diagram Unit) else 0 := by
    set d : Diagram Bool := toFoam strandDiagram with hd
    have hdv : d.Valid := by rw [hd]; decide
    have : IsEmpty (Fin d.chords.length ⊕ Fin d.vertices.length) :=
      ⟨fun x => x.elim Fin.elim0 Fin.elim0⟩
    have : IsEmpty (Fin d.caps) := ⟨Fin.elim0⟩
    let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 0 :=
      Equiv.equivOfIsEmpty _ _
    rw [value, boxEval_eq K true _ _ hdv.isLabelling_slotAt e]
    have hF : Diagram.frameWith (fun x => (d.slotAt x).map e) d =
        (strandDiagram.skeleton : Diagram Unit) := rfl
    have h1 : boxProd (n := 0) e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
        ((BoxValues.standard (fun _ => V) C).one d) = 1 := by
      unfold boxProd
      simp [Finset.univ_eq_empty]
    have hfr := (hdv.isLabelling_slotAt.map e).isFrame
    rw [hF] at hfr ⊢
    rw [h1, fillSeries, GradedCompletion.component_one]
    split_ifs with hm
    · rw [show (1 : ArrowAlgebra K 0) = ArrowAlgebra.of K (1 : StrandDiagram 0) by
          rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one], fill_of K true hfr]
      exact congrArg (ArrowSpace.of K true) (by decide +kernel)
    · exact map_zero _
  rw [alphaFamily, apply_strandDiagram hZu k, openedValue,
    openLoops_of_loops_eq_nil (by decide), hv]
  split_ifs with hm
  · rw [openedAlphaMap_of hs, Orientation.mk_orientSum,
      openLoops_of_loops_eq_nil (by decide)]
    simp only [show (toFoam (strandDiagram.skeleton : Diagram Unit)).chords.length = 0 from rfl,
      Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton]
    exact congrArg (fun d => toOpened K (ArrowSpace.of K true d)) (by decide +kernel)
  · rw [map_zero, map_zero]

end SKTG

end WFoamB
