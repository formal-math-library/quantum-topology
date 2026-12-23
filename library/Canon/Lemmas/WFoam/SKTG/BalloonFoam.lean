import Canon.Lemmas.WFoam.SKTG.NooseFoam
import Canon.Lemmas.WFoam.SKTG.AssociatorChords

/-!
# The balloon read as a foam

The balloon read as a foam is a splitting vertex whose branches are joined by a loop, with its
stem at the tangle end. The value of an expansion on it is drawn on the loop, and by VI every
arrow diagram on it, so also the image under `α` of every chord diagram, is a combination of
diagrams drawn on the loop alone.

## Main results

* `WFoamB.ArrowSpace.value_toFoam_balloonDiagram`: the value on the balloon.
* `WFoamB.ArrowSpace.of_mem_range_fill_balloonFrame`: the arrow diagrams on the balloon lie in
  the image of the loop.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace StrandDiagram
open IsFoamOf (toFoam)

namespace SKTG

/-- The balloon: a positive vertex with its distinguished edge coming from the tangle end and a
loop from its leg `1` to its leg `2`. -/
def balloonDiagram {σ : Type} : Diagram σ :=
  Diagram.mk 1 [true] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 0 2)] [] []

/-- The balloon read as a foam, with a slot on its loop. -/
def balloonFrame : Diagram Unit :=
  Diagram.mk 1 [false] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [Mark.over 0], End.leg 0 2)] [] [()]

theorem isFrame_balloonFrame : balloonFrame.IsFrame 1 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K] (o : Bool)

/-- **The value on the balloon** is drawn on its loop. -/
theorem value_toFoam_balloonDiagram [CharZero K] (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.balloonDiagram : Diagram Bool)) =
      fillSeries K o SKTG.balloonFrame
        (rewordSeries K (![[1, 0]] : Fin 1 → List (Fin 2)) (by unfold IsRewiring; decide)
          (vertexSeries K V false true false)) := by
  let d : Diagram Bool := toFoam SKTG.balloonDiagram
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 2 :=
    ((Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).prodCongr (Equiv.refl _))).trans
      (finProdFinEquiv.trans (finCongr rfl))
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inl (Sum.inr ⟨0, by decide⟩)} := by
    decide
  have hX : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, by decide⟩) =
      vertexSeries K V false true false := rfl
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) = vertexSeries K V false true false := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_singleton]
    simp only [boxTerm, hX]
    exact (placeSeries_congr (f' := fun i : Fin 2 => i) _
      (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _).trans (placeSeries_id (fun _ _ h => h) _)
  rw [hp, show (d.frameWith fun x => (d.slotAt x).map e) =
      SKTG.balloonFrame.regroup (![[1, 0]] : Fin 1 → List (Fin 2)) from rfl,
    fillSeries_regroup K o SKTG.isFrame_balloonFrame (by unfold IsRewiring; decide)]

/-- A valid diagram on the balloon with all its arrow ends on the loop fills the frame. -/
theorem of_mem_range_fill_balloonFrame_loop {cs : List Unit} {w : List Mark}
    (hw : ∀ x ∈ w, x ≠ Mark.wen)
    (h : (Diagram.mk 1 [false] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)]
      [] cs).Valid) :
    of K o (Diagram.mk 1 [false] 0
        [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] cs) ∈
      LinearMap.range (fill K o (n := 1) SKTG.balloonFrame) := by
  have hp : w.Perm ((List.range cs.length).flatMap fun c => [Mark.over c, Mark.under c]) := by
    refine (List.Perm.of_eq ?_).trans h.2
    have hf := List.filter_eq_self.2 fun x hx => decide_eq_true (hw x hx)
    simp only [Diagram.marks, Diagram.words, Diagram.mk, Diagram.strands, Diagram.loops,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.nil_append]
    exact hf.symm
  have hl : ∀ x ∈ w, endMark (SKTG.markLetter x) = x := fun x hx => by
    rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · rfl
    · rfl
    · exact absurd rfl (hw _ hx)
  have he : (ArrowWord.ends fun _ : Fin 1 => w.map SKTG.markLetter).Perm
      ((List.range cs.length).flatMap fun a => [Sum.inl a, Sum.inr a]) := by
    simpa [ArrowWord.ends, List.finRange_succ, List.map_flatMap, SKTG.markLetter]
      using hp.map SKTG.markLetter
  obtain ⟨hdeg, hval⟩ := ArrowWord.isValid_of_perm he
  refine ⟨ArrowAlgebra.of K (StrandDiagram.ofWord fun _ => w.map SKTG.markLetter), ?_⟩
  rw [fill_of K o SKTG.isFrame_balloonFrame, StrandDiagram.fillIn, StrandDiagram.degree,
    StrandDiagram.ofWord_val hval, hdeg]
  refine congrArg (of K o) ?_
  have hcs : List.replicate cs.length () = cs :=
    (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
  have hmap : (w.map SKTG.markLetter).map endMark = w := by
    rw [List.map_map]
    exact (List.map_congr_left hl).trans (List.map_id' w)
  simp only [hmap, hcs]
  simp only [Diagram.reword, SKTG.balloonFrame, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- **Every arrow diagram on the balloon is drawn on the loop**, by VI at the vertex. -/
theorem of_mem_range_fill_balloonFrame {cs : List Unit} {u w : List Mark}
    (hu : ∀ x ∈ u, x ≠ Mark.wen) (hw : ∀ x ∈ w, x ≠ Mark.wen)
    (h : (Diagram.mk 1 [false] 0 [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)]
      [] cs).Valid) :
    of K o (Diagram.mk 1 [false] 0
        [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] cs) ∈
      LinearMap.range (fill K o (n := 1) SKTG.balloonFrame) := by
  set d₀ : Diagram Unit := Diagram.mk 1 [false] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] cs with hd₀
  have hsk : d₀.HasSkeleton := by
    unfold HasSkeleton
    exact (show (Diagram.mk 1 [false] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 0 1, [], End.leg 0 2)] [] ([] : List Unit)).HasSkeleton by
        unfold HasSkeleton; decide)
  set a : Fin 3 → Bool := fun l => (d₀.strandFrom (End.leg 0 l)).isSome with ha
  have hs : ∀ l, StartsAt d₀ (End.leg 0 l) (a l) := fun l => hsk.startsAt _
  have ea : a 0 = false ∧ a 1 = true ∧ a 2 = false := ⟨rfl, rfl, rfl⟩
  have hne : (End.tangle 0 = End.leg 0 1 ↔ False) ∧ (End.tangle 0 = End.leg 0 2 ↔ False) ∧
      (End.tangle 0 = End.leg 0 0 ↔ False) ∧ (End.leg 0 0 = End.leg 0 1 ↔ False) ∧
      (End.leg 0 0 = End.leg 0 2 ↔ False) ∧ (End.leg 0 1 = End.leg 0 2 ↔ False) ∧
      (End.leg 0 1 = End.leg 0 0 ↔ False) ∧ (End.leg 0 2 = End.leg 0 0 ↔ False) ∧
      (End.leg 0 2 = End.leg 0 1 ↔ False) := by decide
  have e : Diagram.mk 1 [false] 0
      [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] cs =
      insertWord (End.leg 0 0) (dirWord (a 0) u.reverse) d₀ := by
    simp [insertWord, hd₀, dirWord, ea.1, setStrands, hne]
  rw [e] at h ⊢
  rw [of_insertWord_stem K o u.reverse (a := a) (d := d₀) Nat.one_pos hs
    (fun x hx => hu x (List.mem_reverse.1 hx)) h]
  refine Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ ?_
  set p := u.reverse.filter fun x => x ∉ T
  set q := u.reverse.filter fun x => x ∈ T
  have e' : insertWord (End.leg 0 2) (dirWord (!a 2) p)
      (insertWord (End.leg 0 1) (dirWord (!a 1) q) d₀) = Diagram.mk 1 [false] 0
      [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, q.reverse ++ w ++ p, End.leg 0 2)] [] cs := by
    simp [insertWord, hd₀, dirWord, ea.2.1, ea.2.2, setStrands, hne]
  rw [e']
  have hq : ∀ x ∈ q.reverse ++ w ++ p, x ≠ Mark.wen := fun x hx => by
    simp only [q, p, List.mem_append, List.mem_reverse, List.mem_filter] at hx
    rcases hx with (hx | hx) | hx
    exacts [hu x hx.1, hw x hx, hu x hx.1]
  refine of_mem_range_fill_balloonFrame_loop o hq ⟨?_, ?_⟩
  · exact hsk
  · refine List.Perm.trans ?_ h.2
    refine List.Perm.filter _ ?_
    have hqp : (q ++ p).Perm u.reverse :=
      (List.Perm.of_eq (by simp [q, p])).trans
        (List.filter_append_perm (fun x => decide (x ∈ T)) u.reverse)
    simp only [hd₀, insertWord, setStrands, dirWord, ea.1]
    simp only [Diagram.marks, Diagram.words, Diagram.mk, Diagram.strands, Diagram.loops]
    simp only [List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.nil_append, List.reverse_reverse]
    simp only [hne, if_false, if_true]
    refine List.Perm.trans (l₂ := (q ++ p) ++ w) ?_
      (((hqp.trans (List.reverse_perm u)).append_right w).trans (List.Perm.of_eq (by simp)))
    refine ((q.reverse_perm.append_right w).append_right p).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left q

end ArrowSpace

end WFoamB
