/-
Virtual link diagrams are determined by their signed codes up to virtual moves.
-/
import Canon.Lemmas.Virtual.Word.Alexander
import Canon.Lemmas.Virtual.Word.Moves
import Canon.Lemmas.Virtual.Word.Row

/-!
# Virtual link diagrams with the same signed code

Two virtual link diagrams whose classical crossings have the same signed code, up to the names of
the crossings, differ by isotopies and virtual moves: the strands between the classical crossings
may take any way.  Both diagrams are closed virtual braids, and a closed virtual braid is brought to
a form that is read off its code.

## Main results

* `Virtual.OrientedDiagram.DetourEquivalent.iso_diagramCode`: virtual moves keep the code.
* `Virtual.detourEquivalent_iff_iso_diagramCode`: diagrams with the same code differ by virtual
  moves.
-/

open Diagram Reidemeister Braid BraidGroup MarkedWord SharedLemmas.CodeRealisation

namespace Virtual

/-- Isotopies and virtual moves keep the signed code of the classical crossings. -/
theorem OrientedDiagram.DetourEquivalent.iso_diagramCode {X Y : OrientedDiagram}
    (h : X.DetourEquivalent Y) : (Arrow.diagramCode X).Iso (Arrow.diagramCode Y) := by
  induction h with
  | rel U V h =>
    exact h.elim Arrow.iso_diagramCode_of_isPlanarIsotopic Arrow.iso_diagramCode_of_isVirtualMove
  | refl U => exact .refl _
  | symm U V _ ih => exact ih.symm
  | trans U V W _ _ ih ih' => exact ih.trans ih'

namespace BraidWord

variable {n : ℕ}

/-! ### Closed virtual braids with further circles -/

/-- The closure of a virtual braid together with `l` circles without crossings. -/
def closureAdd (w : BraidWord n) (l : ℕ) : OrientedDiagram :=
  closedPicture w.toBraid w.isVirtual w.get_toBraid_of_isVirtual
    ((closureDiagram w.toBraid).loops + l)

/-- The word on one more strand has as many letters. -/
theorem length_toBraid_lift (w : BraidWord n) : w.lift.toBraid.length = w.toBraid.length := by
  rw [length_toBraid, length_toBraid]
  exact List.length_map _

/-- The word on one more strand has letters of the same kinds at the same positions. -/
theorem get_lift (w : BraidWord n) (j : Fin w.lift.length) :
    (w.lift.get j).1.val = (w.get (j.cast (List.length_map _))).1.val ∧
      (w.lift.get j).2 = (w.get (j.cast (List.length_map _))).2 := by
  have h : w.lift.get j = (⟨(w.get (j.cast (List.length_map _))).1.val, by
    have := (w.get (j.cast (List.length_map _))).1.isLt; omega⟩,
      (w.get (j.cast (List.length_map _))).2) := List.getElem_map _
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The word on one more strand begins with the same letters. -/
theorem isWordPrefix_lift (w : BraidWord n) : IsWordPrefix w.toBraid w.lift.toBraid :=
  ⟨w.length_toBraid_lift.ge, fun j => by
    rw [get_toBraid, get_toBraid]
    exact (w.get_lift _).1, fun j => by
    rw [get_toBraid, get_toBraid]
    exact congrArg (·.getD false) (w.get_lift _).2⟩

/-- A further strand without crossings is a circle. -/
theorem loops_lift (w : BraidWord n) :
    (closureDiagram w.lift.toBraid).loops = (closureDiagram w.toBraid).loops + 1 := by
  have h := w.isWordPrefix_lift
  have h1 : ∀ p, (∀ j, ¬ Touches w.lift.toBraid p j) ↔ ∀ j, ¬ Touches w.toBraid p j := fun p =>
    ⟨fun hp j hj => hp _ (h.touches_head.2 hj), fun hp j hj =>
      hp ⟨j.val, w.length_toBraid_lift ▸ j.isLt⟩ (h.touches_head.1 hj)⟩
  have h2 : ∀ j, ¬ Touches w.toBraid n j := fun j hj => by
    have := (w.toBraid.get j).1.isLt
    unfold Touches at hj
    omega
  rw [loops_closureDiagram_eq_card_filter, loops_closureDiagram_eq_card_filter,
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [h1, Fin.val_castSucc, Fin.val_last, h2, not_false_eq_true, implies_true, if_true]

/-- A further strand without crossings gives a further circle. -/
theorem isPlanarIsotopic_closureAdd (w : BraidWord n) (l : ℕ) :
    (w.closureAdd (l + 1)).IsPlanarIsotopic (w.lift.closureAdd l) := by
  have h := w.isWordPrefix_lift
  have hlen := w.length_toBraid_lift
  have hedge : ∀ (c : Fin w.toBraid.length) (i : ZMod 4), closureEdge w.lift.toBraid (h.head c, i) =
      (h.head (closureEdge w.toBraid (c, i)).1, (closureEdge w.toBraid (c, i)).2) := by
    intro c i
    have hor : ∀ p, ∀ m : Fin w.lift.toBraid.length, w.toBraid.length ≤ m.val →
        ¬ Touches w.lift.toBraid p m := fun p m hm => absurd m.isLt (by omega)
    obtain ⟨p, j, k, hj, hjk, hd | hd⟩ := exists_below_or_above w.toBraid (c, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      rw [closureEdge_below hj hjk]
      exact h.closureEdge_head hj hjk (.inr (hor p))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      rw [closureEdge_above hj hjk]
      exact closureEdge_symm (h.closureEdge_head hj hjk (.inr (hor p)))
  refine ⟨?_, finCongr hlen.symm, fun _ => 0, fun c i => ?_, fun c => ?_, fun c i _ => ?_,
    fun c i => ?_⟩
  · change (closureDiagram w.toBraid).loops + (l + 1) = (closureDiagram w.lift.toBraid).loops + l
    rw [loops_lift]
    omega
  · change closureEdge w.lift.toBraid (h.head c, i + 0) =
      (h.head (closureEdge w.toBraid (c, i)).1, (closureEdge w.toBraid (c, i)).2 + 0)
    rw [add_zero, add_zero]
    exact hedge c i
  · exact congrArg Option.isNone (w.get_lift _).2
  · change (decide (i + 0 = 1 ∨ i + 0 = 3) == (w.lift.toBraid.get (h.head c)).2) =
      (decide (i = 1 ∨ i = 3) == (w.toBraid.get c).2)
    rw [add_zero]
    exact congrArg (decide (i = 1 ∨ i = 3) == ·) (h.snd_eq c)
  · exact congrArg (fun t : ZMod 4 => decide (t = 0 ∨ t = 3)) (add_zero i)

/-! ### The trace of closed virtual braids -/

/-- The class of the closure of a virtual braid up to isotopies and virtual moves. -/
def closureClass (n : ℕ) (w : BraidWord n) :
    Quot fun U V : OrientedDiagram => U.IsPlanarIsotopic V ∨ U.IsVirtualMove V :=
  Quot.mk _ w.closure

/-- The closure does not change under the moves of virtual letters. -/
theorem isClosureInvariant_closureClass : IsClosureInvariant closureClass where
  rotate a w := Quot.eqvGen_sound (detourEquivalent_rotate a w)
  rel w _ _ h := by
    cases h with
    | cancel i =>
      rw [List.append_nil]
      exact Quot.eqvGen_sound (detourEquivalent_cancel w i)
    | far i j x y h => exact Quot.eqvGen_sound (detourEquivalent_swap w i j h x y)
    | slide i j x h => exact Quot.eqvGen_sound (detourEquivalent_slide w i j h x)
  stabilise w i hi := Quot.eqvGen_sound (detourEquivalent_stabilise w i hi)

/-- Adding strands to a closed virtual braid adds circles. -/
theorem liftTrace_iterate_mk {f : ∀ n, Class n → Quot fun U V : OrientedDiagram =>
      U.IsPlanarIsotopic V ∨ U.IsVirtualMove V} (hf : ∀ n w, f n (mk w) = closureClass n w) (l : ℕ)
    (w : BraidWord n) : (liftTrace^[l] f) n (mk w) = Quot.mk _ (w.closureAdd l) := by
  induction l generalizing n w with
  | zero => exact hf n w
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (congrArg _ (liftHom_mk w)).trans
      ((ih w.lift).trans (Quot.sound (.inl (w.isPlanarIsotopic_closureAdd l))).symm)

end BraidWord

open BraidWord in
/-- Virtual link diagrams whose classical crossings have the same signed code, up to the names of
the crossings, differ by isotopies and virtual moves. -/
theorem detourEquivalent_iff_iso_diagramCode {X Y : OrientedDiagram} :
    X.DetourEquivalent Y ↔ (Arrow.diagramCode X).Iso (Arrow.diagramCode Y) := by
  refine ⟨fun h => h.iso_diagramCode, fun h => ?_⟩
  obtain ⟨f, hf, hF⟩ := isClosureInvariant_closureClass.exists_isTrace
  have hl : ∀ l, IsTrace (liftTrace^[l] f) := fun l => by
    induction l with
    | zero => exact hf
    | succ l ih => rw [Function.iterate_succ_apply']; exact ih.liftTrace
  -- every diagram is brought to a form read off its code
  have key : ∀ Z : OrientedDiagram, ∃ (m : ℕ) (G : GaussCode (Fin m))
      (e : Fin m × Bool ≃ Fin (m * 2)), G.Iso (Arrow.diagramCode Z) ∧
        Quot.mk _ Z = (liftTrace^[G.loops] f) (m * 2) (codeForm G e) := by
    intro Z
    obtain ⟨n, w, hw⟩ := exists_detourEquivalent_closure Z
    obtain ⟨m, N, G, e, hG⟩ := hf.exists_codeForm (mk w)
    obtain ⟨A, u, hu, hloops, hcode⟩ := exists_mk_eq_codeForm G
    have h1 : Quot.mk _ Z = (liftTrace^[G.loops] f) (m * 2) (codeForm G A) := by
      rw [(hl _).codeForm_congr (.refl G) A e, ← hG, hF]
      exact Quot.eqvGen_sound hw
    refine ⟨m, G, A, hcode.trans ?_, h1⟩
    rw [← hu, liftTrace_iterate_mk hF, closureAdd, hloops, zero_add] at h1
    exact (OrientedDiagram.DetourEquivalent.iso_diagramCode (Quot.eqvGen_exact h1)).symm
  obtain ⟨m, G, e, hG, hX⟩ := key X
  obtain ⟨m', G', e', hG', hY⟩ := key Y
  have hGG' : G.Iso G' := (hG.trans h).trans hG'.symm
  have hloops : G'.loops = G.loops := by
    obtain ⟨ε, rfl⟩ := hGG'
    rfl
  refine Quot.eqvGen_exact (hX.trans (Eq.trans ?_ hY.symm))
  rw [hloops]
  exact (hl _).codeForm_congr hGG' e e'

/-- **What the virtual moves do**: with planar isotopies they join two virtual link diagrams exactly
if the signed codes of the classical crossings agree up to the names of the crossings. -/
theorem eqvGen_isVirtualMove_iff {X Y : OrientedDiagram} :
    Relation.EqvGen (fun U V => U.IsPlanarIsotopic V ∨ U.IsVirtualMove V) X Y ↔
      (Arrow.diagramCode X).Iso (Arrow.diagramCode Y) :=
  detourEquivalent_iff_iso_diagramCode

end Virtual
