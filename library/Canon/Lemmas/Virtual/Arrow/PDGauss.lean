/-
Erased crossings and moved strands of an oriented diagram code, read on its signed Gauss code.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Reidemeister.GaussOfPD
import Canon.Lemmas.Reidemeister.GaussPD

/-!
# Moves of diagram codes on their signed Gauss codes

The Gauss code `Reidemeister.gaussOfPD` of an oriented diagram code is read off the code by
following the arcs.  Pulling strands straight through crossings of the diagram code takes their
passages out of the Gauss code.  Nothing here asks the crossings to be over or under crossings, so
the lemmas serve codes in which some crossings are virtual.

* `Reidemeister.GaussCode.detach_detach_edge_shift`: pulling the strands straight at a crossing,
  whatever the labels of its darts.
* `Reidemeister.shiftDart_straightened`, `Reidemeister.loops_add_closedStrands`: the arcs and
  the closed strands of the straightened code.
* `Reidemeister.killList_nxt_pdPassage`: the successor after crossings are removed.
-/

namespace Reidemeister

open Diagram

namespace GaussCode

variable {n : ℕ}

/-- The dart opposite to an arrival dart is the departure dart of the same passage, and the
other way round. -/
theorem opposite_dart (G : GaussCode (Fin n)) (c : Fin n) (i : ZMod 4) :
    (G.inDart (dartPassage (c, i)) = (c, i) ∧ G.outDart (dartPassage (c, i)) = (c, i + 2)) ∨
      (G.outDart (dartPassage (c, i)) = (c, i) ∧ G.inDart (dartPassage (c, i)) = (c, i + 2)) := by
  cases h : G.dartOut (c, i)
  · refine Or.inl ⟨G.inDart_dartPassage _ h, ?_⟩
    refine Prod.ext rfl ?_
    show outSlot (G.sgn c) (slotUpper i) = i + 2
    rw [outSlot_add_two, inSlot_slotUpper _ _ h]
  · refine Or.inr ⟨G.outDart_dartPassage _ h, ?_⟩
    refine Prod.ext rfl ?_
    show inSlot (G.sgn c) (slotUpper i) = i + 2
    rw [inSlot_add_two, outSlot_slotUpper _ _ h]

/-- Cutting a pair of opposite darts out of the arcs skips their passage. -/
theorem detach_edge_opposite (G G' : GaussCode (Fin n)) (c : Fin n) (i : ZMod 4)
    (hs : G'.sgn = G.sgn) (hn : G'.nxt = skipPoint G.nxt (dartPassage (c, i))) :
    Diagram.detach G.edge (c, i) (c, i + 2) = G'.edge := by
  rcases G.opposite_dart c i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂]
    exact G.detach_edge_inDart_outDart G' _ hs hn
  · rw [← h₁, ← h₂]
    exact G.detach_edge_outDart_inDart G' _ hs hn

/-- An arc joins two opposite darts exactly when their passage is alone on its component. -/
theorem edge_eq_opposite_iff (G : GaussCode (Fin n)) (c : Fin n) (i : ZMod 4) :
    G.edge (c, i) = (c, i + 2) ↔ G.nxt (dartPassage (c, i)) = dartPassage (c, i) := by
  rcases G.opposite_dart c i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h := G.edge_inDart_eq_outDart_iff (dartPassage (c, i))
    rwa [h₁, h₂] at h
  · have h := G.edge_outDart_eq_inDart_iff (dartPassage (c, i))
    rwa [h₁, h₂] at h

/-- Pulling both strands straight at a crossing whose four darts are named from any one of them on
gives the arcs of the code without the crossing, and the strands that close up are the new
components without crossings. -/
theorem detach_detach_edge_shift (G : GaussCode (Fin n)) (x : Fin n) (s : ZMod 4) :
    Diagram.detach (Diagram.detach G.edge (x, s) (x, s + 2)) (x, s + 1) (x, s + 1 + 2) =
        (G.kill x).edge ∧
      G.loops + (if G.edge (x, s) = (x, s + 2) then 1 else 0) +
          (if Diagram.detach G.edge (x, s) (x, s + 2) (x, s + 1) = (x, s + 1 + 2) then 1 else 0) =
        (G.kill x).loops := by
  have hslot : ∀ t : ZMod 4, slotUpper (t + 1) = !slotUpper t := by decide
  set G₁ : GaussCode (Fin n) := { G with nxt := skipPoint G.nxt (dartPassage (x, s)) } with hG₁
  have h₁ : Diagram.detach G.edge (x, s) (x, s + 2) = G₁.edge :=
    G.detach_edge_opposite G₁ x s rfl rfl
  have hne : ((x, false) : Fin n × Bool) ≠ (x, true) := by simp
  have hp : dartPassage (x, s) = (x, slotUpper s) := rfl
  have hq : dartPassage (x, s + 1) = (x, !slotUpper s) := Prod.ext rfl (hslot s)
  have hskip : skipPoint G₁.nxt (dartPassage (x, s + 1)) = (G.kill x).nxt := by
    show skipTwo G.nxt (dartPassage (x, s)) (dartPassage (x, s + 1)) =
      skipTwo G.nxt (x, false) (x, true)
    rw [hp, hq]
    cases slotUpper s
    · rfl
    · exact skipTwo_comm _ hne.symm
  have hcount : (if G.nxt (dartPassage (x, s)) = dartPassage (x, s) then 1 else 0) +
        (if G₁.nxt (dartPassage (x, s + 1)) = dartPassage (x, s + 1) then (1 : ℕ) else 0) =
      (if G.nxt (x, false) = (x, false) then 1 else 0) +
        (if skipPoint G.nxt (x, false) (x, true) = (x, true) then 1 else 0) := by
    show _ + (if skipPoint G.nxt (dartPassage (x, s)) (dartPassage (x, s + 1)) = _ then 1 else 0)
      = _
    rw [hp, hq]
    cases slotUpper s
    · rfl
    · exact ite_add_ite_skipPoint_comm _ hne.symm
  refine ⟨?_, ?_⟩
  · rw [h₁]
    exact G₁.detach_edge_opposite (G.kill x) x (s + 1) rfl hskip.symm
  · rw [h₁]
    simp only [edge_eq_opposite_iff]
    rw [add_assoc, hcount, ← add_assoc]
    rfl

end GaussCode

/-- Cutting a pair out of a pairing commutes with an injective renaming of the points. -/
theorem detach_map {α β : Type*} [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : Function.Injective φ) {e : α → α} {e' : β → β} (he : ∀ d, e' (φ d) = φ (e d))
    (a b d : α) : Diagram.detach e' (φ a) (φ b) (φ d) = φ (Diagram.detach e a b d) := by
  unfold Diagram.detach
  rw [he, hφ.swap_apply, he, hφ.swap_apply]

/-- Relabelling the darts of a code as in the diagram of its Gauss code is injective. -/
theorem shiftDart_injective (P : PD) (o : P.Orientation) :
    Function.Injective (shiftDart P o) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have h₁' : c = c' := h₁
  subst h₁'
  exact Prod.ext rfl (add_right_cancel h₂)

/-- The arcs of a straightened oriented code are the arcs of the Gauss code with the crossings
removed. -/
theorem shiftDart_straightened (P : PD) (o : P.Orientation) (cs : List P.Crossing) (d : P.Dart) :
    ((gaussOfPD P o).killList cs).edge (shiftDart P o d) =
      shiftDart P o (P.straightened cs d) := by
  induction cs generalizing d with
  | nil => exact edge_shiftDart P o d
  | cons c cs ih =>
    rw [GaussCode.killList_cons,
      ← (((gaussOfPD P o).killList cs).detach_detach_edge_shift c (slotShift P o c)).1]
    have hinner : ∀ d, Diagram.detach ((gaussOfPD P o).killList cs).edge
        (shiftDart P o (c, 0)) (shiftDart P o (c, 2)) (shiftDart P o d) =
        shiftDart P o (Diagram.detach (P.straightened cs) (c, 0) (c, 2) d) :=
      fun d => detach_map (shiftDart_injective P o) ih _ _ d
    have h := detach_map (shiftDart_injective P o) hinner ((c, 1) : P.Dart) (c, 3) d
    simp only [shiftDart, zero_add] at h ⊢
    rw [show slotShift P o c + 2 = 2 + slotShift P o c by ring,
      show slotShift P o c + 1 + 2 = 3 + slotShift P o c by ring,
      show slotShift P o c + 1 = 1 + slotShift P o c by ring]
    exact h

/-- The strands that close up when the strands of an oriented code are pulled straight are the
components that lose all their crossings. -/
theorem loops_add_closedStrands (P : PD) (o : P.Orientation) (cs : List P.Crossing) :
    P.loops + P.closedStrands cs = ((gaussOfPD P o).killList cs).loops := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [GaussCode.killList_cons,
      ← (((gaussOfPD P o).killList cs).detach_detach_edge_shift c (slotShift P o c)).2, ← ih,
      show slotShift P o c + 2 = 2 + slotShift P o c by ring,
      show slotShift P o c + 1 + 2 = 3 + slotShift P o c by ring,
      show slotShift P o c + 1 = 1 + slotShift P o c by ring]
    have hinj := shiftDart_injective P o
    have h₀ := shiftDart_straightened P o cs (c, 0)
    have h₁ := detach_map hinj (shiftDart_straightened P o cs) ((c, 0) : P.Dart) (c, 2) (c, 1)
    have e₀ : shiftDart P o (c, 0) = (c, slotShift P o c) := Prod.ext rfl (zero_add _)
    have e₁ : shiftDart P o (c, 1) = (c, 1 + slotShift P o c) := rfl
    have e₂ : shiftDart P o (c, 2) = (c, 2 + slotShift P o c) := rfl
    have e₃ : shiftDart P o (c, 3) = (c, 3 + slotShift P o c) := rfl
    rw [e₀] at h₀
    rw [e₀, e₁, e₂] at h₁
    rw [h₀, h₁, ← e₂, ← e₃]
    simp only [hinj.eq_iff, PD.closedStrands]
    ring

/-- The successor in a straightened Gauss code is read along the straightened arc. -/
theorem killList_nxt_pdPassage (P : PD) (o : P.Orientation) (cs : List P.Crossing) (d : P.Dart)
    (hd : o.out d = true) :
    ((gaussOfPD P o).killList cs).nxt (pdPassage P d) = pdPassage P (P.straightened cs d) := by
  have hs : ((gaussOfPD P o).killList cs).outDart (pdPassage P d) = shiftDart P o d := by
    rw [shiftDart_eq, if_pos hd]
    simp only [GaussCode.outDart, GaussCode.killList_sgn]
  have h := congrArg GaussCode.dartPassage (shiftDart_straightened P o cs d)
  rw [← hs, GaussCode.edge_outDart, GaussCode.dartPassage_inDart, dartPassage_shiftDart] at h
  exact h

end Reidemeister
