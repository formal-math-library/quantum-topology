import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CircleRetraction
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.SplicedLink
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.InsertKink
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.TwoEdgeCut

/-!
# A kink that cuts one piece off a diagram

A positive kink on an edge of a diagram is a first move. The edges next to it cut the piece of that
edge off the loop and the other pieces and circles. So the link is a connected sum of the link of
the piece and that of the rest together with a small circle.

## Main results

* `Canon.LinkDiagram.exists_isConnectedSum_of_not_isConnected`
-/

noncomputable section

namespace Canon.LinkDiagram

open UnorientedDiagram

variable (E : LinkDiagram) (x₀ : Fin E.numCrossings × Fin 4)

/-- The turn of the new crossing that makes the directions of the strand agree. -/
def kinkTurn (i : Fin (E.numCrossings + 1)) : Fin 4 := if i = Fin.last _ then 2 else 0

/-- The code with a kink on the edge at `x₀`, turned for a strand that leaves by `x₀`. -/
def kinkedCode : UnorientedDiagram := (E.toUnorientedDiagram.insertKink x₀).rotate E.kinkTurn

/-- The edges of the code with the kink. -/
def kinkedEdge (x : Fin (E.numCrossings + 1) × Fin 4) : Fin (E.numCrossings + 1) × Fin 4 :=
  let y := E.toUnorientedDiagram.kinkEdge x₀ (x.1, x.2 + E.kinkTurn x.1)
  (y.1, y.2 - E.kinkTurn y.1)

/-- An old slot keeps its edge, except for the two ends of the edge at `x₀`. -/
theorem kinkedEdge_old (y : Fin E.numCrossings × Fin 4) :
    E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot y) =
      if y = x₀ then (Fin.last _, 0) else if y = E.edge x₀ then (Fin.last _, 1)
      else E.toUnorientedDiagram.oldSlot (E.edge y) := by
  dsimp only [kinkedEdge]
  rw [show ((E.toUnorientedDiagram.oldSlot y).1, (E.toUnorientedDiagram.oldSlot y).2 +
      E.kinkTurn (E.toUnorientedDiagram.oldSlot y).1) = E.toUnorientedDiagram.oldSlot y by
    simp [oldSlot, kinkTurn], kinkEdge_old]
  split_ifs <;> simp [oldSlot, kinkTurn]

/-- The edges at the new crossing. -/
theorem kinkedEdge_last (r : Fin 4) :
    E.kinkedEdge x₀ (Fin.last _, r) = ![E.toUnorientedDiagram.oldSlot x₀,
      E.toUnorientedDiagram.oldSlot (E.edge x₀), (Fin.last _, 3), (Fin.last _, 2)] r := by
  dsimp only [kinkedEdge]
  rw [show E.kinkTurn (Fin.last _) = 2 from if_pos rfl, kinkEdge_last]
  fin_cases r <;> simp [oldSlot, kinkTurn]
  decide

/-- The signs, the kink positive. -/
def kinkedSign (i : Fin (E.numCrossings + 1)) : Bool := Fin.lastCases true E.isPositive i

variable {E x₀}

/-- The diagram with the kink. -/
@[reducible] def kinked (h : E.isOutgoing x₀ = true) : LinkDiagram where
  numCrossings := E.numCrossings + 1
  numFreeCircles := E.numFreeCircles
  edge := (E.kinkedCode x₀).edge
  edge_edge := (E.kinkedCode x₀).edge_edge
  edge_ne := (E.kinkedCode x₀).edge_ne
  isPositive := E.kinkedSign
  edge_outgoing := by
    let O : Fin (E.numCrossings + 1) × Fin 4 → Bool := fun x =>
      ![false, E.kinkedSign x.1, true, !E.kinkedSign x.1] x.2
    intro (x : Fin (E.numCrossings + 1) × Fin 4)
    show O (E.kinkedEdge x₀ x) = !O x
    have hold : ∀ y, O (E.toUnorientedDiagram.oldSlot y) = E.isOutgoing y := fun y => by
      simp [O, kinkedSign, oldSlot, isOutgoing]
    have hlast : ∀ r, O (Fin.last _, r) = ![false, true, true, false] r := fun r => by
      simp [O, kinkedSign]
    have hy : E.isOutgoing (E.edge x₀) = false := by rw [isOutgoing_edge, h]; rfl
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last =>
      rw [kinkedEdge_last, hlast]
      fin_cases v <;> simp [hold, hlast, h, hy]
    | cast j =>
      show O (E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (j, v))) =
        !O (E.toUnorientedDiagram.oldSlot (j, v))
      rw [kinkedEdge_old, hold]
      split_ifs with h₁ h₂
      · rw [h₁, hlast, h]; rfl
      · rw [h₂, hlast, hy]; rfl
      · rw [hold]; exact E.edge_outgoing (j, v)

/-- The slots at the kink lie on the edge. -/
theorem kinked_rel :
    let R : Setoid (Fin (E.numCrossings + 1) × Fin 4) :=
      (E.kinkedCode x₀).throughSetoid {Fin.last _}
    (∀ y, R (E.toUnorientedDiagram.oldSlot y) (E.toUnorientedDiagram.oldSlot (E.edge y))) ∧
      ∀ v, R (E.toUnorientedDiagram.oldSlot x₀) (Fin.last _, v) := by
  intro R
  have eX : ∀ x : Fin (E.numCrossings + 1) × Fin 4, R x (E.kinkedEdge x₀ x) :=
    fun x => .rel _ _ (Or.inl rfl)
  have gX : ∀ v : Fin 4, R (Fin.last _, v) (Fin.last _, v + 2) := fun v =>
    .rel _ _ (Or.inr (if_pos (α := Fin (E.numCrossings + 1) × Fin 4)
      (Finset.mem_singleton_self _)))
  have a0 : R (E.toUnorientedDiagram.oldSlot x₀) (Fin.last _, 0) := by
    have := eX (E.toUnorientedDiagram.oldSlot x₀)
    rwa [kinkedEdge_old, if_pos rfl] at this
  have a2 : R (E.toUnorientedDiagram.oldSlot x₀) (Fin.last _, 2) := R.trans' a0 (gX 0)
  have a3 : R (E.toUnorientedDiagram.oldSlot x₀) (Fin.last _, 3) := by
    have := eX (Fin.last _, 2)
    rw [kinkedEdge_last] at this
    exact R.trans' a2 this
  have a1 : R (E.toUnorientedDiagram.oldSlot x₀) (Fin.last _, 1) := R.trans' a3 (gX 3)
  have join : R (E.toUnorientedDiagram.oldSlot x₀)
      (E.toUnorientedDiagram.oldSlot (E.edge x₀)) := by
    have := eX (Fin.last _, 1)
    rw [kinkedEdge_last] at this
    exact R.trans' a1 this
  refine ⟨fun y => ?_, fun v => ?_⟩
  · have := eX (E.toUnorientedDiagram.oldSlot y)
    rw [kinkedEdge_old] at this
    split_ifs at this with h₁ h₂
    · rw [h₁]; exact join
    · rw [h₂, E.edge_edge]; exact R.symm' join
    · exact this
  · fin_cases v
    exacts [a0, a1, a2, a3]

/-- Erasing the kink gives the diagram back. -/
theorem kinkedCode_isErasure :
    (E.kinkedCode x₀).IsErasure {Fin.last _} E.toUnorientedDiagram Fin.castSucc := by
  set X := E.kinkedCode x₀
  obtain ⟨hedge, hlast⟩ := kinked_rel (E := E) (x₀ := x₀)
  refine ⟨Fin.castSucc_injective _, fun (i : Fin (E.numCrossings + 1)) => ?_,
    fun y => (mem_closureUnder_passThrough_iff (D := X) _ _).2 (hedge y), ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      exact iff_of_false (fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj)
        (fun h => h (Finset.mem_singleton_self _))
    | cast j =>
      exact iff_of_true ⟨j, rfl⟩ fun h => Fin.castSucc_ne_last j (Finset.mem_singleton.1 h)
  show E.numComponents = X.numComponents
  unfold UnorientedDiagram.numComponents
  rw [show X.numFreeCircles = E.numFreeCircles from rfl]
  congr 1
  have hle : X.throughSetoid {Fin.last _} ≤ generatedSetoid X.edge X.opposite := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · unfold passThrough
      split_ifs
      exacts [.rel _ _ (Or.inr rfl), .refl _]
  let back : Fin (E.numCrossings + 1) × Fin 4 → Fin E.numCrossings × Fin 4 := fun x =>
    Fin.lastCases x₀ (fun i => (i, x.2)) x.1
  have back_old : ∀ y, back (E.toUnorientedDiagram.oldSlot y) = y := fun y => by
    simp [back, oldSlot]
  have back_last : ∀ v, back (Fin.last _, v) = x₀ := fun v => by simp [back]
  refine (numClassesUnder_eq_of_retraction X.edge.injective X.opposite_involutive.injective
    E.edge.injective E.toUnorientedDiagram.opposite_involutive.injective
    E.toUnorientedDiagram.oldSlot back ?_ ?_ (fun y => hle (hedge y)) (fun y => ?_) (fun y => ?_)
    ?_).symm
  · intro (x : Fin (E.numCrossings + 1) × Fin 4)
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last =>
      show generatedSetoid E.edge E.opposite _ (back (E.kinkedEdge x₀ (Fin.last _, v)))
      rw [kinkedEdge_last, back_last]
      fin_cases v <;> simp [back_last, back_old]
      all_goals
        first
          | exact .refl _
          | exact .rel _ _ (Or.inl rfl)
    | cast j =>
      show generatedSetoid E.edge E.opposite (back (E.toUnorientedDiagram.oldSlot (j, v)))
        (back (E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (j, v))))
      rw [kinkedEdge_old, back_old]
      split_ifs with h₁ h₂
      · rw [h₁, back_last]
      · rw [h₂, back_last]; exact .symm _ _ (.rel _ _ (Or.inl rfl))
      · rw [back_old]; exact .rel _ _ (Or.inl rfl)
  · intro (x : Fin (E.numCrossings + 1) × Fin 4)
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last =>
      show generatedSetoid E.edge E.opposite (back (Fin.last _, v)) (back (Fin.last _, v + 2))
      rw [back_last, back_last]
    | cast j =>
      show generatedSetoid E.edge E.opposite (back (E.toUnorientedDiagram.oldSlot (j, v)))
        (back (E.toUnorientedDiagram.oldSlot (j, v + 2)))
      rw [back_old, back_old]
      exact .rel _ _ (Or.inr rfl)
  · exact .rel _ _ (Or.inr rfl)
  · rw [back_old]
  · intro (x : Fin (E.numCrossings + 1) × Fin 4)
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last => rw [back_last]; exact hle (hlast v)
    | cast j =>
      show generatedSetoid X.edge X.opposite
        (E.toUnorientedDiagram.oldSlot (back (E.toUnorientedDiagram.oldSlot (j, v))))
        (E.toUnorientedDiagram.oldSlot (j, v))
      rw [back_old]
      exact .refl _

/-- A link drawn by a diagram is drawn by it with a kink. -/
theorem kinked_represents (hp : E.IsPlanar) (h : E.isOutgoing x₀ = true) {L : Link}
    (hL : E.Represents L) : (kinked h).Represents L := by
  have hpX : (kinked h).IsPlanar := (UnorientedDiagram.IsPlanar.insertKink hp x₀).rotate _
  obtain ⟨M, hM⟩ := LinkDiagram.IsPlanar.exists_represents hpX
  have hk : (E.kinkedCode x₀).IsKink (Fin.last _) 2 := kinkedEdge_last E x₀ 2
  have hone : (kinked h).IsReidemeisterOne E :=
    ⟨Fin.last _, 2, Fin.castSucc, hk, kinkedCode_isErasure, fun x => by
      simp [kinkedSign]⟩
  have := ReidemeisterEquiv.isIsotopic_of_represents
    (.rel _ _ (Or.inr ⟨kinked h, E, ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩,
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩,
      hpX, hp, Or.inl (Or.inl hone)⟩)) hM hL
  obtain ⟨N, hN, hN'⟩ := hM
  exact ⟨N, this.symm.trans hN, hN'⟩

open Classical in
/-- The side of the piece of `x₀`. -/
def pieceSide (E : LinkDiagram) (x₀ : Fin E.numCrossings × Fin 4)
    (i : Fin (E.numCrossings + 1)) : Bool :=
  Fin.lastCases false (fun c => decide (generatedSetoid E.edge E.turn x₀ (c, 0))) i

/-- A piece contains all slots of each of its crossings. -/
theorem generatedSetoid_turn_fst (x : Fin E.numCrossings × Fin 4) :
    generatedSetoid E.edge E.turn (x.1, 0) x := by
  have key : ∀ c (t : Fin 4), generatedSetoid E.edge E.turn (c, t) (c, t + 1) := fun c t =>
    .rel _ _ (Or.inr rfl)
  obtain ⟨c, s⟩ := x
  fin_cases s
  · exact .refl _
  · exact key c 0
  · exact Setoid.trans' _ (key c 0) (key c 1)
  · exact Setoid.trans' _ (Setoid.trans' _ (key c 0) (key c 1)) (key c 2)

/-- An old slot is on the side exactly when it is in the piece. -/
theorem pieceSide_oldSlot (y : Fin E.numCrossings × Fin 4) :
    E.pieceSide x₀ (E.toUnorientedDiagram.oldSlot y).1 = true ↔
      generatedSetoid E.edge E.turn x₀ y := by
  simp only [pieceSide, oldSlot, Fin.lastCases_castSucc, decide_eq_true_eq]
  exact ⟨fun h => Setoid.trans' _ h (generatedSetoid_turn_fst y),
    fun h => Setoid.trans' _ h (Setoid.symm' _ (generatedSetoid_turn_fst y))⟩

/-- The new crossing is off the side. -/
theorem pieceSide_last : E.pieceSide x₀ (Fin.last _) = false := by
  simp [pieceSide]

/-- The two edges next to the kink cut off the piece. -/
def kinkCut (h : E.isOutgoing x₀ = true) : (kinked h).TwoEdgeCut where
  side := E.pieceSide x₀
  a := E.toUnorientedDiagram.oldSlot x₀
  b := E.toUnorientedDiagram.oldSlot (E.edge x₀)
  side_a := (pieceSide_oldSlot x₀).2 (Setoid.refl' _ _)
  side_b := (pieceSide_oldSlot _).2 (.rel _ _ (Or.inl rfl))
  ne e := E.edge_ne x₀ (by
    have e' : E.toUnorientedDiagram.oldSlot (E.edge x₀) = E.toUnorientedDiagram.oldSlot x₀ := e
    simp only [oldSlot, Prod.mk.injEq, Fin.castSucc_inj] at e'
    exact Prod.ext e'.1 e'.2)
  side_edge := by
    intro (z : Fin (E.numCrossings + 1) × Fin 4)
    show E.pieceSide x₀ (E.kinkedEdge x₀ z).1 ≠ E.pieceSide x₀ z.1 ↔
      z = E.toUnorientedDiagram.oldSlot x₀ ∨
      z = E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot x₀) ∨
      z = E.toUnorientedDiagram.oldSlot (E.edge x₀) ∨
      z = E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (E.edge x₀))
    have hx : E.pieceSide x₀ (E.toUnorientedDiagram.oldSlot x₀).1 = true :=
      (pieceSide_oldSlot x₀).2 (Setoid.refl' _ _)
    have hy : E.pieceSide x₀ (E.toUnorientedDiagram.oldSlot (E.edge x₀)).1 = true :=
      (pieceSide_oldSlot _).2 (.rel _ _ (Or.inl rfl))
    have hl := pieceSide_last (E := E) (x₀ := x₀)
    have inj : Function.Injective E.toUnorientedDiagram.oldSlot := fun u v e => by
      simpa [oldSlot, Prod.ext_iff] using e
    have hne : ∀ u r, (E.toUnorientedDiagram.oldSlot u) ≠ (Fin.last _, r) := fun u r e =>
      Fin.castSucc_ne_last _ (congrArg Prod.fst e)
    simp only [kinkedEdge_old, if_pos, if_neg (E.edge_ne x₀)]
    obtain ⟨i, v⟩ := z
    induction i using Fin.lastCases with
    | last =>
      rw [kinkedEdge_last]
      fin_cases v <;> simp [hx, hy, hl, (hne _ _).symm]
    | cast j =>
      show E.pieceSide x₀ (E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (j, v))).1 ≠
        E.pieceSide x₀ (E.toUnorientedDiagram.oldSlot (j, v)).1 ↔
        E.toUnorientedDiagram.oldSlot (j, v) = _ ∨ E.toUnorientedDiagram.oldSlot (j, v) = _ ∨
        E.toUnorientedDiagram.oldSlot (j, v) = _ ∨ E.toUnorientedDiagram.oldSlot (j, v) = _
      simp only [kinkedEdge_old, inj.eq_iff, hne, false_or, or_false]
      by_cases h₁ : (j, v) = x₀
      · simp [h₁, hx, hl]
      by_cases h₂ : (j, v) = E.edge x₀
      · simp [h₂, hy, hl, E.edge_ne]
      simp only [h₁, h₂, if_false, or_self, iff_false, ne_eq, not_not]
      rw [Bool.eq_iff_iff, pieceSide_oldSlot, pieceSide_oldSlot]
      exact ⟨fun t => Setoid.trans' _ t (.symm _ _ (.rel _ _ (Or.inl rfl))),
        fun t => Setoid.trans' _ t (.rel _ _ (Or.inl rfl))⟩
  face_a := by
    have e₁ : E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot x₀) = (Fin.last _, 0) := by
      rw [kinkedEdge_old, if_pos rfl]
    refine Setoid.trans' _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inl ?_))
    show (kinked h).turn (E.kinkedEdge x₀
      ((E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot x₀)).1,
        (E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot x₀)).2 + 1)) = _
    rw [e₁, kinkedEdge_last]
    rfl
  face_b := by
    have e₁ : E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (E.edge x₀)) = (Fin.last _, 1) := by
      rw [kinkedEdge_old, if_neg (E.edge_ne x₀), if_pos rfl]
    have f : ∀ u v, (kinked h).turn (E.kinkedEdge x₀ u) = v → (kinked h).faceSetoid u v :=
      fun u v e => .rel _ _ (Or.inl e)
    refine Setoid.trans' _ (f _ (Fin.last _, 2) (by rw [e₁]; rfl)) (Setoid.trans' _
      (f _ (Fin.last _, 0) (by rw [kinkedEdge_last]; simp [UnorientedDiagram.turn]))
      (f _ _ (by rw [kinkedEdge_last]; rfl)))

/-- A slot of the piece cut off is an old slot, with the old edge. -/
theorem exists_oldSlot_kinkCut (h : E.isOutgoing x₀ = true)
    (y : Fin (kinkCut h).part.numCrossings × Fin 4) :
    ∃ w, (kinkCut h).slot y = E.toUnorientedDiagram.oldSlot w ∧
      generatedSetoid E.edge E.turn x₀ w ∧
      (kinkCut h).slot ((kinkCut h).part.edge y) = E.toUnorientedDiagram.oldSlot (E.edge w) := by
  have hs : E.pieceSide x₀ ((kinkCut h).slot y).1 = true := (kinkCut h).side_slot y
  rw [TwoEdgeCut.slot_edge]
  generalize (kinkCut h).slot y = z at hs ⊢
  obtain ⟨i, v⟩ := z
  revert hs
  refine Fin.lastCases (fun hs => ?_) (fun j hs => ?_) (i : Fin (E.numCrossings + 1))
  · simp [pieceSide_last] at hs
  refine ⟨(j, v), rfl, (pieceSide_oldSlot (j, v)).1 hs, ?_⟩
  show (kinkCut h).closed (E.toUnorientedDiagram.oldSlot (j, v)) = _
  by_cases h₁ : (j, v) = x₀
  · rw [h₁]
    exact (kinkCut h).closed_a
  by_cases h₂ : (j, v) = E.edge x₀
  · rw [h₂, E.edge_edge]
    exact (kinkCut h).closed_b
  have inj : ∀ {u u'}, E.toUnorientedDiagram.oldSlot u = E.toUnorientedDiagram.oldSlot u' →
      u = u' := fun e => by simpa [oldSlot, Prod.ext_iff] using e
  rw [TwoEdgeCut.closed_of_ne _ (fun e => h₁ (inj e)) (fun e => h₂ (inj e))]
  show E.kinkedEdge x₀ _ = _
  rw [kinkedEdge_old, if_neg h₁, if_neg h₂]

/-- The piece cut off an alternating diagram is alternating. -/
theorem isAlternating_kinkCut_part (h : E.isOutgoing x₀ = true) (halt : E.IsAlternating) :
    (kinkCut h).part.IsAlternating := by
  intro y
  obtain ⟨w, e₁, -, e₂⟩ := exists_oldSlot_kinkCut h y
  have a : ((kinkCut h).part.edge y).2 = (E.edge w).2 :=
    congrArg Prod.snd e₂
  have b : y.2 = w.2 := congrArg Prod.snd e₁
  rw [a, b]
  exact halt w

/-- The piece cut off a reduced diagram is reduced. -/
theorem isReduced_kinkCut_part (h : E.isOutgoing x₀ = true) (hred : E.IsReduced) :
    (kinkCut h).part.IsReduced := by
  refine UnorientedDiagram.isReduced_of_rel fun c x y => ?_
  obtain ⟨w, e₁, hw, -⟩ := exists_oldSlot_kinkCut h x
  obtain ⟨w', e₁', hw', -⟩ := exists_oldSlot_kinkCut h y
  obtain ⟨u, eu, -, -⟩ := exists_oldSlot_kinkCut h (c, 0)
  set X := E.kinkedCode x₀
  refine (kinkCut h).rel_part (g := X.turnExcept u.1.castSucc) (fun z => ?_) (fun z => ?_) ?_
  · by_cases hz : z.1 = u.1.castSucc
    · exact congrArg Prod.fst
        (if_pos (α := Fin (E.numCrossings + 1) × Fin 4) hz : X.turnExcept u.1.castSucc z = _)
    · exact (congrArg Prod.fst
        (if_neg (α := Fin (E.numCrossings + 1) × Fin 4) hz :
          X.turnExcept u.1.castSucc z = X.turn z)).trans rfl
  · have ec : ((kinkCut h).numbering c).1 = u.1.castSucc := congrArg Prod.fst eu
    rw [← ec]
    by_cases hz : z.1 = c
    · simp only [UnorientedDiagram.turnExcept, hz, TwoEdgeCut.slot, if_true]
      exact (if_pos (by rw [hz])).symm
    · simp only [UnorientedDiagram.turnExcept, hz, TwoEdgeCut.slot, UnorientedDiagram.turn,
        if_false]
      exact (if_neg fun e => hz ((kinkCut h).numbering.injective (Subtype.ext e))).symm
  rw [e₁, e₁']
  let R : Setoid (Fin (E.numCrossings + 1) × Fin 4) :=
    generatedSetoid X.edge (X.turnExcept u.1.castSucc)
  have eX : ∀ x : Fin (E.numCrossings + 1) × Fin 4, R x (E.kinkedEdge x₀ x) :=
    fun x => .rel _ _ (Or.inl rfl)
  refine generatedSetoid_map E.toUnorientedDiagram.oldSlot (fun z => ?_) (fun z => ?_)
    (UnorientedDiagram.IsReduced.rel hred u.1 (Setoid.trans' _ (Setoid.symm' _ hw) hw'))
  · have join : R (E.toUnorientedDiagram.oldSlot x₀)
        (E.toUnorientedDiagram.oldSlot (E.edge x₀)) := by
      have a := eX (E.toUnorientedDiagram.oldSlot x₀)
      rw [kinkedEdge_old, if_pos rfl] at a
      have b : R (Fin.last _, 0) (Fin.last _, 1) :=
        .rel _ _ (Or.inr (if_neg (α := Fin (E.numCrossings + 1) × Fin 4)
          (Fin.castSucc_ne_last u.1).symm))
      have c := eX (Fin.last _, 1)
      rw [kinkedEdge_last] at c
      exact R.trans' (R.trans' a b) c
    have := eX (E.toUnorientedDiagram.oldSlot z)
    rw [kinkedEdge_old] at this
    split_ifs at this with h₁ h₂
    · rw [h₁]; exact join
    · rw [h₂, E.edge_edge]; exact R.symm' join
    · exact this
  · refine .rel _ _ (Or.inr ?_)
    unfold UnorientedDiagram.turnExcept
    by_cases hz : z.1 = u.1
    · rw [if_pos hz]
      exact if_pos (congrArg Fin.castSucc hz)
    · rw [if_neg hz]
      exact if_neg fun e => hz (Fin.castSucc_injective _ e)

/-- The rest of a diagram that has another piece or a free circle, with the loop, is no knot
diagram. -/
theorem not_isKnotDiagram_kinkCut_other (h : E.isOutgoing x₀ = true) (hc : ¬ E.IsConnected) :
    ¬ ({ (kinkCut h).other.part with numFreeCircles := E.numFreeCircles } :
      LinkDiagram).IsKnotDiagram := by
  set C := (kinkCut h).other
  intro hK
  have hK' : numClassesUnder C.part.edge C.part.opposite + E.numFreeCircles = 1 := hK
  rw [numClassesUnder_eq_card_quotient C.part.edge.injective
    C.part.toUnorientedDiagram.opposite_involutive.injective] at hK'
  let k : Fin C.part.numCrossings × Fin 4 := C.back (Fin.last _, 0) (by
    show (!E.pieceSide x₀ (Fin.last _)) = true
    rw [pieceSide_last]; rfl)
  have hpos : 0 < Nat.card (Quotient (generatedSetoid C.part.edge C.part.opposite)) := by
    have : Nonempty (Quotient (generatedSetoid C.part.edge C.part.opposite)) :=
      ⟨Quotient.mk _ k⟩
    exact Nat.card_pos
  have hfree : E.numFreeCircles = 0 := by omega
  have hone : Subsingleton (Quotient (generatedSetoid C.part.edge C.part.opposite)) :=
    Finite.card_le_one_iff_subsingleton.1 (by omega)
  have e₁ : C.a = ((Fin.last _, 0) : Fin (E.numCrossings + 1) × Fin 4) :=
    (kinkedEdge_old E x₀ x₀).trans (if_pos rfl)
  have e₂ : C.b = ((Fin.last _, 1) : Fin (E.numCrossings + 1) × Fin 4) :=
    (kinkedEdge_old E x₀ _).trans ((if_neg (E.edge_ne x₀)).trans (if_pos rfl))
  -- the slots of the loop form a class
  let S : Setoid (Fin C.part.numCrossings × Fin 4) :=
    Setoid.ker fun y => decide ((C.slot y).1 = Fin.last E.numCrossings)
  have hS : generatedSetoid C.part.edge C.part.opposite ≤ S := by
    refine Setoid.eqvGen_le ?_
    rintro y _ (rfl | rfl)
    · show decide ((C.slot y).1 = Fin.last E.numCrossings) =
        decide ((C.slot (C.part.edge y)).1 = Fin.last E.numCrossings)
      rw [TwoEdgeCut.slot_edge]
      have hs : E.pieceSide x₀ (C.slot y).1 = false := by
        have t : (!E.pieceSide x₀ (C.slot y).1) = true := C.side_slot y
        exact Bool.not_eq_true' _ ▸ t
      generalize C.slot y = z at hs ⊢
      obtain ⟨i, v⟩ := z
      revert hs
      refine Fin.lastCases (fun hs => ?_) (fun j hs => ?_) (i : Fin (E.numCrossings + 1))
      · have : (C.closed (Fin.last E.numCrossings, v)).1 = Fin.last E.numCrossings := by
          fin_cases v
          · show (C.closed ((Fin.last _, 0) : Fin (E.numCrossings + 1) × Fin 4)).1 = _
            rw [← e₁, C.closed_a, e₂]
          · show (C.closed ((Fin.last _, 1) : Fin (E.numCrossings + 1) × Fin 4)).1 = _
            rw [← e₂, C.closed_b, e₁]
          all_goals
            rw [C.closed_of_ne (by simp [e₁]) (by simp [e₂])]
            exact congrArg Prod.fst (kinkedEdge_last E x₀ _)
        simp [this]
      · have hne : ¬ generatedSetoid E.edge E.turn x₀ (j, v) := fun t =>
          absurd (((pieceSide_oldSlot (j, v)).2 t).symm.trans hs) Bool.noConfusion
        have h₁ : (j, v) ≠ x₀ := fun e => hne (e ▸ Setoid.refl' _ _)
        have h₂ : (j, v) ≠ E.edge x₀ := fun e => hne (e ▸ .rel _ _ (Or.inl rfl))
        have e : E.kinkedEdge x₀ (E.toUnorientedDiagram.oldSlot (j, v)) =
            E.toUnorientedDiagram.oldSlot (E.edge (j, v)) := by
          rw [kinkedEdge_old, if_neg h₁, if_neg h₂]
        have e' : C.closed (E.toUnorientedDiagram.oldSlot (j, v)) =
            E.toUnorientedDiagram.oldSlot (E.edge (j, v)) := by
          refine (C.closed_of_ne (fun u => ?_) fun u => ?_).trans e <;>
          · have : (E.toUnorientedDiagram.oldSlot (j, v)).1 = Fin.last _ := by
              rw [u]
              simp [e₁, e₂]
            exact Fin.castSucc_ne_last j this
        show decide (j.castSucc = Fin.last E.numCrossings) =
          decide ((C.closed (E.toUnorientedDiagram.oldSlot (j, v))).1 = Fin.last _)
        rw [e']
        simp [oldSlot, Fin.castSucc_ne_last]
    · rfl
  -- so every crossing is in the piece
  refine hc ?_
  show numClassesUnder E.edge E.turn + E.numFreeCircles = 1
  rw [hfree, add_zero, numClassesUnder_eq_card_quotient E.edge.injective
    E.toUnorientedDiagram.turn_injective]
  have all : ∀ x, generatedSetoid E.edge E.turn x₀ x := by
    intro x
    by_contra hn
    have hs : C.side (E.toUnorientedDiagram.oldSlot x).1 = true := by
      show (!E.pieceSide x₀ (E.toUnorientedDiagram.oldSlot x).1) = true
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 fun t => hn ((pieceSide_oldSlot x).1 t)
    have := hS (Quotient.exact (Subsingleton.elim (Quotient.mk _ k)
      (Quotient.mk _ (C.back _ hs))))
    simp only [S, Setoid.ker_def, k, TwoEdgeCut.slot_back] at this
    simp [oldSlot, Fin.castSucc_ne_last] at this
  have : Subsingleton (Quotient (generatedSetoid E.edge E.turn)) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun x y =>
      Quotient.sound (Setoid.trans' _ (Setoid.symm' _ (all x)) (all y))⟩
  have : Nonempty (Quotient (generatedSetoid E.edge E.turn)) := ⟨Quotient.mk _ x₀⟩
  exact le_antisymm (Finite.card_le_one_iff_subsingleton.2 ‹_›) Nat.card_pos

/-- The link of a reduced alternating diagram with a crossing and more than one piece is a
connected sum of the link of such a diagram and a link of several components. -/
theorem exists_isConnectedSum_of_not_isConnected (hp : E.IsPlanar) (halt : E.IsAlternating)
    (hred : E.IsReduced) (hn : 0 < E.numCrossings) (hc : ¬ E.IsConnected) {L : Link}
    (hL : E.Represents L) :
    ∃ (D₁ : LinkDiagram) (L₁ L₂ : Link), D₁.IsPlanar ∧ D₁.IsAlternating ∧ D₁.IsReduced ∧
      0 < D₁.numCrossings ∧ D₁.Represents L₁ ∧ L₁.IsConnectedSum L₂ L ∧
      L₂.numComponents ≠ 1 := by
  let x₀ : Fin E.numCrossings × Fin 4 := (⟨0, hn⟩, 2)
  have h : E.isOutgoing x₀ = true := rfl
  set C := kinkCut h
  have hpX : (kinked h).IsPlanar := (UnorientedDiagram.IsPlanar.insertKink hp x₀).rotate _
  let D₂ : LinkDiagram := { C.other.part with numFreeCircles := E.numFreeCircles }
  have hv := C.isSpliceVia
  obtain ⟨L₁, L₂, h₁, h₂, hsum⟩ := IsSpliceVia.exists_isConnectedSum (D₂ := D₂)
    (e := C.crossingEquiv) (x₁ := C.back C.a C.side_a)
    (x₂ := C.other.back C.other.b C.other.side_b)
    ⟨hv.isPositive₁, hv.isPositive₂, hv.edge₁, hv.edge₂, hv.edge_of_ne₁, hv.edge_of_ne₂⟩
    (C.isPlanar_part hpX) (C.other.isPlanar_part hpX) rfl rfl (kinked_represents hp h hL)
  refine ⟨C.part, L₁, L₂, C.isPlanar_part hpX, isAlternating_kinkCut_part h halt,
    isReduced_kinkCut_part h hred, C.part_numCrossings_pos, h₁, hsum, fun e => ?_⟩
  exact not_isKnotDiagram_kinkCut_other h hc (h₂.numComponents_eq.trans e)

end Canon.LinkDiagram
