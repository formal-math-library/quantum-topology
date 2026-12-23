import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CircleRetraction
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.InsertKink
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# A curl whose slot is odd, paired with one whose slot is even

A kink at `(c, s)` with `s` odd gets a second curl `d` on its loop, so that `c` and `d` bound a
removable bigon and `d` alone is a kink with even slot. So the diagram with both curls goes to the
diagram without either by a second move and to the one with the first alone by a first move.

## Main results

* `Canon.LinkDiagram.exists_curlPair`
-/

noncomputable section

namespace Canon.LinkDiagram

open UnorientedDiagram

variable (E : LinkDiagram) (c : Fin E.numCrossings) (s : Fin 4)

/-- The turn of the new curl that makes the directions of the strand agree. -/
def curlTurn (i : Fin (E.numCrossings + 1)) : Fin 4 :=
  if i = Fin.last _ then (if E.isOutgoing (c, s) then 0 else 2) else 0

/-- The code with a second curl on the loop at `(c, s)`. -/
def curlPairCode : UnorientedDiagram :=
  (E.toUnorientedDiagram.insertKink (c, s + 1)).rotate (E.curlTurn c s)

variable {E c s}

theorem curlTurn_old (i : Fin E.numCrossings) : E.curlTurn c s i.castSucc = 0 :=
  if_neg (Fin.castSucc_ne_last i)

theorem curlTurn_last_even : (E.curlTurn c s (Fin.last _) : ℕ) % 2 = 0 := by
  unfold curlTurn
  rw [if_pos rfl]
  split_ifs <;> rfl

/-- The edges of the code with both curls, in the slots before turning. -/
def curlPairEdge (E : LinkDiagram) (c : Fin E.numCrossings) (s : Fin 4)
    (x : Fin (E.numCrossings + 1) × Fin 4) : Fin (E.numCrossings + 1) × Fin 4 :=
  let y := E.toUnorientedDiagram.kinkEdge (c, s + 1) (x.1, x.2 + E.curlTurn c s x.1)
  (y.1, y.2 - E.curlTurn c s y.1)

/-- An old slot keeps its edge, except for the two ends of the loop. -/
theorem curlPairEdge_old (hk : E.IsKink c s) (y : Fin E.numCrossings × Fin 4) :
    E.curlPairEdge c s (E.toUnorientedDiagram.oldSlot y) =
      if y = (c, s + 1) then (Fin.last _, 2 - E.curlTurn c s (Fin.last _))
      else if y = (c, s) then (Fin.last _, 3 - E.curlTurn c s (Fin.last _))
      else E.toUnorientedDiagram.oldSlot (E.edge y) := by
  have hx : E.edge (c, s + 1) = (c, s) := by rw [← hk, E.edge_edge]
  dsimp only [curlPairEdge]
  rw [show ((E.toUnorientedDiagram.oldSlot y).1, (E.toUnorientedDiagram.oldSlot y).2 +
      E.curlTurn c s (E.toUnorientedDiagram.oldSlot y).1) = E.toUnorientedDiagram.oldSlot y by
    simp [oldSlot, curlTurn_old], kinkEdge_old, hx]
  split_ifs <;> simp [oldSlot, curlTurn_old]

/-- The edges at the new curl. -/
theorem curlPairEdge_last (hk : E.IsKink c s) (r : Fin 4) :
    E.curlPairEdge c s (Fin.last _, r - E.curlTurn c s (Fin.last _)) =
      ![(Fin.last _, 1 - E.curlTurn c s (Fin.last _)),
        (Fin.last _, 0 - E.curlTurn c s (Fin.last _)),
        E.toUnorientedDiagram.oldSlot (c, s + 1), E.toUnorientedDiagram.oldSlot (c, s)] r := by
  have hx : E.edge (c, s + 1) = (c, s) := by rw [← hk, E.edge_edge]
  dsimp only [curlPairEdge]
  rw [sub_add_cancel, kinkEdge_last, hx]
  fin_cases r <;> simp [oldSlot, curlTurn_old]

/-- The slots at the second curl and their pullbacks to the loop. -/
theorem curlPair_rel (hk : E.IsKink c s) :
    let X := E.curlPairCode c s
    let R : Setoid (Fin (E.numCrossings + 1) × Fin 4) := X.throughSetoid {Fin.last _}
    (∀ y, R (E.toUnorientedDiagram.oldSlot y) (E.toUnorientedDiagram.oldSlot (E.edge y))) ∧
      ∀ v, R (E.toUnorientedDiagram.oldSlot (c, s + 1)) (Fin.last _, v) := by
  intro X R
  set k := E.curlTurn c s (Fin.last _)
  have eX : ∀ x : Fin (E.numCrossings + 1) × Fin 4, R x (E.curlPairEdge c s x) :=
    fun x => .rel _ _ (Or.inl rfl)
  have gX : ∀ v : Fin 4, R (Fin.last _, v) (Fin.last _, v + 2) := fun v =>
    .rel _ _ (Or.inr (if_pos (α := Fin (E.numCrossings + 1) × Fin 4)
      (Finset.mem_singleton_self _)))
  have a2 : R (E.toUnorientedDiagram.oldSlot (c, s + 1)) (Fin.last _, 2 - k) := by
    have := eX (E.toUnorientedDiagram.oldSlot (c, s + 1))
    rwa [curlPairEdge_old hk, if_pos rfl] at this
  have a0 : R (E.toUnorientedDiagram.oldSlot (c, s + 1)) (Fin.last _, 0 - k) := by
    have := gX (2 - k)
    rw [show 2 - k + 2 = 0 - k from (by decide : ∀ k : Fin 4, 2 - k + 2 = 0 - k) k] at this
    exact R.trans' a2 this
  have a1 : R (E.toUnorientedDiagram.oldSlot (c, s + 1)) (Fin.last _, 1 - k) := by
    have := eX (Fin.last _, 0 - k)
    rw [curlPairEdge_last hk] at this
    exact R.trans' a0 this
  have a3 : R (E.toUnorientedDiagram.oldSlot (c, s + 1)) (Fin.last _, 3 - k) := by
    have := gX (1 - k)
    rw [show 1 - k + 2 = 3 - k from (by decide : ∀ k : Fin 4, 1 - k + 2 = 3 - k) k] at this
    exact R.trans' a1 this
  have loop : R (E.toUnorientedDiagram.oldSlot (c, s + 1))
      (E.toUnorientedDiagram.oldSlot (c, s)) := by
    have := eX (Fin.last _, 3 - k)
    rw [curlPairEdge_last hk] at this
    exact R.trans' a3 this
  have hx : E.edge (c, s + 1) = (c, s) := by rw [← hk, E.edge_edge]
  refine ⟨fun y => ?_, fun v => ?_⟩
  · have := eX (E.toUnorientedDiagram.oldSlot y)
    rw [curlPairEdge_old hk] at this
    split_ifs at this with h₁ h₂
    · rw [h₁, hx]; exact loop
    · rw [h₂, hk]; exact R.symm' loop
    · exact this
  · obtain ⟨r, rfl⟩ : ∃ r, v = r - k := ⟨v + k, (add_sub_cancel_right v k).symm⟩
    fin_cases r
    exacts [a0, a1, a2, a3]

/-- Erasing the second curl gives the first back. -/
theorem curlPairCode_isErasure (hk : E.IsKink c s) :
    (E.curlPairCode c s).IsErasure {Fin.last _} E.toUnorientedDiagram Fin.castSucc := by
  set X := E.curlPairCode c s
  obtain ⟨hedge, hlast⟩ := curlPair_rel hk
  refine ⟨Fin.castSucc_injective _, fun (i : Fin (E.numCrossings + 1)) => ?_,
    fun y => (mem_closureUnder_passThrough_iff (D := X) _ _).2 (hedge y), ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      exact iff_of_false (fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj)
        (fun h => h (Finset.mem_singleton_self _))
    | cast j =>
      exact iff_of_true ⟨j, rfl⟩ fun h =>
        Fin.castSucc_ne_last j (Finset.mem_singleton.1 h)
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
    Fin.lastCases (c, s + 1) (fun i => (i, x.2)) x.1
  have back_old : ∀ y, back (E.toUnorientedDiagram.oldSlot y) = y := fun y => by
    simp [back, oldSlot]
  have back_last : ∀ v, back (Fin.last _, v) = (c, s + 1) := fun v => by simp [back]
  have loop : generatedSetoid E.edge E.opposite (c, s) (c, s + 1) := .rel _ _ (Or.inl hk)
  refine (numClassesUnder_eq_of_retraction X.edge.injective X.opposite_involutive.injective
    E.edge.injective E.toUnorientedDiagram.opposite_involutive.injective
    E.toUnorientedDiagram.oldSlot back ?_ ?_ (fun y => hle (hedge y)) (fun y => ?_) (fun y => ?_)
    ?_).symm
  · intro (x : Fin (E.numCrossings + 1) × Fin 4)
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨r, rfl⟩ : ∃ r, v = r - E.curlTurn c s (Fin.last _) :=
        ⟨v + E.curlTurn c s (Fin.last _), (add_sub_cancel_right v _).symm⟩
      show generatedSetoid E.edge E.opposite _
        (back (E.curlPairEdge c s (Fin.last _, r - E.curlTurn c s (Fin.last _))))
      rw [curlPairEdge_last hk, back_last]
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) r with
        rfl | rfl | rfl | rfl <;> simp only [Matrix.cons_val, back_last, back_old] <;>
        first
          | exact .refl _
          | exact .symm _ _ loop
    | cast j =>
      show generatedSetoid E.edge E.opposite (back (E.toUnorientedDiagram.oldSlot (j, v)))
        (back (E.curlPairEdge c s (E.toUnorientedDiagram.oldSlot (j, v))))
      rw [curlPairEdge_old hk, back_old]
      split_ifs with h₁ h₂
      · rw [h₁, back_last]
      · rw [h₂, back_last]; exact loop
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

/-- Erasing both curls gives the diagram without the first. -/
theorem curlPairCode_isErasure_pair {D : UnorientedDiagram}
    {e : Fin D.numCrossings → Fin E.numCrossings} (hk : E.IsKink c s)
    (he : E.IsErasure {c} D e) :
    (E.curlPairCode c s).IsErasure {c.castSucc, Fin.last _} D (Fin.castSucc ∘ e) := by
  set X := E.curlPairCode c s
  set S : Finset (Fin (E.numCrossings + 1)) := {c.castSucc, Fin.last _}
  obtain ⟨hedge, -⟩ := curlPair_rel hk
  refine ⟨(Fin.castSucc_injective _).comp he.injective, fun (i : Fin (E.numCrossings + 1)) => ?_,
    fun y => ?_, he.numComponents_eq.trans (curlPairCode_isErasure hk).numComponents_eq⟩
  · show i ∈ Set.range (Fin.castSucc ∘ e) ↔ i ∉ S
    induction i using Fin.lastCases with
    | last =>
      exact iff_of_false (fun ⟨j, hj⟩ => Fin.castSucc_ne_last _ hj)
        (fun h => h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    | cast j =>
      simp only [S, Set.mem_range, Function.comp_apply, Fin.castSucc_inj, Finset.mem_insert,
        Finset.mem_singleton, Fin.castSucc_ne_last, or_false]
      simpa using he.mem_range j
  refine (mem_closureUnder_passThrough_iff (D := X) _ _).2 ?_
  let R : Setoid (Fin (E.numCrossings + 1) × Fin 4) := X.throughSetoid S
  show R (E.toUnorientedDiagram.oldSlot (Prod.map e id y))
    (E.toUnorientedDiagram.oldSlot (Prod.map e id (D.edge y)))
  refine generatedSetoid_map E.toUnorientedDiagram.oldSlot (fun z => ?_) (fun z => ?_) (he.rel y)
  · have : X.throughSetoid {Fin.last _} ≤ R := by
      refine Setoid.eqvGen_le ?_
      rintro a b (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · unfold passThrough
        split_ifs with ha
        · exact .rel _ _ (Or.inr (if_pos (Finset.mem_insert_of_mem ha)))
        · exact .refl _
    exact this (hedge z)
  · unfold passThrough
    split_ifs with hz
    · exact .rel _ _ (Or.inr (if_pos (α := Fin (E.numCrossings + 1) × Fin 4)
        (show z.1.castSucc ∈ S by
          rw [Finset.mem_singleton.1 hz]; exact Finset.mem_insert_self _ _)))
    · exact R.refl' _

variable (E c s)

/-- The signs with the second curl positive. -/
def curlPairSign (i : Fin (E.numCrossings + 1)) : Bool := Fin.lastCases true E.isPositive i

variable {E c s}

/-- The diagram with both curls. -/
def curlPair (hk : E.IsKink c s) : LinkDiagram where
  toUnorientedDiagram := E.curlPairCode c s
  isPositive := E.curlPairSign
  edge_outgoing := by
    let O : Fin (E.numCrossings + 1) × Fin 4 → Bool := fun x =>
      ![false, E.curlPairSign x.1, true, !E.curlPairSign x.1] x.2
    intro (x : Fin (E.numCrossings + 1) × Fin 4)
    show O (E.curlPairEdge c s x) = !O x
    have hold : ∀ y, O (E.toUnorientedDiagram.oldSlot y) = E.isOutgoing y := fun y => by
      simp [O, curlPairSign, oldSlot, isOutgoing]
    set k := E.curlTurn c s (Fin.last _) with hkdef
    have hlast : ∀ r, O (Fin.last _, r - k) =
        ![!E.isOutgoing (c, s), E.isOutgoing (c, s), E.isOutgoing (c, s),
          !E.isOutgoing (c, s)] r := fun r => by
      simp only [O, curlPairSign, Fin.lastCases_last, hkdef, curlTurn, if_true, Bool.not_true]
      generalize E.isOutgoing (c, s) = o
      revert r o
      decide
    have hy : E.isOutgoing (c, s + 1) = !E.isOutgoing (c, s) := by
      rw [← hk]; exact E.edge_outgoing (c, s)
    obtain ⟨i, v⟩ := x
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨r, rfl⟩ : ∃ r, v = r - k := ⟨v + k, (add_sub_cancel_right v k).symm⟩
      rw [curlPairEdge_last hk, hlast]
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) r with
        rfl | rfl | rfl | rfl <;>
        simp only [Matrix.cons_val, ← hkdef, hlast, hold, hy, Bool.not_not]
    | cast j =>
      show O (E.curlPairEdge c s (E.toUnorientedDiagram.oldSlot (j, v))) =
        !O (E.toUnorientedDiagram.oldSlot (j, v))
      rw [curlPairEdge_old hk, hold]
      split_ifs with h₁ h₂
      · rw [h₁, hlast, hy, Bool.not_not]; rfl
      · rw [h₂, hlast]; rfl
      · rw [hold]; exact E.edge_outgoing (j, v)

/-- An odd kink gets a partner: a planar diagram which a second move takes to the diagram without
the kink and a first move, of a kink with even slot, to the given one. -/
theorem exists_curlPair {D : LinkDiagram} {e : Fin D.numCrossings → Fin E.numCrossings}
    (hE : E.IsPlanar) (hk : E.IsKink c s) (hs : (s : ℕ) % 2 = 1)
    (he : E.IsErasure {c} D.toUnorientedDiagram e)
    (hsign : ∀ x, D.isPositive x = E.isPositive (e x)) :
    ∃ (X : LinkDiagram) (old : Fin E.numCrossings → Fin X.numCrossings)
      (d : Fin X.numCrossings) (v : Fin 4),
      X.IsPlanar ∧ X.IsReidemeisterTwo D ∧ X.IsReidemeisterOne E ∧
      (v : ℕ) % 2 = 0 ∧ X.IsKink d v ∧ X.IsBigon (old c) d (s + 1) (v + 2) ∧
      X.IsErasure {d} E.toUnorientedDiagram old ∧ (∀ i, X.isPositive (old i) = E.isPositive i) ∧
      X.isPositive d = true := by
  set k := E.curlTurn c s (Fin.last _) with hkdef
  have hv : ((0 - k : Fin 4) : ℕ) % 2 = 0 :=
    (by decide : ∀ k : Fin 4, (k : ℕ) % 2 = 0 → ((0 - k : Fin 4) : ℕ) % 2 = 0) k curlTurn_last_even
  have kink : (E.curlPairCode c s).IsKink (Fin.last _) (0 - k) :=
    (curlPairEdge_last hk 0).trans
      (congrArg (Prod.mk _) ((by decide : ∀ k : Fin 4, 1 - k = 0 - k + 1) k))
  have h2 : (0 - k + 2 : Fin 4) = 2 - k := (by decide : ∀ k : Fin 4, 0 - k + 2 = 2 - k) k
  have bigon : (E.curlPairCode c s).IsBigon c.castSucc (Fin.last _) (s + 1) (0 - k + 2) := by
    refine ⟨Fin.castSucc_ne_last c, ?_, ?_, ?_⟩
    · show E.curlPairEdge c s (E.toUnorientedDiagram.oldSlot (c, s + 1)) = _
      rw [curlPairEdge_old hk, if_pos rfl, h2]
      rfl
    · show E.curlPairEdge c s (E.toUnorientedDiagram.oldSlot (c, s + 1 + 3)) = _
      rw [show s + 1 + 3 = s from (by decide : ∀ s : Fin 4, s + 1 + 3 = s) s,
        curlPairEdge_old hk, if_neg fun h =>
          (by decide : ∀ s : Fin 4, s ≠ s + 1) s (congrArg Prod.snd h), if_pos rfl]
      exact congrArg (Prod.mk _) ((by decide : ∀ k : Fin 4, 3 - k = 0 - k + 2 + 1) k)
    · exact (by decide : ∀ s v : Fin 4, (s : ℕ) % 2 = 1 → (v : ℕ) % 2 = 0 →
        ((s + 1 : Fin 4) : ℕ) % 2 = ((v + 2 : Fin 4) : ℕ) % 2) s _ hs hv
  have hold : ∀ i, E.curlPairSign i.castSucc = E.isPositive i := fun i => by simp [curlPairSign]
  exact ⟨curlPair hk, Fin.castSucc, Fin.last _, 0 - k,
    (hE.insertKink (c, s + 1)).rotate _,
    ⟨c.castSucc, Fin.last _, s + 1, 0 - k + 2, Fin.castSucc ∘ e, bigon,
      curlPairCode_isErasure_pair hk he, fun x => (hsign x).trans (hold (e x)).symm⟩,
    ⟨Fin.last _, 0 - k, Fin.castSucc, kink, curlPairCode_isErasure hk, fun x => (hold x).symm⟩,
    hv, kink, bigon, curlPairCode_isErasure hk, hold,
    Fin.lastCases_last (motive := fun _ => Bool) (last := true) (cast := E.isPositive)⟩

end Canon.LinkDiagram

end
