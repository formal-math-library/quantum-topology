import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Traversal

/-!
# The orientation of a knot code by a traversal

The slots at which the walk from a slot enters crossings are one of each two opposite slots and
one of the two ends of each edge. So the walk orients the code: slot `0` of a crossing becomes
the one at which it enters the lower strand.

## Main definitions

* `Canon.UnorientedDiagram.IsEntry`, `Canon.UnorientedDiagram.orientedFrom`.
-/

namespace Canon.UnorientedDiagram

open Layout

variable {D : UnorientedDiagram} (x₀ : Fin D.numCrossings × Fin 4)

/-- The walk from `x₀` enters a crossing at this slot. -/
def IsEntry (z : Fin D.numCrossings × Fin 4) : Prop := ∃ i, visit x₀ i = z

/-- The turn that brings to slot `0` the entrance of the lower strand. -/
noncomputable def entryTurn (c : Fin D.numCrossings) : Fin 4 := by
  classical exact if IsEntry x₀ (c, 0) then 0 else 2

variable {x₀}

/-- The turn is a half turn or none. -/
theorem entryTurn_eq (c : Fin D.numCrossings) : entryTurn x₀ c = 0 ∨ entryTurn x₀ c = 2 := by
  classical rw [entryTurn]; split_ifs <;> simp

variable (hk : D.IsKnotDiagram)
include hk

/-- An entrance is seen within the first round. -/
theorem IsEntry.exists_lt {z : Fin D.numCrossings × Fin 4} (h : IsEntry x₀ z) :
    ∃ i < 2 * D.numCrossings, visit x₀ i = z := by
  obtain ⟨i, hi, h' | h'⟩ := hk.exists_visit x₀ z
  · exact ⟨i, hi, h'⟩
  · obtain ⟨j, rfl⟩ := h
    exact absurd h' (opposite_visit_ne x₀ i j)

/-- Of two opposite slots one is an entrance. -/
theorem isEntry_opposite_iff (z : Fin D.numCrossings × Fin 4) :
    IsEntry x₀ (D.opposite z) ↔ ¬IsEntry x₀ z := by
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ => opposite_visit_ne x₀ j i (by rw [hj, hi]), fun h => ?_⟩
  obtain ⟨i, -, hi | hi⟩ := hk.exists_visit x₀ z
  · exact absurd ⟨i, hi⟩ h
  · exact ⟨i, by rw [← hi, D.opposite_involutive]⟩

/-- Of the two ends of an edge one is an entrance. -/
theorem isEntry_edge_iff (z : Fin D.numCrossings × Fin 4) :
    IsEntry x₀ (D.edge z) ↔ ¬IsEntry x₀ z := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
    have h2 : visit x₀ (j + 2 * D.numCrossings) = z := by
      rw [visit_add, hk.visit_two_mul, hj]
    obtain ⟨l, hl⟩ : ∃ l, j + 2 * D.numCrossings = l + 1 :=
      ⟨j + 2 * D.numCrossings - 1, by omega⟩
    rw [hl, visit_succ] at h2
    rw [← h2, D.edge_edge] at hi
    exact opposite_visit_ne x₀ l i hi.symm
  · intro h
    obtain ⟨i, hi⟩ := (isEntry_opposite_iff hk z).2 h
    exact ⟨i + 1, by rw [visit_succ, hi, D.opposite_involutive]⟩

variable (x₀) in
/-- The knot code oriented along the walk. -/
noncomputable def orientedFrom : LinkDiagram where
  toUnorientedDiagram := D.rotate (entryTurn x₀)
  isPositive c := by classical exact decide (IsEntry x₀ (c, entryTurn x₀ c + 3))
  edge_outgoing := by
    classical
    have out : ∀ (c : Fin D.numCrossings) (s : Fin 4),
        ![false, decide (IsEntry x₀ (c, entryTurn x₀ c + 3)), true,
          !decide (IsEntry x₀ (c, entryTurn x₀ c + 3))] s =
        decide (¬IsEntry x₀ (c, s + entryTurn x₀ c)) := by
      intro c s
      have h0 : IsEntry x₀ (c, entryTurn x₀ c) := by
        rw [entryTurn]
        split_ifs with h
        · exact h
        · exact (isEntry_opposite_iff hk (c, 0)).2 h
      have h2 := isEntry_opposite_iff (x₀ := x₀) hk (c, entryTurn x₀ c)
      have h3 := isEntry_opposite_iff (x₀ := x₀) hk (c, entryTurn x₀ c + 3)
      simp only [opposite] at h2 h3
      rw [show entryTurn x₀ c + 3 + 2 = entryTurn x₀ c + 1 by omega] at h3
      fin_cases s <;> simp [h0, h2, h3, add_comm _ (entryTurn x₀ c)]
    have key : ∀ x : Fin D.numCrossings × Fin 4,
        decide (¬IsEntry x₀ (((D.rotate (entryTurn x₀)).edge x).1,
          ((D.rotate (entryTurn x₀)).edge x).2 + entryTurn x₀ ((D.rotate (entryTurn x₀)).edge x).1)) =
        !decide (¬IsEntry x₀ (x.1, x.2 + entryTurn x₀ x.1)) := fun x => by
      rw [rotate_edge, sub_add_cancel]
      simp [isEntry_edge_iff hk]
    exact fun x => (out _ _).trans ((key x).trans (congrArg not (out x.1 x.2)).symm)

/-- Oriented along the walk, the code is the same code. -/
theorem orientedFrom_isIso :
    (orientedFrom x₀ hk).toUnorientedDiagram.IsIso D := by
  classical
  refine ⟨rfl, Equiv.refl _, fun c => decide (entryTurn x₀ c = 2),
    fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  have e : ∀ c, (if decide (entryTurn x₀ c = 2) = true then (2 : Fin 4) else 0) = entryTurn x₀ c :=
    fun c => by rcases entryTurn_eq (x₀ := x₀) c with h | h <;> simp [h]
  show (((D.rotate (entryTurn x₀)).edge x).1, ((D.rotate (entryTurn x₀)).edge x).2 +
      if decide (entryTurn x₀ ((D.rotate (entryTurn x₀)).edge x).1 = 2) = true then 2 else 0) =
    D.edge (x.1, x.2 + if decide (entryTurn x₀ x.1 = 2) = true then 2 else 0)
  rw [rotate_edge, e, e, sub_add_cancel]
  rfl

/-- The slot of the code by which a strand enters a crossing. -/
theorem isEntry_inSlot (c : Fin D.numCrossings) (b : Bool) :
    IsEntry x₀ (c, (orientedFrom x₀ hk).inSlot c b + entryTurn x₀ c) := by
  classical
  cases b
  · simp only [LinkDiagram.inSlot, Bool.false_eq_true, if_false, zero_add]
    rw [entryTurn]
    split_ifs with h
    · exact h
    · exact (isEntry_opposite_iff hk (c, 0)).2 h
  · simp only [LinkDiagram.inSlot, orientedFrom, if_true, decide_eq_true_eq]
    split_ifs with h
    · rwa [add_comm]
    · have := (isEntry_opposite_iff hk (c, entryTurn x₀ c + 3)).2 h
      simp only [opposite] at this
      rwa [show entryTurn x₀ c + 3 + 2 = 1 + entryTurn x₀ c by omega] at this

/-- The upper strand enters at an odd slot, the lower one at an even one. -/
theorem inSlot_odd_iff (c : Fin D.numCrossings) (b : Bool) :
    (((orientedFrom x₀ hk).inSlot c b + entryTurn x₀ c : Fin 4) : ℕ) % 2 = 1 ↔ b = true := by
  rcases entryTurn_eq (x₀ := x₀) c with h | h <;>
    cases b <;> simp only [LinkDiagram.inSlot, h, Bool.false_eq_true, if_false, if_true] <;>
      (try split_ifs) <;> simp

/-- Every entrance is one of these slots. -/
theorem IsEntry.exists_inSlot {z : Fin D.numCrossings × Fin 4} (h : IsEntry x₀ z) :
    ∃ b, z = (z.1, (orientedFrom x₀ hk).inSlot z.1 b + entryTurn x₀ z.1) := by
  obtain ⟨c, s⟩ := z
  refine ⟨decide ((s : ℕ) % 2 = 1), Prod.ext rfl ?_⟩
  by_contra hne
  have h1 := isEntry_inSlot (x₀ := x₀) hk c (decide ((s : ℕ) % 2 = 1))
  have h2 := inSlot_odd_iff (x₀ := x₀) hk c (decide ((s : ℕ) % 2 = 1))
  rw [decide_eq_true_eq] at h2
  refine (isEntry_opposite_iff hk (c, s)).1 ?_ h
  simp only at hne
  simp only [opposite]
  generalize (orientedFrom x₀ hk).inSlot c _ + entryTurn x₀ c = t at h1 h2 hne
  rwa [show s + 2 = t by omega]

/-- The edge that leaves by the strand entered at a visit leads to the next visit. -/
theorem edge_outSlot {c : Fin D.numCrossings} {b : Bool} {i : ℕ}
    (h : visit x₀ i = (c, (orientedFrom x₀ hk).inSlot c b + entryTurn x₀ c)) :
    (orientedFrom x₀ hk).edge (c, (orientedFrom x₀ hk).outSlot c b) =
      ((visit x₀ (i + 1)).1, (visit x₀ (i + 1)).2 - entryTurn x₀ (visit x₀ (i + 1)).1) := by
  erw [rotate_edge]
  have e : (orientedFrom x₀ hk).outSlot c b + entryTurn x₀ c =
      (orientedFrom x₀ hk).inSlot c b + entryTurn x₀ c + 2 := by
    cases b <;> simp only [LinkDiagram.outSlot, LinkDiagram.inSlot] <;> split_ifs <;> omega
  rw [visit_succ, h]
  simp only [opposite, e]
  rfl

/-- At a positive crossing the lower entrance follows the upper one anticlockwise, at a negative
one it precedes it. -/
theorem inSlot_turn (c : Fin D.numCrossings) :
    (orientedFrom x₀ hk).inSlot c false + entryTurn x₀ c =
      (orientedFrom x₀ hk).inSlot c true + entryTurn x₀ c +
        if (orientedFrom x₀ hk).isPositive c then 1 else 3 := by
  simp only [LinkDiagram.inSlot, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

/-- Exactly two visits of the first round are at one crossing, at neighbouring slots. -/
theorem existsUnique_visit {i : ℕ} (hi : i < 2 * D.numCrossings) :
    (∃! j, j < 2 * D.numCrossings ∧ j ≠ i ∧ (visit x₀ j).1 = (visit x₀ i).1) ∧
      ∀ j < 2 * D.numCrossings, j ≠ i → (visit x₀ j).1 = (visit x₀ i).1 →
        (visit x₀ j).2 = (visit x₀ i).2 + 1 ∨ (visit x₀ j).2 = (visit x₀ i).2 + 3 := by
  have adj : ∀ i < 2 * D.numCrossings, ∀ j < 2 * D.numCrossings, j ≠ i →
      (visit x₀ j).1 = (visit x₀ i).1 →
      (visit x₀ j).2 = (visit x₀ i).2 + 1 ∨ (visit x₀ j).2 = (visit x₀ i).2 + 3 := by
    intro i hi j hj hne hc
    by_contra h
    rcases (show (visit x₀ j).2 = (visit x₀ i).2 ∨ (visit x₀ j).2 = (visit x₀ i).2 + 2 by omega)
      with e | e
    · exact hne (hk.visit_inj hj hi (Prod.ext hc e))
    · exact opposite_visit_ne x₀ i j (Prod.ext hc.symm e.symm)
  refine ⟨?_, adj i hi⟩
  obtain ⟨j, hj, h⟩ := hk.exists_visit x₀ ((visit x₀ i).1, (visit x₀ i).2 + 1)
  have hne : j ≠ i := by
    rintro rfl
    rcases h with h | h <;> have := congrArg Prod.snd h <;> simp only [opposite] at this <;> omega
  have hc : (visit x₀ j).1 = (visit x₀ i).1 := by
    rcases h with h | h <;> exact (congrArg Prod.fst h :)
  refine ⟨j, ⟨hj, hne, hc⟩, fun j' ⟨hj', hne', hc'⟩ => ?_⟩
  by_contra hjj
  have := adj i hi j hj hne hc
  have := adj i hi j' hj' hne' hc'
  have := adj j hj j' hj' hjj (hc'.trans hc.symm)
  omega

end Canon.UnorientedDiagram
