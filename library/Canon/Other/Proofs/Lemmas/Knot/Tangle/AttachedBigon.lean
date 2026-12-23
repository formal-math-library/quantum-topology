import Canon.Other.Proofs.Lemmas.Knot.Tangle.AttachCrossing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves

/-!
# A crossing attached to the opposite one

A crossing attached at the two outer ends of the opposite one makes a bigon with one strand over,
which the second move turns into two straight strands.

## Main results

* `Canon.VirtualTangleDiagram.isReidemeisterTwo_attachedBigon`,
  `Canon.VirtualTangleDiagram.moveEquiv_attachedBigon`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open Sum ArcCode BarNatan

/-- The two outer ends of a crossing of two strands. -/
def outerEnds : Fin 2 ↪ Fin (2 + 2) :=
  ⟨outerEnd, fun c d h => (show ∀ c d : Fin 2, outerEnd c = outerEnd d → c = d by decide) c d h⟩

theorem isInward_outerEnds (r : Fin 4) (p : Bool) (c : Fin 2) :
    (stripCrossing r p).isInward (outerEnds c) = slotLeaves (!p) (innerSlot r.rev c) := by
  revert r p c
  decide

/-- A crossing with the opposite one attached at its outer ends. -/
abbrev attachedBigon (r : Fin 4) (p : Bool) : VirtualTangleDiagram (2 + 2) :=
  (stripCrossing r p).attachCrossing outerEnds r.rev (!p) (isInward_outerEnds r p)

/-- Two straight strands with the directions of a crossing and the opposite one around it. -/
abbrev straightPair (r : Fin 4) (p : Bool) : VirtualTangleDiagram (2 + 2) :=
  (straight 2).orientedFill (isDirected_straight_crossingPair r p) (fun i => i.elim0)
    fun i => i.elim0

theorem attachEdge_stripCrossing (r : Fin 4) (p : Bool) (z : (Fin 2 × Fin 4) ⊕ Fin (2 + 2)) :
    @Eq ((Fin 2 × Fin 4) ⊕ Fin (2 + 2)) (attachEdge (stripCrossing r p) outerEnds r.rev z)
      (crossingPairEdge r z) := by
  have hinj : Function.Injective (Sum.map (fun y : Fin 2 × Fin 4 => (y.1.val, y.2))
      (id : Fin (2 + 2) → Fin (2 + 2))) := Sum.map_injective.2
    ⟨fun a b h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :), fun _ _ h => h⟩
  refine hinj ?_
  revert r p z
  decide +kernel

theorem isEmpty_crossing_straightPair (r : Fin 4) (p : Bool) :
    IsEmpty (Fin (straightPair r p).numCrossings) :=
  inferInstanceAs (IsEmpty (Fin 0))

theorem numFreeCircles_straightPair (r : Fin 4) (p : Bool) :
    (straightPair r p).numFreeCircles = 0 := by
  let S : ∀ i : Fin 0, UnorientedVirtualTangleDiagram (noHoles i) := fun i =>
    (i.elim0 : VirtualTangleDiagram (noHoles i)).toUnorientedVirtualTangleDiagram
  show 0 + _ + ((straight 2).loops fun i => (S i).edge).card = 0
  rw [(straight 2).card_loops_eq_zero_of_slots S (σ := fun i => i.elim0) fun i => i.elim0]
  rfl

theorem edge_straightPair (r : Fin 4) (p : Bool) (o : Fin (2 + 2)) :
    (straightPair r p).edge (inr o) = inr (endCases (m := 2) innerEnd outerEnd o) :=
  (straight 2).fillEdge_slotPlace
    (fun i => (i.elim0 : VirtualTangleDiagram (noHoles i)).toUnorientedVirtualTangleDiagram)
    (σ := fun i => i.elim0) (fun i => i.elim0) (inr o)

/-- The second move takes the bigon out. -/
theorem isReidemeisterTwo_attachedBigon (r : Fin 4) (p : Bool) :
    (attachedBigon r p).IsReidemeisterTwo (straightPair r p) := by
  refine isReidemeisterTwo_of_edges (N := 2) rfl rfl ?_ (crossingPairEdge r) ?_
    (fun o => endCases (m := 2) innerEnd outerEnd o) (edge_straightPair r p) 0 1 (r + 1)
    (r.rev + 2) ⟨by decide, crossingPairEdge_bigon r⟩
    (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (crossingPairEdge_strands r) ?_
  · exact funext fun o => (show ∀ (r : Fin 4) (p : Bool) (o : Fin (2 + 2)),
      crossingPairEnds r p o = attachDirs (stripCrossing r p) outerEnds r.rev (!p) o by
        decide +kernel) r p o
  · intro y
    have hcast : ∀ (h : 2 = 2) (z : (Fin 2 × Fin 4) ⊕ Fin (2 + 2)),
        Sum.map (Prod.map (Fin.cast h) id) id z = z := by
      rintro h (⟨_, _⟩ | _) <;> rfl
    exact (congrArg _ (hcast _ y)).trans
      ((attachEdge_stripCrossing r p y).trans (hcast _ _).symm)
  · exact numFreeCircles_straightPair r p

theorem isPlanar_attachedBigon (r : Fin 4) (p : Bool) : (attachedBigon r p).IsPlanar := by
  -- planarity depends only on the edges, which the kernel finds slowly in the attached code
  let T : (Fin 2 × Fin 4) ⊕ Fin (2 + 2) → (Fin 2 × Fin 4) ⊕ Fin (2 + 2) :=
    Sum.elim (fun x => inl (x.1, x.2 + 1)) fun i => inr (i + 3)
  let F : (Fin 2 × Fin 4) ⊕ Fin (2 + 2) → (Fin 2 × Fin 4) ⊕ Fin (2 + 2) :=
    (attachedBigon r p).edge
  let T' : (Fin 2 × Fin 4) ⊕ Fin (2 + 2) → (Fin 2 × Fin 4) ⊕ Fin (2 + 2) :=
    (attachedBigon r p).turn
  have hF : F = crossingPairEdge r := funext (attachEdge_stripCrossing r p)
  have hT : T' = T := funext fun z => by
    rcases z with x | i
    · rfl
    · exact congrArg inr (Fin.ext (Fin.val_add i 3).symm)
  show 2 * numClassesUnder (fun x => T' (F x)) id + 2 = 2 * 2 + 4 + 4 * numClassesUnder F T'
  rw [hF, hT]
  clear hF hT F T'
  revert r
  decide +kernel

/-- The bigon and the straight strands differ by moves. -/
theorem moveEquiv_attachedBigon (r : Fin 4) (p : Bool) :
    (attachedBigon r p).MoveEquiv (straightPair r p) :=
  .rel _ _ (.inr ⟨attachedBigon r p, straightPair r p, isIso_refl _, isIso_refl _,
    isPlanar_attachedBigon r p,
    (straight 2).isPlanar_orientedFill _ _ _ fun i => i.elim0,
    .inr (.inl (isReidemeisterTwo_attachedBigon r p))⟩)

end Canon.VirtualTangleDiagram
