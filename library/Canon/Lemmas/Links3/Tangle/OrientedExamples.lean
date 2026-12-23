/-
Examples of codes of oriented tangle diagrams.
-/
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# Examples of codes of oriented tangle diagrams

Small oriented diagrams for use in tests of the Reidemeister moves: vertical strands, the two sides
of the braid relation, a full twist, a circle and a figure eight.
-/

namespace TangleB

namespace PD

namespace Example

/-- `n` vertical strands, all directed upwards. -/
def strandsUp (n : ℕ) : Σ D : PD n n, D.Orientation :=
  ⟨strands n,
    { out := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun _ => true) fun _ => false)
      out_edge := by rintro (x | x | x); exacts [x.1.elim0, rfl, rfl]
      out_opp := fun x => x.1.elim0
      loopDir := fun i => i.elim0 }⟩

/-- The directions in which all strands of a braid diagram run upwards: at every crossing the
strands leave at the upper ends, `1` and `2`. -/
def upwards {n m : ℕ} : (Fin n × ZMod 4) ⊕ (Fin m ⊕ Fin m) → Bool :=
  Sum.elim (fun x => decide (x.2 = 1 ∨ x.2 = 2)) Sum.isLeft

/-- The braid diagram with the crossings `0`, `1`, `2` from the bottom to the top: of the two left
strands, of the two right strands and again of the two left strands.  At the crossing `c` the strand
from the lower left to the upper right is in front iff `ov c`. -/
abbrev leftBraid (ov : Fin 3 → Bool) : Σ D : PD 3 3, D.Orientation :=
  ⟨{ braid with oddOver := ov },
    ⟨upwards, (by decide : ∀ d, upwards (braid.edge d) = !upwards d),
      (by decide : ∀ x, upwards (.inl (braid.opp x)) = !upwards (.inl x)), fun i => i.elim0⟩⟩

/-- The arcs of the braid diagram with the crossings `2`, `1`, `0` from the bottom to the top: of
the two right strands, of the two left strands and again of the two right strands. -/
def rightEdge : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) → (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3)
  | .inl (0, 0) => .inl (2, 1)
  | .inl (0, 1) => .inr (.inr 2)
  | .inl (0, 2) => .inr (.inr 1)
  | .inl (0, 3) => .inl (1, 1)
  | .inl (1, 0) => .inl (2, 2)
  | .inl (1, 1) => .inl (0, 3)
  | .inl (1, 2) => .inr (.inr 0)
  | .inl (1, 3) => .inr (.inl 0)
  | .inl (2, 0) => .inr (.inl 2)
  | .inl (2, 1) => .inl (0, 0)
  | .inl (2, 2) => .inl (1, 0)
  | .inl (2, 3) => .inr (.inl 1)
  | .inr (.inl 0) => .inl (1, 3)
  | .inr (.inl 1) => .inl (2, 3)
  | .inr (.inl 2) => .inl (2, 0)
  | .inr (.inr 0) => .inl (1, 2)
  | .inr (.inr 1) => .inl (0, 2)
  | .inr (.inr 2) => .inl (0, 1)

/-- The half turn of the strip, on the ends of arcs of a diagram with three crossings. -/
def halfTurn : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) → (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) :=
  Sum.map (fun x => (x.1, x.2 + 2)) fun p => p.swap.map Fin.rev Fin.rev

/-- These arcs are drawn in the strip: half a turn takes them to those of the first braid diagram.
-/
theorem isPlanar_rightEdge : PD.IsPlanar rightEdge := by
  have h2 : Function.Involutive halfTurn :=
    (by decide : ∀ d : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3), halfTurn (halfTurn d) = d)
  have h3 : ∀ d, halfTurn (PD.rotPerm 3 3 3 d) = PD.rotPerm 3 3 3 (halfTurn d) := by decide
  have h4 : ∀ d, halfTurn (rightEdge d) = braid.edge (halfTurn d) := by decide
  have h := (RawPD.isPlanar_iff_hasPotentials _).1 braid.isPlanar_toRaw
  have key : (⟨3, rightEdge, by decide, by decide, fun _ => true, 0⟩ : RawPD 3 3).IsPlanar :=
    (RawPD.isPlanar_iff_hasPotentials _).2 (h.of_injective halfTurn h2.injective h3 h4)
  exact (RawPD.isPlanar_iff _).1 key

/-- The braid diagram with the arcs `rightEdge`; at the crossing `c` the strand from the lower left
to the upper right is in front iff `ov c`. -/
abbrev rightBraid (ov : Fin 3 → Bool) : Σ D : PD 3 3, D.Orientation :=
  ⟨⟨3, rightEdge, by decide, by decide, ov, 0, isPlanar_rightEdge⟩,
    ⟨upwards, (by decide : ∀ d, upwards (rightEdge d) = !upwards d),
      (by decide : ∀ x, upwards (.inl (braid.opp x)) = !upwards (.inl x)), fun i => i.elim0⟩⟩

/-- Where the ends of the arcs of the first braid diagram go when its triangle is turned over. -/
def braidEnds : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) → (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3)
  | .inl (0, 0) => .inl (2, 3)
  | .inl (0, 1) => .inl (1, 1)
  | .inl (0, 2) => .inl (2, 1)
  | .inl (0, 3) => .inl (1, 3)
  | .inl (1, 0) => .inl (2, 0)
  | .inl (1, 1) => .inl (0, 1)
  | .inl (1, 2) => .inl (2, 2)
  | .inl (1, 3) => .inl (0, 3)
  | .inl (2, 0) => .inl (1, 0)
  | .inl (2, 1) => .inl (0, 2)
  | .inl (2, 2) => .inl (1, 2)
  | .inl (2, 3) => .inl (0, 0)
  | .inr p => .inr p

/-- Two strands twisted about each other by a full turn. -/
def fullTwist : Σ D : PD 2 2, D.Orientation :=
  ⟨{ bigon with oddOver := fun _ => true },
    ⟨bigonUp.out, bigonUp.out_edge, bigonUp.out_opp, fun i => i.elim0⟩⟩

/-- A circle without crossings, directed counterclockwise iff `ccw`. -/
abbrev circle (ccw : Bool) : Σ D : PD 0 0, D.Orientation :=
  ⟨⟨0, fun d => d, fun _ => rfl, fun d => isEmptyElim d, fun _ => true, 1, by decide⟩,
    ⟨fun _ => true, fun d => isEmptyElim d, fun x => x.1.elim0, fun _ => ccw⟩⟩

/-- The two loops of a closed curve with one crossing, as a pairing of the four ends there. -/
def eightEdge : (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) :=
  Sum.map (fun x => (x.1, 1 - x.2)) id

/-- The figure eight: a closed curve with one crossing. -/
def figureEight : Σ D : PD 0 0, D.Orientation :=
  ⟨⟨1, eightEdge, by decide, by decide, fun _ => true, 0, by decide⟩,
    ⟨Sum.elim (fun x => decide (x.2 = 0 ∨ x.2 = 3)) fun _ => true, by decide, by decide,
      fun i => i.elim0⟩⟩

end Example

end PD

end TangleB
