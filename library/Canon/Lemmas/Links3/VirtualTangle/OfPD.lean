/-
The code of a link diagram in the plane as a virtual tangle diagram without ends.
-/
import Canon.Diagram.Basic
import Canon.Published3.VirtualTangle.MoveFaces

/-!
# Link diagrams in the plane as virtual tangle diagrams

A link diagram in the plane is a virtual tangle diagram without ends and without virtual crossings.
This file reads its code as such a diagram and finds the sides of its faces there.
-/

namespace Published3.VirtualTangleDiagram

/-- The darts of the code of a link diagram in the plane, as darts of a virtual tangle diagram. -/
def dartOfPD (P : Diagram.PD) : P.Dart ≃ Σ _ : Fin P.numCrossings, Fin 4 :=
  (Equiv.sigmaEquivProd (Fin P.numCrossings) (Fin 4)).symm

/-- The code of a link diagram in the plane as a virtual tangle diagram without ends. -/
def ofPD (P : Diagram.PD) : VirtualTangleDiagram 0 where
  numCrossings := P.numCrossings
  arcs :=
    { pair := Sum.map id fun x => dartOfPD P (P.edge ((dartOfPD P).symm x))
      pair_pair := by
        rintro (x | x)
        · rfl
        · rw [Sum.map_inr, Sum.map_inr, Equiv.symm_apply_apply, P.edge_edge, Equiv.apply_symm_apply]
      pair_ne := by
        rintro (x | x) h
        · exact x.elim0
        · exact P.edge_ne _ ((Equiv.eq_symm_apply _).2 (Sum.inr_injective h))
      loops := P.loops }
  oddOver := P.oddOver

variable {P : Diagram.PD}

theorem rot_dartOfPD (d : P.Dart) : (ofPD P).rot (dartOfPD P d) = dartOfPD P (P.rot d) := rfl

/-- The over strands of the diagram are those of the code. -/
theorem isOver_dartOfPD (d : P.Dart) : (ofPD P).isOver (dartOfPD P d) = P.isOver d :=
  (P.isOver_eq d.1 d.2).symm

/-- The sides of the faces in terms of the code. -/
theorem isSide_dartOfPD (x y : P.Dart) :
    (ofPD P).IsSide (dartOfPD P x) (dartOfPD P y) ↔ P.edge (P.rot x) = y :=
  Sum.inr_injective.eq_iff.trans (dartOfPD P).apply_eq_iff_eq

end Published3.VirtualTangleDiagram
