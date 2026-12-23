/-
The invariants of the stages in the certificate of knottedness.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface

/-!
# Invariants of the stages

Each component of a stage has a connected boundary of lakes; together with exactness this makes
every component with a sphere as boundary a terminal one. Its bridges are steady: the gluing keeps
the kinds of the regions beyond the edges.

## Main definitions

* `PatternedComplex.componentSetoid`: the darts of one component.
* `PatternedComplex.HasConnectedBoundary`: every component has lakes, all joined along the
  boundary.
* `PatternedComplex.HasSteadyBridges`: an edge between glued regions is continued by one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- Two darts are of one component. -/
def componentSetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => e = C.rot d ∨ e = C.flip d ∨ e = C.glue d

/-- Two darts in the boundary are joined along it. -/
def boundarySetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e =>
    C.kind d = .lake ∧ C.kind e = .lake ∧ (e = C.next d ∨ e = C.boundaryMate d)

/-- Every component has lakes, and its lakes are joined along the boundary. -/
def HasConnectedBoundary : Prop :=
  (∀ d, ∃ e, C.componentSetoid d e ∧ C.kind e = .lake) ∧
    ∀ d e, C.kind d = .lake → C.kind e = .lake → C.componentSetoid d e → C.boundarySetoid d e

/-- The kinds on the other sides of an edge are kept by the gluing. So an edge between glued
regions is inside the complex, with glued regions all the way round. -/
def HasSteadyBridges : Prop :=
  ∀ d, C.kind d = .glued → C.kind (C.flip (C.glue d)) = C.kind (C.flip d)

variable {C}

/-- The vertices of a component are in it. -/
theorem componentSetoid_of_vertexSetoid {d e : Fin C.size} (h : C.vertexSetoid d e) :
    C.componentSetoid d e := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨-, rfl⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) ?_
      exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
  | refl x => exact Setoid.refl' _ x
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'

end NormalSurfaces.Knottedness.PatternedComplex
