/-
Paths from strings that are arcs of regular curves.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.PathPiece
import Canon.Models.FurtherNotions.BoundaryStrings.Arcs
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Arcs of regular curves as paths

If the piece on which an arc of a regular curve starts faces the outside of a lattice, then the arc
is a path just above the boundary surface.

## Main definitions

* `FurtherNotions.BoundaryStrings.ofSurfaceString`: this path.
-/

namespace FurtherNotions.BoundaryStrings

open LatticeConjectures FurtherNotions.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}

/-- The path of a string that is an arc of a regular curve just above the surface of a lattice. -/
noncomputable def ofSurfaceString {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (C : SurfaceString L) {f} (hf : IsSubsystem some L C.curves f) {g}
    (hg : IsGapAt f (C.curves.start none) g)
    (ho : Quot.mk L.AreAdjacent ⟨_, _, _, g⟩ ∈ S.outside) : SurfacePath S C.curves some none where
  toStringPath := arc C
  sourceCells := C.sourceCells
  targetCells := C.targetCells
  ne_curve := Option.some_ne_none
  start_eq := rfl
  follows := cons_takeWhile_append C
  isAbove := exists_isSubsystem_forall_mem S.outside hf Option.some_ne_none hg ho
    (cons_takeWhile_append C)
  mem_sourceCells := C.mem_sourceCells
  mem_targetCells := C.mem_targetCells

end FurtherNotions.BoundaryStrings
