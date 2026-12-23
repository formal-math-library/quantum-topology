/-
The refinements of all plates of a collapsed list.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refine
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseSetting

/-!
# The refinements of all plates

Each plate of a complex with plates is a cell, and the part under it refines the boundary of that
cell, the regions of its chain being the sides they are glued to.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements`: the cells and their refinements.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D)

/-- The cells of the plates and the refinements of their boundaries by the parts. -/
structure Refinements where
  /-- The cell of the plate of a part. -/
  cell : Fin S.count → Fin (C.plated D).size → Prop
  /-- The paths of the edges of a plate. -/
  path : ∀ k, Fin (C.plated D).size → List (Fin (S.part k).size)
  /-- The regions of the lakes of a part. -/
  face : ∀ k, Fin (S.part k).size → Fin (C.plated D).size
  /-- A part refines its plate. -/
  isRefinement : ∀ k, IsRefinement (cell k) (path k) (face k)
  /-- Kept darts are in no plate. -/
  not_cell_old : ∀ k d, d ∈ D.kept → ¬ cell k (S.old d)
  /-- The other darts are in plates. -/
  exists_cell : ∀ a, (∀ d ∈ D.kept, S.old d ≠ a) → ∃ k, cell k a
  /-- A dart is in one plate. -/
  eq_of_cell : ∀ k l a, cell k a → cell l a → k = l
  /-- The regions of a chain are the sides to which they are glued. -/
  path_across : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
    cell k (S.across (S.emb k x)) ∧ path k (S.across (S.emb k x)) = [x]
  /-- The marks of an edge are on its path. -/
  mark_path : ∀ k a, cell k a → ∀ e ∈ path k a, (S.part k).IsOffChain (S.out k) e →
    (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate e) →
    C.mark (S.emb k e) = (C.plated D).mark a
  /-- No other dart of a lake of a part is marked. -/
  isRim_of_mark : ∀ k e, (S.part k).IsOffChain (S.out k) e → C.mark (S.emb k e) = true →
    (S.part k).IsRim (cell k) (path k) e

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
