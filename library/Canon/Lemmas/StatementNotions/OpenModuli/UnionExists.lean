/-
Existence of disjoint unions of families of surfaces with open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Dictionary
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.UnionExists

/-!
# Existence of unions without closed boundaries

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isUnion`
-/

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ}

/-- Disjoint unions of families of surfaces exist. -/
theorem exists_isUnion (X : SurfaceFamily α α' n) (Y : SurfaceFamily β β' n) :
    ∃ (Z : SurfaceFamily (α.union β) (α'.union β') n) (i : _) (j : _), IsUnion X Y Z i j :=
  let a : OpenBoundary L := ⟨α, X.numClosed_in⟩
  let a' : OpenBoundary L := ⟨α', X.numClosed_out⟩
  let b : OpenBoundary L := ⟨β, Y.numClosed_in⟩
  let b' : OpenBoundary L := ⟨β', Y.numClosed_out⟩
  let ⟨Z, i, j, h⟩ := OpenClosedFamily.exists_isUnion (X.toOpenClosed (α := a) (β := a'))
    (Y.toOpenClosed (α := b) (β := b'))
  ⟨Z.toOpen (α := a.union b) (β := a'.union b'), i, j,
    (OpenClosedFamily.isUnion_toOpen_iff (α := a) (α' := a') (β := b) (β' := b')).2 h⟩

end StatementNotions.OpenModuli.SurfaceFamily
