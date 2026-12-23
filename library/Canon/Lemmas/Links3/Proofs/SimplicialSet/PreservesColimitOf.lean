/-
Preservation of the colimit of a diagram: the version of the proofs is the official one.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Published3.SimplicialSet.PreservesColimitOf

/-!
# Preservation of the colimit of a diagram

The proofs describe colimit cocones by cylinders. A map preserves the colimits of a diagram in this
sense, `SSet.PreservesColimitOf`, exactly when it does in the official one,
`Published3.PreservesColimitOf`.
-/

universe u

open CategoryTheory

namespace Published3.Links.PreservesColimitOf

/-- The two notions agree, for all maps and diagrams of simplicial sets. -/
theorem preservesColimitOf_iff {K X Y : SSet.{u}} (g : X ⟶ Y) (d : K ⟶ X) :
    SSet.PreservesColimitOf g d ↔ Published3.PreservesColimitOf d g := by
  simp only [SSet.PreservesColimitOf, Published3.PreservesColimitOf,
    InfinityCat.isColimitCocone_iff_isColimitCylinder]

end Published3.Links.PreservesColimitOf
