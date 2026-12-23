/-
The gluing of the figure-eight knot complement with its vertex kept.
-/
import Canon.Lemmas.ThreeDIndex.Models

/-!
# The coned figure-eight triangulation

The gluing of the figure-eight knot complement without truncation: the cusp is coned off to a
point, so that no vertex is ideal and there is no boundary.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples

/-- The figure-eight gluing with the vertex kept. -/
abbrev conedFigureEight :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => False) where
  Tet := Bool
  Face := Fin 4
  side := figureEightSide
  perm := figureEightPerm
  perm_apex := by decide
  ideal := fun _ _ => False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end TuraevViro.GluedTetrahedra.IndexExamples

end
