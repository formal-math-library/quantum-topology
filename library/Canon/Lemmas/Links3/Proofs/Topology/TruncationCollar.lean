/-
The collar of the truncation surface of an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Collar
import Canon.Published3.Topology.Collar

/-!
# The collar of the truncation surface

In an ideal triangulation the map that lowers the points of the truncation surface into the
truncated tetrahedra is a collar of width `1 / 6` of the surface.

## Main definitions

* `Published3.Links.Topology.truncationCollar`: the map as a collar.

## Main results

* `Published3.Links.Topology.collar_eq_toFun`: the map of the collar is the lowering.
* `Published3.Links.Topology.collarHomeomorph_eq`: the homeomorphism onto the image is the one of
  the collar.
-/

open SpineCalculus.Peripheral TuraevViro

namespace Published3.Links.Topology

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)

/-- The map that lowers the points of the truncation surface is a **collar** of width `1 / 6`. -/
noncomputable def truncationCollar : Published3.Collar T.truncationSurface (1 / 6) where
  toFun := collar hI
  pos := by norm_num
  isOpenEmbedding := isOpenEmbedding_collar hI
  apply_zero := collar_zero hI

/-- The map that lowers the points of the truncation surface is the map of a collar of width
`1 / 6`. -/
theorem collar_eq_toFun : collar hI = (truncationCollar hI).toFun :=
  rfl

/-- The homeomorphism from the truncation surface times an interval onto the image of the lowering
is the homeomorphism of the collar. -/
theorem collarHomeomorph_eq : collarHomeomorph hI = (truncationCollar hI).homeomorph :=
  Homeomorph.ext fun _ => rfl

end Published3.Links.Topology
