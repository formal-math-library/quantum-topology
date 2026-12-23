import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Published5.StringNet.Collars

/-!
# The plane as a surface without boundary circles

## Main definitions and results

* `Published5.StringNet.plane`: the counterclockwise orientation of the plane.
* `Published5.StringNet.isEmbeddedDisc_plane`: affine maps of positive determinant are discs.
* `Published5.StringNet.noCollars`: the plane has no boundary circles.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

namespace Published5.StringNet

/-- The counterclockwise orientation of the plane. -/
def plane : SurfaceOrientation ℂ where
  charts := {OpenPartialHomeomorph.refl ℂ}
  subset_maximalAtlas := by
    rintro e rfl
    exact StructureGroupoid.subset_maximalAtlas _ (by simp [chartedSpaceSelf_atlas])
  exists_chart x := ⟨_, rfl, mem_univ x⟩
  compatible := by
    rintro e rfl e' rfl x -
    exact ⟨univ, univ_mem, {AffineMap.id ℝ ℂ}, by simp,
      fun y _ => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩

theorem isEmbeddedDisc_plane (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear) :
    IsEmbeddedDisc plane univ a where
  isPLMap := RimLoop.isPLMap_plane
    ((AffineMap.continuous_of_finiteDimensional a).comp continuous_subtype_val) fun _ =>
      PL.isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun _ => rfl)
  injOn := ((AffineMap.linear_injective_iff a).1
    (LinearMap.equivOfDetNeZero a.linear ha.ne').injective).injOn
  mapsTo := mapsTo_univ _ _
  positive z _ := by
    rintro e rfl -
    exact ⟨univ, univ_mem, {a}, by simpa using ha, fun y _ => ⟨a, by simp, rfl⟩⟩

/-- The plane has no boundary circles. -/
def noCollars : Collars plane Empty where
  map a := a.elim
  isSurfaceEmbedding a := a.elim
  disjoint a := a.elim
  isClosed := by simp

theorem interior_noCollars : noCollars.interior = univ := by
  simp [Collars.interior]

end Published5.StringNet
