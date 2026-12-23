/-
Eight tetrahedra glued as a cube triangulate real projective three-space.
-/
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Ptolemy.CubeDecoration
import Canon.Lemmas.Ptolemy.SixteenCellQuotient

/-!
# The cube gluing is real projective three-space

The boundary of the cross polytope modulo the antipodal map is real projective three-space and,
as a gluing, the eight tetrahedra of `Ptolemy.CubeDecoration.gluing`: a sign pattern is taken to
its differences with the last sign. So the cube gluing triangulates a closed manifold on which it
carries a decoration with non-trivial representation.

## Main definitions

* `Ptolemy.ProjectiveCube.covering`: the sixteen-cell covers the cube gluing.
* `Ptolemy.ProjectiveCube.triangulation`: the glued space is the collapse of projective space.
-/

noncomputable section

open Metric Set Topology
open scoped Quaternion Manifold

namespace Ptolemy.ProjectiveCube

/-- Real projective three-space. -/
abbrev Projective : Type := Manifold3.SphereQuotient Quaternion.signSubgroup

/-- Real projective three-space charted over the half-space. -/
abbrev ProjectiveSpace : Type := Manifold.OverHalfSpace 3 Projective

/-- The cell with the given signs and the last sign negative. -/
def cellOf (t : CubeDecoration.Cube) : SixteenCell.Cell := ![t.1, t.2.1, t.2.2, false]

/-- A cell up to a common change of all signs. -/
def classOf (T : SixteenCell.Cell) : CubeDecoration.Cube :=
  (xor (T 0) (T 3), xor (T 1) (T 3), xor (T 2) (T 3))

lemma cellOf_classOf : ∀ T, cellOf (classOf T) = T ∨ cellOf (classOf T) = fun i => !T i := by
  decide

/-- All signs changed give the opposite point. -/
lemma toQuaternion_not (T : SixteenCell.Cell) (x : stdSimplex ℝ (Fin 4)) :
    SixteenCell.toQuaternion (SixteenCell.point (fun _ => 1) ⟨fun i => !T i, x⟩) =
      ((-1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) *
        SixteenCell.toQuaternion (SixteenCell.point (fun _ => 1) ⟨T, x⟩) := by
  have e : SixteenCell.point (fun _ => 1) ⟨fun i => !T i, x⟩ =
      (-1 : ℝ) • SixteenCell.point (fun _ => 1) ⟨T, x⟩ := by
    ext i
    cases h : T i <;> simp [SixteenCell.point, SixteenCell.sgn, h]
  rw [e, SixteenCell.toQuaternion_smul, neg_one_smul]
  exact (neg_one_mul _).symm

/-- The sixteen-cell covers the cube gluing, with the antipodal map as its only symmetry. -/
def covering : SixteenCell.Covering (fun _ => 1) Quaternion.signSubgroup CubeDecoration.gluing where
  orbit := classOf
  lift := cellOf
  orbit_lift := by decide
  exists_turn hq T := by
    rcases Quaternion.mem_signSubgroup_iff.1 hq with rfl | rfl
    · exact ⟨T, rfl, fun _ => (one_mul _).symm⟩
    · exact ⟨fun i => !T i, by revert T; decide, toQuaternion_not T⟩
  exists_lift T := by
    rcases cellOf_classOf T with h | h
    · exact ⟨1, one_mem _, fun x => by rw [h]; exact (one_mul _).symm⟩
    · exact ⟨-1, Quaternion.mem_signSubgroup_iff.2 (Or.inr rfl), fun x => by
        rw [h]; exact toQuaternion_not T x⟩
  partner_orbit := by decide
  vertexMap_orbit _ _ := by simp [SixteenCell.gluing, CubeDecoration.gluing]

/-- The cube gluing triangulates the collapse of projective space. -/
def triangulation : CubeDecoration.gluing.space ≃ₜ BoundaryCollapse ProjectiveSpace :=
  covering.triangulation

/-- Projective space over the half-space has no cone points. -/
lemma conePoints_subset (S : Set (BoundaryCollapse ProjectiveSpace)) :
    BoundaryCollapse.conePoints ProjectiveSpace ⊆ S := by
  simp [SixteenCell.conePoints_eq_empty]

end Ptolemy.ProjectiveCube

end
