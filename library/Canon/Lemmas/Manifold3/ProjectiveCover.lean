/-
The projection of the unit sphere of Euclidean four-space onto real projective three-space.
-/
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The double cover of real projective three-space by the three-sphere

Real projective three-space is the orbit space `Manifold3.SphereQuotient Quaternion.signSubgroup`
of the unit quaternions under the subgroup `{1, -1}`. This file reads its orbit projection on the
unit sphere of `EuclideanSpace ℝ (Fin 4)`, through the coordinates of a quaternion.

## Main definitions and results

* `Manifold3.projectiveCover`: the projection of the unit sphere of Euclidean four-space onto
  real projective three-space.
* `Manifold3.projectiveCover_eq_iff`: two points have the same image exactly when they are equal
  or opposite.
* `Manifold3.contMDiff_projectiveCover`, `Manifold3.isOpenMap_projectiveCover`,
  `Manifold3.projectiveCover_surjective`: the projection is analytic, open and surjective.
* `Manifold3.projectiveOrientation`, `Manifold3.preserves_projectiveCover`: the orientation of
  real projective three-space to which the projection carries the standard orientation of the
  sphere.
-/

open Metric Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The projection of the unit sphere of Euclidean four-space onto real projective three-space,
the orbit space of the unit quaternions under `{1, -1}`: a point goes to the class of the
quaternion with its coordinates. -/
def projectiveCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SphereQuotient Quaternion.signSubgroup :=
  SphereQuotient.mk Quaternion.signSubgroup (Quaternion.unitSphereHomeomorph.symm x)

theorem projectiveCover_def (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    projectiveCover x =
      SphereQuotient.mk Quaternion.signSubgroup (Quaternion.unitSphereHomeomorph.symm x) :=
  rfl

/-- The coordinates of the opposite quaternion are the opposite coordinates. -/
theorem unitSphereHomeomorph_symm_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Quaternion.unitSphereHomeomorph.symm (-x) = -Quaternion.unitSphereHomeomorph.symm x := by
  apply Quaternion.unitSphereHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [Quaternion.coe_unitSphereHomeomorph, coe_neg_sphere, coe_neg_sphere, map_neg,
    ← Quaternion.coe_unitSphereHomeomorph, Homeomorph.apply_symm_apply]

/-- Two points of the sphere have the same image in real projective three-space exactly when
they are equal or opposite. -/
theorem projectiveCover_eq_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    projectiveCover x = projectiveCover y ↔ y = x ∨ y = -x := by
  rw [projectiveCover_def, projectiveCover_def, SphereQuotient.mk_signSubgroup_eq_mk_iff,
    ← unitSphereHomeomorph_symm_neg, Quaternion.unitSphereHomeomorph.symm.injective.eq_iff,
    Quaternion.unitSphereHomeomorph.symm.injective.eq_iff]

/-- Opposite points of the sphere have the same image in real projective three-space. -/
theorem projectiveCover_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    projectiveCover (-x) = projectiveCover x :=
  (projectiveCover_eq_iff.2 (Or.inr rfl)).symm

/-- The projection onto real projective three-space is continuous. -/
theorem continuous_projectiveCover : Continuous projectiveCover :=
  (SphereQuotient.continuous_mk _).comp Quaternion.unitSphereHomeomorph.symm.continuous

/-- The projection onto real projective three-space is surjective. -/
theorem projectiveCover_surjective : Function.Surjective projectiveCover :=
  (SphereQuotient.mk_surjective _).comp Quaternion.unitSphereHomeomorph.symm.surjective

/-- The projection onto real projective three-space is an open map. -/
theorem isOpenMap_projectiveCover : IsOpenMap projectiveCover :=
  (SphereQuotient.isOpenMap_mk _).comp Quaternion.unitSphereHomeomorph.symm.isOpenMap

/-- The projection onto real projective three-space is a quotient map. -/
theorem isQuotientMap_projectiveCover : Topology.IsQuotientMap projectiveCover :=
  isOpenMap_projectiveCover.isQuotientMap continuous_projectiveCover projectiveCover_surjective

/-- A subset of the sphere that is invariant under the antipodal map is the full preimage of
its image in real projective three-space. -/
theorem projectiveCover_mem_image_iff {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : ∀ x, x ∈ S → -x ∈ S) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    projectiveCover x ∈ projectiveCover '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases projectiveCover_eq_iff.1 hxy with rfl | rfl
    · exact hy
    · exact hS _ hy
  · exact fun h => mem_image_of_mem _ h

/-- The projection onto real projective three-space is analytic. -/
theorem contMDiff_projectiveCover : ContMDiff (𝓡 3) (𝓡 3) ω projectiveCover :=
  (SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup).contMDiff.comp
    Quaternion.contMDiff_unitSphereHomeomorph_symm

/-- The orientation of real projective three-space to which the orbit projection carries the
orientation of the unit quaternions given by their coordinates. -/
def projectiveOrientation :
    Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
  (SphereQuotient.existsUnique_preserves_mk Quaternion.signSubgroup
    Quaternion.sphereOrientation).exists.choose

theorem preserves_mk_projectiveOrientation :
    Quaternion.sphereOrientation.Preserves projectiveOrientation
      (SphereQuotient.mk Quaternion.signSubgroup) :=
  (SphereQuotient.existsUnique_preserves_mk Quaternion.signSubgroup
    Quaternion.sphereOrientation).exists.choose_spec

/-- The coordinate map of the unit quaternions, as a diffeomorphism. -/
def unitSphereDiffeomorph :
    sphere (0 : ℍ[ℝ]) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Quaternion.unitSphereHomeomorph.toEquiv
  contMDiff_toFun := Quaternion.contMDiff_unitSphereHomeomorph.of_le (by simp)
  contMDiff_invFun := Quaternion.contMDiff_unitSphereHomeomorph_symm.of_le (by simp)

/-- The projection of the unit sphere of Euclidean four-space onto real projective three-space
carries the standard orientation of the sphere to `Manifold3.projectiveOrientation`. -/
theorem preserves_projectiveCover :
    (Manifold.sphereOrientation 3).Preserves projectiveOrientation projectiveCover := by
  have h1 : Quaternion.sphereOrientation.Preserves (Manifold.sphereOrientation 3)
      unitSphereDiffeomorph :=
    Manifold.Orientation.preserves_comap _ _ _ _
  have h2 := h1.diffeomorph_symm
  intro x
  exact (preserves_mk_projectiveOrientation _).comp (h2 x)
    (((SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup).contMDiff _).mdifferentiableAt
      (by simp))
    ((Quaternion.contMDiff_unitSphereHomeomorph_symm x).mdifferentiableAt (by simp))

end Manifold3

end
