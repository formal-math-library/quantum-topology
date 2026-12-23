import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Round balls

The closed ball of radius `a` about `c` in space as a collared domain, and as a bordism from the
empty surface to the sphere, parametrised by translating and scaling the unit sphere.

## Main definitions

* `Canon.Manifold.roundBall`, `Canon.Manifold.roundBallBordism`.
-/

noncomputable section

open Set Metric Module Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

variable (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a)

/-- The closed ball, collared along the radii. -/
def roundBall : CollaredDomain 2 (UnitSphere 2) where
  carrier := closedBall c a
  collarMap := RadialCollar.collarMap c (-1) a
  isCompact_carrier := isCompact_closedBall c a
  injective_collarMap := RadialCollar.injective_collarMap ha (by norm_num)
  isLocalDiffeomorph_collarMap := RadialCollar.isLocalDiffeomorph_collarMap ha (by norm_num)
  mem_carrier_iff p := by
    rw [mem_closedBall, dist_eq_norm, RadialCollar.norm_collarMap_sub ha,
      RadialCollar.radius_le_iff ha (by norm_num)]
  isOpen_diff := by
    rw [RadialCollar.image_zero ha (by norm_num)]
    rw [show closedBall c a \ {v | ‖v - c‖ = a} = ball c a by
      ext v; simp [dist_eq_norm, lt_iff_le_and_ne]]
    exact isOpen_ball

theorem val_roundBall_collar_zero (y : UnitSphere 2) :
    (roundBall c ha).val ((roundBall c ha).collar (y, 0)) =
      c + a • (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [CollaredDomain.val_collar]
  show RadialCollar.collarMap c (-1) a (y, halfLineCoord 0) = _
  rw [show halfLineCoord (0 : EuclideanHalfSpace 1) = 0 from rfl, RadialCollar.collarMap_zero]

/-- The collar reverses orientation. -/
theorem isOrientationReversing_roundBall_collar :
    IsOrientationReversing
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (roundBall c ha).orientation (roundBall c ha).collar := fun p ↦ by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := c) (σ := -1) ha (by norm_num) p
  rw [if_neg (by norm_num)] at h
  exact PreservesOrientationAt.of_comp_left (g := (roundBall c ha).val)
    (o'' := -standardOrientation 3)
    (isOrientationPreserving_neg_neg_iff.2 (roundBall c ha).isOrientationPreserving_val _) h
    (((roundBall c ha).contMDiff_val _).mdifferentiableAt (by simp))
    (((roundBall c ha).isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))

/-- The ball as a bordism from the empty surface to the sphere. -/
@[reducible]
def roundBallBordism : Bordism (ClosedOrientedManifold.empty 2) SphereCurves.sphere₂ where
  carrier := (roundBall c ha).Space
  orientation := (roundBall c ha).orientation
  inCollar := isEmptyElim
  outCollar := (roundBall c ha).collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := (roundBall c ha).isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := (roundBall c ha).isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := isOrientationReversing_roundBall_collar c ha
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simpa [Set.eq_empty_of_isEmpty] using (roundBall c ha).boundary_eq

end Canon.Manifold

end
