/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.Cohomology.CentralExtension

/-!
# Lifts of the rotation of loops

The circle acts on the loops of a Lie group by rotation. Positive energy is defined by an action of
the circle on a circle extension of the loop group that lies over this one. Such a lift is not
unique, for example if the group is a circle, so it is part of the data.

## Main definitions

* `ComplementaryLemmas.LoopRotation`: lifts of the rotation of loops to a circle extension.
* `ComplementaryLemmas.LoopRotation.ofLevel`: the lift of the central extension at a level.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] {E : Type*} [Group E] [TopologicalSpace E]

/-- A lift of the rotation of loops to the circle extension `E` of the loop group: the circle acts
continuously on `E` by automorphisms which lie over the rotations of loops and fix the central
circle. -/
structure LoopRotation (S : GroupExtension Circle E (LoopGroup I G)) where
  /-- The automorphisms of `E`. -/
  rotation : Circle →* MulAut E
  continuous_rotation : Continuous fun p : Circle × E => rotation p.1 p.2
  rightHom_rotation : ∀ (w : Circle) (e : E) (z : Circle),
    S.rightHom (rotation w e) z = S.rightHom e (w⁻¹ * z)
  rotation_inl : ∀ w z : Circle, rotation w (S.inl z) = S.inl z

/-- The lift of the rotation to the central extension at a level. -/
def LoopRotation.ofLevel [IsTopologicalGroup E] {l : ℕ} (L : LoopGroup.CentralExtension I G l E) :
    LoopRotation L.toGroupExtension where
  rotation := L.rotation
  continuous_rotation := L.continuous_rotation
  rightHom_rotation := L.rightHom_rotation
  rotation_inl := L.rotation_inl

end ComplementaryLemmas

end
