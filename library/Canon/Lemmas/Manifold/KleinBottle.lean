/-
The Klein bottle as a closed surface over the half-plane.
-/
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.MappingTorus.Thickening

/-!
# The Klein bottle over the half-plane

The mapping torus of the reflection `z ↦ z⁻¹` of the circle, charted over the half-plane as the
surfaces with boundary of this library are, is a closed surface without an orientation.

## Main definitions

* `Manifold.CircleOverHalfSpace`: the circle, charted over the half-line, with its reflection
  `Manifold.CircleOverHalfSpace.reflection`.
* `Manifold.KleinBottle`: the Klein bottle, the quotient of `S¹ × ℝ` by the identifications
  `(z, t) ∼ (z⁻¹, t + 1)`, charted over the half-plane.

## Main results

* `Manifold.KleinBottle.not_isOrientable`: the Klein bottle is not orientable.
* `Manifold.KleinBottle.boundary_eq_empty`, `Manifold.KleinBottle.compactSpace`,
  `Manifold.KleinBottle.t2Space`: it is a closed surface.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

/-! ### The circle over the half-line -/

/-- The circle, charted over the half-line: a closed curve. -/
abbrev CircleOverHalfSpace : Type :=
  OverHalfSpace 1 Circle

namespace CircleOverHalfSpace

/-- The identity map from the circle onto the circle charted over the half-line, as a
diffeomorphism. -/
def ofCircle : Circle ≃ₘ^∞⟮𝓡 1, 𝓡∂ 1⟯ CircleOverHalfSpace :=
  OverHalfSpace.diffeomorph 1 Circle ∞

/-- The counterclockwise orientation of the circle charted over the half-line. -/
def orientation : Orientation (𝓡∂ 1) CircleOverHalfSpace :=
  OverHalfSpace.orientation 1 Surface.circleOrientation

/-- The identification of the circle with the circle charted over the half-line carries the
counterclockwise orientation to the counterclockwise orientation. -/
theorem preserves_ofCircle : Surface.circleOrientation.Preserves orientation ofCircle :=
  ModelChange.preserves_equiv _ _ _

/-- The reflection `z ↦ z⁻¹` of the circle charted over the half-line, as a diffeomorphism. -/
def reflection : CircleOverHalfSpace ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ CircleOverHalfSpace :=
  (ofCircle.symm.trans circleInversion).trans ofCircle

/-- The reflection sends the point `z` of the circle to `z⁻¹`. -/
theorem reflection_ofCircle (z : Circle) : reflection (ofCircle z) = ofCircle z⁻¹ := rfl

/-- The reflection of the circle charted over the half-line reverses its orientation. -/
theorem reverses_reflection : orientation.Reverses orientation reflection := by
  have h1 : orientation.Preserves Surface.circleOrientation ofCircle.symm :=
    preserves_ofCircle.diffeomorph_symm
  have h2 : Surface.circleOrientation.Preserves (-Surface.circleOrientation) circleInversion :=
    Surface.reverses_circleOrientation_inv
  have h3 : (-Surface.circleOrientation).Preserves (-orientation) ofCircle :=
    Orientation.preserves_neg_neg_iff.2 preserves_ofCircle
  exact Orientation.Preserves.diffeomorph_trans (Orientation.Preserves.diffeomorph_trans h1 h2) h3

/-- The reflection of the circle charted over the half-line does not preserve its
orientation. -/
theorem not_preserves_reflection : ¬ orientation.Preserves orientation reflection := fun h =>
  (h (ofCircle 1)).not_neg (reverses_reflection (ofCircle 1))

end CircleOverHalfSpace

/-! ### The Klein bottle -/

/-- The bijection of coordinates `(s; t) ↦ (s, t)` used to chart the Klein bottle over the
half-plane. -/
def kleinCoord : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv

/-- The coordinate `0` of the first factor is the coordinate `0` of the Klein bottle. -/
theorem kleinCoord_inl_zero : kleinCoord (Sum.inl 0) = 0 := rfl

/-- The Klein bottle: the quotient of `S¹ × ℝ` by the identifications `(z, t) ∼ (z⁻¹, t + 1)`,
the mapping torus of the reflection of the circle, charted over the half-plane.  It is a closed
surface which is not orientable. -/
abbrev KleinBottle : Type :=
  HalfSpaceProdRealOverHalfSpace kleinCoord kleinCoord_inl_zero
    (MappingTorusB CircleOverHalfSpace.reflection.toHomeomorph)

namespace KleinBottle

/-- The identity map from the mapping torus of the reflection of the circle, with the smooth
structure pushed forward from `S¹ × ℝ`, onto the Klein bottle charted over the half-plane, as a
diffeomorphism. -/
def ofMappingTorus : MappingTorusB CircleOverHalfSpace.reflection.toHomeomorph
    ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ KleinBottle :=
  HalfSpaceProdRealOverHalfSpace.diffeomorph kleinCoord kleinCoord_inl_zero
    (MappingTorusB CircleOverHalfSpace.reflection.toHomeomorph) ∞

/-- The quotient map from the product of the circle and the line onto the Klein bottle. -/
def proj (p : CircleOverHalfSpace × ℝ) : KleinBottle :=
  ofMappingTorus (MappingTorusB.mk CircleOverHalfSpace.reflection.toHomeomorph p)

/-- The quotient map presents the Klein bottle as the mapping torus of the reflection. -/
theorem isPresentation_proj :
    MappingTorusB.IsPresentation CircleOverHalfSpace.reflection.toHomeomorph proj :=
  (MappingTorusB.isPresentation_mk _).homeomorph_comp ofMappingTorus.toHomeomorph

/-- The gluing of the Klein bottle: the point `(z, t)` and the point `(z⁻¹, t + 1)` have the same
image. -/
theorem proj_reflection (x : CircleOverHalfSpace) (t : ℝ) :
    proj (CircleOverHalfSpace.reflection x, t + 1) = proj (x, t) :=
  isPresentation_proj.apply_apply_add_one x t

/-- The quotient map onto the Klein bottle is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ proj := fun p =>
  IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := KleinBottle)
    (MappingTorusB.isLocalDiffeomorph_mk CircleOverHalfSpace.reflection p)
    (ofMappingTorus.isLocalDiffeomorph _)

/-- The Klein bottle is a smooth surface over the half-plane. -/
theorem isManifold : IsManifold (𝓡∂ 2) ∞ KleinBottle := inferInstance

/-- The Klein bottle is compact. -/
theorem compactSpace : CompactSpace KleinBottle := inferInstance

/-- The Klein bottle is connected. -/
theorem connectedSpace : ConnectedSpace KleinBottle := inferInstance

/-- The Klein bottle is Hausdorff. -/
theorem t2Space : T2Space KleinBottle := inferInstance

/-- The boundary of the Klein bottle is empty. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary KleinBottle = ∅ := by
  rw [HalfSpaceProdRealOverHalfSpace.boundary_eq,
    ← IsLocalDiffeomorph.image_boundary
      (MappingTorusB.isLocalDiffeomorph_mk CircleOverHalfSpace.reflection) (by simp)
      (MappingTorusB.mk_surjective _),
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty, image_empty]

/-- The Klein bottle is not orientable: its monodromy, the reflection of the circle, reverses
the orientation of the circle. -/
theorem not_isOrientable : ¬ IsOrientableB (𝓡∂ 2) KleinBottle := by
  intro h
  exact MappingTorusB.not_isOrientable_of_reverses CircleOverHalfSpace.orientation
    CircleOverHalfSpace.reflection CircleOverHalfSpace.reverses_reflection
    ((isOrientable_congr_diffeomorph (by simp) ofMappingTorus).2 h)

end KleinBottle

end Manifold
