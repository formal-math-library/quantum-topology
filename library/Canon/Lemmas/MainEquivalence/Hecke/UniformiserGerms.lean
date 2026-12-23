import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniformizerCoordinates
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate

/-!
# Uniformisers are germs of coordinates

A uniformiser at a rational point of a smooth curve is the germ of a coordinate on an affine open
subset.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCoordinate_germ`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.MainEquivalence

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- **Uniformisers are germs of coordinates.** -/
theorem exists_isCoordinate_germ (ht : IsUniformizerAt x t) :
    ∃ (V : X.left.Opens) (hx : ratPointImage x ∈ V) (s : Γ(X.left, V)),
      IsAffineOpen V ∧ IsCoordinate X.hom s ∧ X.left.presheaf.germ V _ hx s = t := by
  obtain ⟨W, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf t
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨U, hU, hxU, hU', c, hc⟩ := CoarseFunctor.exists_coordinateSystem_of_isUniformizerAt ht
  exact ⟨U, hxU, DerivedGeometry.restrictSections X hU s, hU',
    ⟨c.basis, (c.basis_apply 0).trans (congrArg _ hc)⟩, TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩

end SatakeTheory.MainEquivalence
