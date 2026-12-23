import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted

/-!
# Covectors of half-twisted crystals

Half-twisted crystals on a prestack are crystals on the gerbe of square roots of a line. The gerbe
has the covectors of the prestack, so the covectors of a half-twisted crystal, on which an algebra
acts, are covectors of the prestack.

## Main definitions

* `SatakeTheory.MainEquivalence.rootCovector`: covectors of the gerbe of square roots.
* `SatakeTheory.MainEquivalence.IsCovectorOf`: the covectors of a half-twisted crystal.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.of_isMap`: subfields.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement

namespace SatakeTheory.MainEquivalence

/-- A covector at the point beneath a square root of a line is one of the gerbe of square roots. -/
def rootCovector {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}
    {P : SquareRootPoint L} (ξ : Covector P.point) : Covector (X := squareRootGerbe L) P where
  toFun _ g := ξ.toFun g.point
  map_comp _ _ m g D := ξ.map_comp m.point g.point D

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X} {A : Type u} [CommRing A] [Algebra k A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {x y : X.obj}

variable (α) in
/-- **Covectors of a half-twisted crystal** on which an algebra acts, at a point with values in a
field: over a larger field to which the algebra maps, and at a square root of the line, they are
covectors of the crystal on the gerbe. -/
def IsCovectorOf (ξ : Covector x) : Prop :=
  ∃ (P : SquareRootPoint L) (u : x ⟶ P.point) (ξ' : Covector P.point)
    (_ : IsDomain ((squareRootGerbe L).p.obj P)) (χ : A →ₐ[k] (squareRootGerbe L).p.obj P),
    IsField (X.p.obj P.point) ∧ ξ.IsMap u ξ' ∧
      CoarseFunctor.Joint.IsCharacteristic α χ (rootCovector ξ')

/-- A covector over a subfield belongs to a crystal if it does over the field. -/
theorem IsCovectorOf.of_isMap {ξ : Covector x} {ξ' : Covector y} (h : IsCovectorOf α ξ') {u : x ⟶ y}
    (hu : ξ.IsMap u ξ') : IsCovectorOf α ξ := by
  obtain ⟨P, v, ξ'', _, χ, hP, hv, h⟩ := h
  exact ⟨P, u ≫ v, ξ'', inferInstance, χ, hP, hu.comp hv, h⟩

end SatakeTheory.MainEquivalence

end
