import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# The crystals killed at a point form a localizing subcategory

The crystals that are killed by the Whittaker character at a point of the curve form a triangulated
subcategory that is closed under coproducts.

## Main results

* `SatakeTheory.MainEquivalence.isTriangulated_killedAt`
* `SatakeTheory.MainEquivalence.isClosedUnderCoproducts_killedAt`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor Pretriangulated
open DerivedGeometry.Prestack (isStableCategory_qcoh)

open ZeroObject in
/-- An intersection of triangulated subcategories is triangulated. -/
theorem CategoryTheory.ObjectProperty.IsTriangulated.of_forall {C : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {P : ObjectProperty C} (h : ∀ X, (∀ Q : ObjectProperty C, Q.IsTriangulated →
      Q.IsClosedUnderIsomorphisms → P ≤ Q → Q X) → P X) : P.IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, h 0 fun Q _ _ _ => Q.prop_zero⟩
  isStableUnderShiftBy n := ⟨fun X hX => h _ fun Q _ _ hQ => Q.le_shift n X (hQ _ hX)⟩
  ext₂' T hT h₁ h₃ := P.le_isoClosure _ (h _ fun Q _ _ hQ =>
    Q.ext_of_isTriangulatedClosed₂ T hT (hQ _ h₁) (hQ _ h₃))

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H))) [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t) {ι : Type u} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  (D : CellDatum k H ι Λ Λ') (b : D.P.Base) (m : ι → ℤ)

/-- **What is killed at a point** is a triangulated subcategory. -/
instance isTriangulated_killedAt : (killedAt L ht D b m).IsTriangulated :=
  .of_forall fun T hT P _ c _ => by
    let Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)) :=
      fun F => IsZero ((Joint.coefficient c.point (toOrbit D b m 0 P.algebra ≫ c.hom.map).hom
        (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra))).obj F)
    have : Q.IsTriangulated := Joint.isTriangulated_isZero_coefficient _ _ _
    have : Q.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso (Functor.mapIso _ e.symm)⟩
    exact hT (Q.inverseImage (ofHalfTwisted L)) inferInstance inferInstance fun S hS => hS P _ c _

/-- It is closed under coproducts. -/
instance isClosedUnderCoproducts_killedAt [Finite ι] (J : Type u) :
    (killedAt L ht D b m).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro T ⟨hT⟩ P _ c _
    let f := toOrbit D b m 0 P.algebra
    have := c.isIso
    have h₀ : Algebra.Smooth P.algebra (MvPolynomial (D.OrbitIndex b m 0) P.algebra) :=
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
    have hf : (f ≫ c.hom.map).hom.toRingHom.Smooth :=
      (RingHom.smooth_algebraMap.2 h₀).comp (.of_bijective (f := c.hom.map.hom.toRingHom)
        (ConcreteCategory.bijective_of_isIso c.hom.map))
    have := Joint.preservesCoproducts_coefficient c.point (f ≫ c.hom.map).hom
      (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra)) hf J
    let h := (hT.toColimitPresentation.map (ofHalfTwisted L)).map (Joint.coefficient c.point
      (f ≫ c.hom.map).hom (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra)))
    exact (IsZero.iff_id_eq_zero _).2 (h.isColimit.hom_ext fun j =>
      (hT.prop_diag_obj j P _ c _).eq_of_src _ _)

end SatakeTheory.MainEquivalence

end
