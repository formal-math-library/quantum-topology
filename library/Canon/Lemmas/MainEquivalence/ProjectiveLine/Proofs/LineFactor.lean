import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorFactors
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.TwistedCrystal

/-!
# Isolated covectors along the projective line

The two adjoints of inverse image along the product with the projective line agree up to a shift. So
the projection from the product sees isolated covectors.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.seesIsolatedCovectors_projectiveLine`: products with smooth affine
  schemes that have coordinates.
* `SatakeTheory.CoarseFunctor.Joint.isCovectorFactor_projectiveLine`: all products.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LaurentPolynomial Polynomial TensorProduct

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {B : Type u} [CommRing B]
  [Algebra k B] [Algebra.Smooth k B] {n : ℕ} (c : CoordinateSystem k B (Fin n))

include c in
/-- **Isolated covectors along the projective line.** -/
theorem seesIsolatedCovectors_projectiveLine :
    SeesIsolatedCovectors (pointsMap (productProjection (spec k B) (projectiveLine k).hom)) := by
  intro A _ _ _ G N η α β hη hα K _ _ _ χ y ξ hfin
  obtain ⟨y, rfl⟩ := exists_specMap (y : spec k K ⟶ spec k B)
  have : IsScalarTower k B[X] B[T;T⁻¹] := .of_algebraMap_eq fun r => (toLaurent_C _).symm
  have : Algebra.Smooth k B[T;T⁻¹] :=
    have : Algebra.Smooth B[X] B[T;T⁻¹] := .of_isLocalization_Away X
    Algebra.Smooth.comp k B[X] B[T;T⁻¹]
  have hL := isLaurentPair_toLaurentAlg (k := k) (R := B)
  have sq := isPullback_specMap_productChart hL
  let p := productProjection (spec k B) (projectiveLine k).hom
  have hi (l : Fin 2) : productChart k B l ≫ p = specMap CAlgHom := productChart_comp k B l
  have := isSeparated_algSpec (CommAlgCat.of k B)
  have : LocallyOfFiniteType (spec k B).hom :=
    locallyOfFiniteType_specOverSpec (R := .of k) (A := .of B)
  have : IsSeparated (lineProduct k B).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst _ _ ≫ (spec k B).hom))
  have : LocallyOfFiniteType (lineProduct k B).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst _ _ ≫ (spec k B).hom))
  have h₀ := finite_lineValues c (hi 0) α χ ξ hfin
  have h₁ := finite_lineValues c (hi 1) α χ ξ hfin
  have h₂ := exists_mem_primes_iff c hL (hi 0) (hi 1) sq (mem_range_productChart k B) α h₀ h₁
  refine (isCharacteristic_specMap_iff c χ ξ β).trans (Iff.trans ?_ (h₂.trans
    (characteristicPoints_nonempty_iff c (hi 0) α χ ξ (hi 1) (mem_range_productChart k B)).symm))
  obtain ⟨P, -⟩ : ∃ P : Triangulated.GluedPair (inverse (pointsMap (productChart k B 0)))
      (inverse (pointsMap (productChart k B 1))) (inverse (pointsMap (specMap _)))
        (inverse (pointsMap (specMap _))), P.CommutesWithShift := by
    exact exists_commutesWithShift sq (mem_range_productChart k B)
  have := isSeparated_algSpec (CommAlgCat.of k B[X])
  have : LocallyOfFiniteType (spec k B[X]).hom :=
    locallyOfFiniteType_specOverSpec (R := .of k) (A := .of B[X])
  have (l : Fin 2) : (inverse (pointsMap (productChart k B l))).IsLeftAdjoint :=
    isLeftAdjoint_inverse _
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  let Φ := c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a) A
  let ρ := (inverse (pointsMap p)).mapRight (D := differentialOperators k B)
    ((isFreeGenerator_crystalUnit k B).action (k := k))
  have key (d : ℤ) := (primes_eq_of_isComplement_inverse hL (fun _ => rfl) (hi 0) (hi 1) P
    ((isComplement_of_isUniversalArrowTo_lineBase hη).shift d) (α := translateAction α d)
    (β := translateAction β d)
    (fun a => Functor.shift_comp_eq (hα a) d) Φ).trans ((ActionHom.primes_translate
      (D := differentialOperators k B) Φ (translateAction α d) ρ 1 1).trans
        (ActionHom.primes_translate (D := differentialOperators k B) Φ α ρ d (1 + 1)))
  refine ⟨fun ⟨d, hd⟩ => ⟨_, (key d).subset hd⟩, fun ⟨d, hd⟩ => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ e, d = e + (1 + 1) := ⟨d - 2, by ring⟩
  exact ⟨d, (key d).superset hd⟩

variable (k) in
/-- **The projective line is a covector factor.** -/
theorem isCovectorFactor_projectiveLine : IsCovectorFactor (projectiveLine k).hom :=
  .of_affine fun _ _ _ _ _ c => seesIsolatedCovectors_projectiveLine c

end SatakeTheory.CoarseFunctor.Joint

end
