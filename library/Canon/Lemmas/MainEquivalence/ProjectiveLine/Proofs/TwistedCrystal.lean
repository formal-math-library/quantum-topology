import Canon.Lemmas.MainEquivalence.ProjectiveLine.GeneratorMaps
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineCovectors
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.UniversalComplement
import Canon.Lemmas.MainEquivalence.ProjectiveLine.TwistedMaps

/-!
# The twisted free crystal on the product with the projective line

On the product of a smooth affine scheme with the projective line the free crystals on the charts
glue to one that has the cohomology of the line bundle of degree `-1`. It is compact, and it has no
maps to inverse images and from them. So the two adjoints of inverse image agree up to a shift.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_twistedCrystal`: the crystal.
* `SatakeTheory.CoarseFunctor.Joint.isComplement_of_isUniversalArrowTo_lineBase`: the adjoints.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LaurentPolynomial Limits Opposite Polynomial
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section

variable {R B : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {f₀ f₁ : R[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁)
  {W : Over (Spec (CommRingCat.of k))} [IsSeparated W.hom] [LocallyOfFiniteType W.hom]
  {p : W ⟶ spec k R} {i j : spec k R[X] ⟶ W} [IsOpenImmersion i.left] [IsOpenImmersion j.left]
  (hi : i ≫ p = specMap CAlgHom) (hj : j ≫ p = specMap CAlgHom)
  (sq : IsPullback (specMap f₀) (specMap f₁) i j)
  (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left)

include h hi hj sq hcov

/-- The free crystals on the charts of the projective line glue to a crystal without maps to the
inverse image of the free crystal and from it. -/
theorem exists_glued_eq_zero :
    ∃ G : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W),
      Nonempty (freeCrystal k R[X] ≅ (inverse (pointsMap i)).obj G) ∧
      Nonempty (freeCrystal k R[X] ≅ (inverse (pointsMap j)).obj G) ∧
      (∀ (n : ℤ) (f : G ⟶ ((inverse (pointsMap p)).obj (freeCrystal k R))⟦n⟧), f = 0) ∧
      ∀ (n : ℤ) (f : (inverse (pointsMap p)).obj (freeCrystal k R) ⟶ G⟦n⟧), f = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : GluedPair (inverse (pointsMap i)) (inverse (pointsMap j))
      (inverse (pointsMap (specMap f₀))) (inverse (pointsMap (specMap f₁))),
        P.CommutesWithShift := by
    exact exists_commutesWithShift sq hcov
  obtain ⟨r₀, r₁, ⟨x⟩⟩ := exists_linePresentation h hi hj P
  have := isSeparated_algSpec (CommAlgCat.of k R[X])
  have : LocallyOfFiniteType (spec k R[X]).hom :=
    locallyOfFiniteType_specOverSpec (R := .of k) (A := .of R[X])
  have (a : spec k R[X] ⟶ W) : (inverse (pointsMap a)).IsLeftAdjoint := isLeftAdjoint_inverse a
  have (a : spec k R[X] ⟶ W) : (inverse (pointsMap a)).IsTriangulated := isTriangulated_hoPull _
  have (a : spec k B ⟶ spec k R[X]) : (inverse (pointsMap a)).IsTriangulated :=
    isTriangulated_hoPull _
  let U := isFreeGenerator_crystalUnit k R[X]
  obtain ⟨_, hx₀⟩ := exists_isHorizontal_chart hi
  obtain ⟨_, hx₁⟩ := exists_isHorizontal_chart hj
  exact x.exists_eq_zero h.isGenerated_lineOperators
    ⟨U.bijective_action, U.bijective_action, (isFreeGenerator_crystalUnit k B).bijective_action,
      fun n hn => U.eq_zero (U.subsingleton n hn), fun n hn => U.eq_zero (U.subsingleton n hn)⟩ hP
    (fun n hn => U.eq_zero (hx₀.subsingleton n hn)) (fun n hn => U.eq_zero (hx₁.subsingleton n hn))

end

attribute [local instance] hasCoproducts_crystals

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- **The twisted free crystal** on the product with the projective line. -/
theorem exists_twistedCrystal :
    ∃ G : Crystals ((Scheme.schemePoints (.of k)).obj (lineProduct k R)),
      factorsFiniteSums.{u} _ G ∧
      Nonempty ((inverse (pointsMap (productChart k R 0))).obj G ≅ freeCrystal k R[X]) ∧
      (∀ N (f : (inverse (pointsMap (lineBase k R))).obj N ⟶ G), f = 0) ∧
      ∀ N (f : G ⟶ (inverse (pointsMap (lineBase k R))).obj N), f = 0 := by
  have h := isLaurentPair_toLaurentAlg (k := k) (R := R)
  have : IsScalarTower k R[X] R[T;T⁻¹] := .of_algebraMap_eq fun r => (toLaurent_C _).symm
  have : Algebra.Smooth R[X] R[T;T⁻¹] := .of_isLocalization_Away X
  have : Algebra.Smooth k R[T;T⁻¹] := .comp k R[X] R[T;T⁻¹]
  obtain ⟨G, ⟨g₀⟩, ⟨g₁⟩, h₀, h₁⟩ := exists_glued_eq_zero h (productChart_comp k R 0)
    (productChart_comp k R 1) (isPullback_specMap_productChart h) (mem_range_productChart k R)
  let P := inverse (pointsMap (lineBase k R))
  have : LocallyOfFiniteType (spec k R).hom := locallyOfFiniteType_specOverSpec (A := .of R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  have := locallySmall_crystals (spec k R)
  have : P.IsTriangulated := isTriangulated_hoPull _
  have hG : factorsFiniteSums.{u} _ G := factorsFiniteSums_of_charts fun l => by
    have hU := factorsFiniteSums_freeCrystal k R[X]
    fin_cases l
    · exact (factorsFiniteSums.{u} _).prop_of_iso g₀ hU
    · exact (factorsFiniteSums.{u} _).prop_of_iso g₁ hU
  obtain ⟨Q, adj, _⟩ := exists_rightAdjoint_inverse_lineBase k R
  have : P.IsLeftAdjoint := adj.isLeftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) P :=
    adj.leftAdjoint_preservesColimits.1
  exact ⟨G, hG, ⟨g₀.symm⟩, fun _ => eq_zero_of_generator P (fun _ => isZero_of_freeCrystal) h₁,
    fun _ => eq_zero_of_compact_generator.{u} P (fun _ => isZero_of_freeCrystal) hG
      (factorsFiniteSums_freeCrystal k R) h₀⟩

variable {k R}

/-- **The two adjoints of inverse image along a projective line agree** up to a shift. -/
theorem isComplement_of_isUniversalArrowTo_lineBase
    {F : Crystals ((Scheme.schemePoints (.of k)).obj (lineProduct k R))} {N : AffineCrystals k R}
    {c : F ⟶ (inverse (pointsMap (lineBase k R))).obj N}
    (hc : (inverse (pointsMap (lineBase k R))).IsUniversalArrowTo c) :
    (inverse (pointsMap (lineBase k R))).IsComplement c := by
  obtain ⟨G, h, h', h₁, h₂⟩ := exists_twistedCrystal k R
  exact isComplement_of_generator h h' h₁ h₂ hc

end SatakeTheory.CoarseFunctor.Joint

end
