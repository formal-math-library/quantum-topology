import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowShift
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsCompact
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasCorepresenting
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BunUnipotentAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientCorepresented
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe

/-!
# The vacuum coefficient and its properties

Twisted cohomology along a map from `Bun_{N,F}` to the gerbe of square roots of a line on `Bun_G`
exists on half-twisted crystals, for every exponential crystal.  Maps out of the untwisted
exponential sheaf are computed on an atlas, an affine space, where that sheaf is compact and a shift
of a sheaf with the unit as values; the universal arrow from it to pullback from the gerbe gives the
coefficient, linear over complexes, preserving colimits and corepresented by a compact object.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.

## Main results

* `SatakeTheory.CoarseFunctor.coefficient_clauses`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry ClassicalLanglands HopfAlgebra SSet
  LanglandsStatement DerivedGeometry InfinityCat
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace SatakeTheory.CoarseFunctor

/-- **Twisted cohomology on `Bun_{N,F}` exists, is linear, preserves colimits and is corepresented
by a compact object.** -/
theorem coefficient_clauses {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    {L : StackLine (bunStack C P.ambientGroup)} {F : SchemeTorsor P.torusGroup C}
    (f : (bunUnipotentStack P C F).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (χ : (bunUnipotentStack P C F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) (d : ℤ) :
    let pStar : (halfTwisted L : SSet.{u + 1}) ⟶
        Prestack.QCoh (bunUnipotentStack P C F).deRham :=
      (halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap f)
    let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e
    (∃ coeff, IsTwistedCohomology pStar expChar d coeff) ∧
    ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
      IsTwistedCohomology pStar expChar d coeff →
      IsVectLinear coeff ∧ SSet.PreservesSmallColimits.{u} coeff ∧
        IsCompactlyCorepresented coeff := by
  intro pStar expChar
  have := quasicategory_dgAlgebra k
  refine coefficient_clauses_bunUnipotent (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG C L) hG
    P C F _ he _ _ fun x' w y hx hw hy => ?_
  obtain ⟨n, a₀, e₀, _, hHE⟩ := exists_atlasPullback_bunUnipotent hG P C F
  let Y := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
  have : LocallyOfFiniteType Y.hom :=
    locallyOfFiniteType_algSpec (CommAlgCat.of k (MvPolynomial (Fin n) k))
  have : IsSeparated Y.hom := isSeparated_algSpec (CommAlgCat.of k (MvPolynomial (Fin n) k))
  let h := ClassicalPrestack.pointFunctor (bunUnipotentStack P C F) e₀
  obtain ⟨hshift, -, hdual, hval⟩ := he.1.untwisted_pullback (ClassicalPrestack.deRhamMap h)
    (ClassicalPrestack.deRhamMap χ) hx hw hy
  obtain ⟨B₀, η₀, hη₀⟩ := exists_isUniversalArrow_deRhamMap_gerbeBun hG C L n
    (BasedFunctor.comp h f) _ hval
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (schemePointsPrestack Y).deRham).quasicategory
  obtain ⟨B, η, -, hη⟩ := IsUniversalArrow.exists_of_isShift (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh _) (Prestack.preservesSmallColimits_underlyingPullback_field _)
    hη₀ hshift
  exact ⟨B, Prestack.exists_isUniversalArrow_isCardinalCompact_of_atlas
    (ClassicalPrestack.deRhamMap h) (ClassicalPrestack.deRhamMap f)
    (Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable _ hHE
      (isDualisable_untwist hx hw hy))
    (isCardinalCompact_of_isDualisable_schemeDeRham (X := Y) (𝟙 _) (isEquivalence_toAnimated k)
      hdual) ⟨η, hη⟩⟩

end SatakeTheory.CoarseFunctor

end
