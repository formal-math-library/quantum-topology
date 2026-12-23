import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CarriedFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExchangedFactors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients

/-!
# Coefficients in the two factors of a product, from charts

Let a group be a product.  The vacuum coefficients of the factors are maps from sheaves on charts of
the stacks of bundles.  So they give coefficients of crystals for the product, with values in those
for the other factor.  If these carry the colours, then the Langlands functors take them to direct
images of sheaves on local systems.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.nonempty_iso_directImage`: one factor.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_factorFunctors_of_isRootProduct`,
  `SatakeTheory.MainEquivalence.LanglandsDatum.exists_factorFunctors_of_isMapsAlong`: both factors,
  with their exterior products, in either order.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat InfinityCat.Operators
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
  HopfAlgebra SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.OneLabel (mapTimes)
open _root_.MainEquivalence (representationRestriction)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong)

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  {D : LanglandsDatum X P Pd} {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}

include hG hGd hG₁ hGd₁

/-- **Langlands functors take a functor that carries colours and coefficients to direct images.** -/
theorem nonempty_iso_directImage {q : D.BG ⟶ D₁.BG} {R : D.Sheaves ⥤ D₁.Sheaves}
    (adj : hoPull (localSystemsMap X q) ⊣ R)
    {κ : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₁.L}
    (hκ : CarriesColours (representationRestriction X q ≫ D.S) D₁.S κ)
    (hκc : AreNaturallyEquivalent (κ ≫ D₁.coeff) D.coeff) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted D.L)
      (isStableCategory_halfTwisted D₁.L) κ ⋙ D₁.functor ≅ D.functor ⋙ R) :=
  nonempty_iso_comp_directImage hG₁ hG hGd₁ D₁.isClassifyingStack D₁.isSatakeMap D.isSatakeMap
    (isCompactlyCorepresented_of_isVacuumCoefficient hG₁ D₁.isVacuumCoefficient)
    D₁.hasLanglandsLaws hκ hκc hGd D.isClassifyingStack
    (isCompactlyCorepresented_of_isVacuumCoefficient hG D.isVacuumCoefficient)
    D.hasLanglandsLaws adj

include hG₂ hGd₂

variable [Quasicategory (DGAlgebra k)] {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {q₁ : D.BG ⟶ D₁.BG}
  (hq₁ : IsInducedClassifyingMap π₁ D.η D₁.η q₁) {q₂ : D.BG ⟶ D₂.BG}
  (hq₂ : IsInducedClassifyingMap π₂ D.η D₂.η q₂) {Z₁ Z₂ : ClassicalPrestack k}
  (hZ₁ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z₁.deRham))
  {ρ₁ : Z₁.toBasedCategory ⥤ᵇ (squareRootGerbe D₁.L).toBasedCategory}
  {ρ₂ : Z₂.toBasedCategory ⥤ᵇ (squareRootGerbe D₂.L).toBasedCategory}
  {x₁ ε₁ : (QCoh Z₁.deRham : SSet.{u + 1}) _⦋0⦌}
  (hε₁ : IsTensorWith x₁ (SSet.const ε₁ : Δ[0] ⟶ QCoh Z₁.deRham)
    (SSet.const (structureSheaf Z₁.deRham))) {ε₂ : (QCoh Z₂.deRham : SSet.{u + 1}) _⦋0⦌}
  {B₂ : (QCoh (squareRootGerbe D₂.L).deRham : SSet.{u + 1}) _⦋0⦌}
  {η₂ : hoObj ε₂ ⟶ (sheafPullback (deRhamMap ρ₂)).obj (hoObj B₂)}
  (hη₂ : (sheafPullback (deRhamMap ρ₂)).IsUniversalArrowTo η₂)
  (hc₁ : IsMapsAlong (toPoint _) ε₁ ((halfTwisted D₁.L).ι ≫ underlyingPullback (deRhamMap ρ₁))
    D₁.coeff)
  (hc₂ : IsMapsAlong (toPoint _) ε₂ ((halfTwisted D₂.L).ι ≫ underlyingPullback (deRhamMap ρ₂))
    D₂.coeff)
  {κ₁ : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₁.L}
  {κ₂ : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₂.L}
  (hcol₁ : CarriesColours (representationRestriction X q₁ ≫ D.S) D₁.S κ₁)
  (hcol₂ : CarriesColours (representationRestriction X q₂ ≫ D.S) D₂.S κ₂)
  (hcoeff₁ : AreNaturallyEquivalent (κ₁ ≫ D₁.coeff) D.coeff)
  (hcoeff₂ : AreNaturallyEquivalent (κ₂ ≫ D₂.coeff) D.coeff)

include hq₁ hq₂ hZ₁ hε₁ hη₂ hc₁ hc₂ hcol₁ hcol₂ hcoeff₁ hcoeff₂

/-- **The coefficients in the two factors of a product**, for products `x` of roots of the
determinant lines of the factors. -/
theorem exists_factorFunctors_of_isRootProduct {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {x : ((squareRootGerbe D₁.L).prod (squareRootGerbe D₂.L)).toBasedCategory ⥤ᵇ
      (squareRootGerbe D.L).toBasedCategory} (h : IsRootProduct hm x)
    (hκ₁ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe D₁.L) Z₂))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe D₁.L) Z₂))).app _ ε₂)
      ((halfTwisted D.L).ι ≫ underlyingPullback
        (deRhamMap ((mapTimes (squareRootGerbe D₁.L) ρ₂).comp x))) (κ₁ ≫ (halfTwisted D₁.L).ι))
    (hκ₂ : IsMapsAlong (deRhamMap (prodSnd Z₁ (squareRootGerbe D₂.L)))
      ((underlyingPullback (deRhamMap (prodFst Z₁ (squareRootGerbe D₂.L)))).app _ ε₁)
      ((halfTwisted D.L).ι ≫ underlyingPullback
        (deRhamMap ((timesMap ρ₁ (squareRootGerbe D₂.L)).comp x))) (κ₂ ≫ (halfTwisted D₂.L).ι)) :
    ∃ E : FactorFunctors π₁ π₂ D D₁ D₂, E.q₁ = q₁ ∧ E.q₂ = q₂ ∧
      E.κ₁ = StableHomotopy.map _ _ κ₁ ∧ E.κ₂ = StableHomotopy.map _ _ κ₂ := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k Hd₁ := hGd₁.1
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have hL := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  obtain ⟨R₁, ⟨adj₁⟩⟩ := exists_hoPull_adjunction
    (isPerfectArtinStack_localSystems (X := X) hGd₁ D₁.isClassifyingStack) hL (localSystemsMap X q₁)
  obtain ⟨R₂, ⟨adj₂⟩⟩ := exists_hoPull_adjunction
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack) hL (localSystemsMap X q₂)
  obtain ⟨i₁⟩ := nonempty_iso_directImage hG hGd hG₁ hGd₁ adj₁ hcol₁ hcoeff₁
  obtain ⟨i₂⟩ := nonempty_iso_directImage hG hGd hG₂ hGd₂ adj₂ hcol₂ hcoeff₂
  obtain ⟨l, w, ⟨adj⟩, ⟨adjW⟩, ⟨i⟩⟩ := exists_exteriorFunctors h
    ((hε₁.comm (isSymmetricMonoidal_qcohProj hm Z₁.deRham)).isDualisable_inverse hm) hZ₁ hη₂ hc₁
    (isCompactlyCorepresented_of_isVacuumCoefficient hG₂ D₂.isVacuumCoefficient) hc₂ hκ₁ hκ₂
  exact ⟨⟨q₁, q₂, R₁, R₂, l, _, _, w, hq₁, hq₂, adj₁, adj₂, adj, i₁, i₂, adjW, i⟩, rfl, rfl, rfl,
    rfl⟩

/-- **The coefficients in the two factors of a product**, from charts `ρ₁` and `ρ₂` of the roots of
the determinant lines of the factors: `κ₁` and `κ₂` are the maps from the sheaves `ε₂` and `ε₁` that
give the vacuum coefficients of the factors.  They are coefficients for the factors in either
order. -/
theorem exists_factorFunctors_of_isMapsAlong
    {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
      (bunStack X (hopfGroup k H)).toBasedCategory} (hF : IsPointEquivalence F)
    (φ : StackLine.Iso ((D₁.L.pullback (prodFst _ _)).tensor (D₂.L.pullback (prodSnd _ _)))
      (D.L.pullback F)) (hZ₂ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra Z₂.deRham)) {x₂ : (QCoh Z₂.deRham : SSet.{u + 1}) _⦋0⦌}
    (hε₂ : IsTensorWith x₂ (SSet.const ε₂ : Δ[0] ⟶ QCoh Z₂.deRham)
      (SSet.const (structureSheaf Z₂.deRham)))
    {B₁ : (QCoh (squareRootGerbe D₁.L).deRham : SSet.{u + 1}) _⦋0⦌}
    {η₁ : hoObj ε₁ ⟶ (sheafPullback (deRhamMap ρ₁)).obj (hoObj B₁)}
    (hη₁ : (sheafPullback (deRhamMap ρ₁)).IsUniversalArrowTo η₁)
    (hκ₁ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe D₁.L) Z₂))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe D₁.L) Z₂))).app _ ε₂)
      ((halfTwisted D.L).ι ≫ underlyingPullback (deRhamMap (timesRoot φ ρ₂)))
      (κ₁ ≫ (halfTwisted D₁.L).ι))
    (hκ₂ : IsMapsAlong (deRhamMap (prodSnd Z₁ (squareRootGerbe D₂.L)))
      ((underlyingPullback (deRhamMap (prodFst Z₁ (squareRootGerbe D₂.L)))).app _ ε₁)
      ((halfTwisted D.L).ι ≫ underlyingPullback (deRhamMap (rootTimes φ ρ₁)))
      (κ₂ ≫ (halfTwisted D₂.L).ι)) :
    (∃ E : FactorFunctors π₁ π₂ D D₁ D₂, E.q₁ = q₁ ∧ E.q₂ = q₂ ∧
      E.κ₁ = StableHomotopy.map _ _ κ₁ ∧ E.κ₂ = StableHomotopy.map _ _ κ₂) ∧
    ∃ E : FactorFunctors π₂ π₁ D D₂ D₁, E.q₁ = q₂ ∧ E.q₂ = q₁ ∧
      E.κ₁ = StableHomotopy.map _ _ κ₂ ∧ E.κ₂ = StableHomotopy.map _ _ κ₁ := by
  have h := isRootProduct_exteriorRoots (isCoCartesianFamily_moduleFamilyProj k) φ hF
    (exists_reduced_squareRootPoint hG)
  have h₁ := isMapsAlong_timesMap hε₂ (hasPushforward_of_hasCompactUnits
    (isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison
      (squareRootGerbe D₁.L) Z₂)).flip hZ₂) hκ₁
  have h₂ := isMapsAlong_mapTimes hε₁ (hasPushforward_of_hasCompactUnits
    (isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison Z₁
      (squareRootGerbe D₂.L))) hZ₁) hκ₂
  exact ⟨exists_factorFunctors_of_isRootProduct hG hGd hG₁ hGd₁ hG₂ hGd₂ hq₁ hq₂ hZ₁ hε₁ hη₂ hc₁ hc₂
      hcol₁ hcol₂ hcoeff₁ hcoeff₂ h hκ₁ hκ₂,
    exists_factorFunctors_of_isRootProduct hG hGd hG₂ hGd₂ hG₁ hGd₁ hq₂ hq₁ hZ₂ hε₂ hη₁ hc₂ hc₁
      hcol₂ hcol₁ hcoeff₂ hcoeff₁ h.swap h₂ h₁⟩

end SatakeTheory.MainEquivalence.LanglandsDatum

end
