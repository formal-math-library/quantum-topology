import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorCharts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.VacuumCharts

/-!
# Charts for the coefficients in the two factors of a product

Let a group be a product.  Sheaves on charts of the stacks of bundles for the factors give their
vacuum coefficients.  They also give coefficients of half-twisted crystals for the product, with
values in those for the other factor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ProductCoefficients`: the coefficients with their charts.
* `SatakeTheory.MainEquivalence.ProductCoefficients.exists_factorFunctors`: Langlands functors take
  them to direct images, if they carry colours and vacuum coefficients.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke HopfAlgebra SatakeTheory.CoarseFunctor
  TensorProduct
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open _root_.MainEquivalence (representationRestriction)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong VacuumChart rootMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k (H₁ ⊗[k] H₂) Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The coefficients in the two factors of a product, with their charts.**  The vacuum
coefficients of the factors are maps from sheaves on charts, and these sheaves give coefficients of
half-twisted crystals for the product, with values in those for the other factor. -/
structure ProductCoefficients (D : LanglandsDatum X P Pd) (D₁ : LanglandsDatum X P₁ Pd₁)
    (D₂ : LanglandsDatum X P₂ Pd₂) where
  /-- A pair of bundles as a bundle for the product. -/
  pair : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory
  /-- The two bundles of the product are those of the pair. -/
  toPair : BasedFunctor.id _ ⟶ pair.comp (bundlePair H₁ H₂ X)
  /-- The determinant line of a pair. -/
  lineIso : StackLine.Iso ((D₁.L.pullback (prodFst _ _)).tensor (D₂.L.pullback (prodSnd _ _)))
    (D.L.pullback pair)
  /-- A chart for the first factor. -/
  left : VacuumChart P₁ D.θ D₁.coeff
  /-- A chart for the second factor. -/
  right : VacuumChart P₂ D.θ D₂.coeff
  /-- The coefficient in the second factor. -/
  toLeft : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₁.L
  /-- The coefficient in the first factor. -/
  toRight : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₂.L
  isPointEquivalence : IsPointEquivalence pair
  isMapsAlong_toLeft : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe D₁.L) _))
    ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe D₁.L) _))).app _ right.sheaf)
    ((halfTwisted D.L).ι ≫ underlyingPullback (deRhamMap (timesRoot lineIso (rootMap right.root))))
    (toLeft ≫ (halfTwisted D₁.L).ι)
  isMapsAlong_toRight : IsMapsAlong (deRhamMap (prodSnd _ (squareRootGerbe D₂.L)))
    ((underlyingPullback (deRhamMap (prodFst _ (squareRootGerbe D₂.L)))).app _ left.sheaf)
    ((halfTwisted D.L).ι ≫ underlyingPullback (deRhamMap (rootTimes lineIso (rootMap left.root))))
    (toRight ≫ (halfTwisted D₂.L).ι)

variable {D : LanglandsDatum X P Pd} {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]

/-- **The coefficients in the factors and Langlands functors**: if they carry colours and vacuum
coefficients, then Langlands functors take them to direct images of sheaves on local systems.  The
factors stand in either order. -/
theorem ProductCoefficients.exists_factorFunctors (C : ProductCoefficients D D₁ D₂)
    (hG : IsReductive k (H₁ ⊗[k] H₂)) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
    (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
    {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {q₁ : D.BG ⟶ D₁.BG}
    (hq₁ : IsInducedClassifyingMap π₁ D.η D₁.η q₁) {q₂ : D.BG ⟶ D₂.BG}
    (hq₂ : IsInducedClassifyingMap π₂ D.η D₂.η q₂)
    (hcol₁ : CarriesColours (representationRestriction X q₁ ≫ D.S) D₁.S C.toLeft)
    (hcol₂ : CarriesColours (representationRestriction X q₂ ≫ D.S) D₂.S C.toRight)
    (hcoeff₁ : AreNaturallyEquivalent (C.toLeft ≫ D₁.coeff) D.coeff)
    (hcoeff₂ : AreNaturallyEquivalent (C.toRight ≫ D₂.coeff) D.coeff) :
    (∃ E : LanglandsDatum.FactorFunctors π₁ π₂ D D₁ D₂, E.q₁ = q₁ ∧ E.q₂ = q₂ ∧
      E.κ₁ = StableHomotopy.map _ _ C.toLeft ∧ E.κ₂ = StableHomotopy.map _ _ C.toRight) ∧
    ∃ E : LanglandsDatum.FactorFunctors π₂ π₁ D D₂ D₁, E.q₁ = q₂ ∧ E.q₂ = q₁ ∧
      E.κ₁ = StableHomotopy.map _ _ C.toRight ∧ E.κ₂ = StableHomotopy.map _ _ C.toLeft := by
  have := quasicategory_dgAlgebra k
  exact LanglandsDatum.exists_factorFunctors_of_isMapsAlong hG hGd hG₁ hGd₁ hG₂ hGd₂ hq₁ hq₂
    (hasCompactUnits_deRhamSpec C.left.coordinates) C.left.isTensorWith C.right.isUniversalArrowTo
    C.left.isMapsAlong C.right.isMapsAlong hcol₁ hcol₂ hcoeff₁ hcoeff₂ C.isPointEquivalence
    C.lineIso (hasCompactUnits_deRhamSpec C.right.coordinates) C.right.isTensorWith
    C.left.isUniversalArrowTo C.isMapsAlong_toLeft C.isMapsAlong_toRight

end SatakeTheory.MainEquivalence

end
