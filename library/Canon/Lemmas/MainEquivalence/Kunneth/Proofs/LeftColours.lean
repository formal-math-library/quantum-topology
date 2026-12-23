import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductSatake
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ChartColours
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.MainEquivalence.Torsors.TrivialLine

/-!
# Coefficients in the first factor of a product carry its colours

Let the Satake map of the first factor of a product of groups be the restriction of that of the
product.  Half-twisted crystals on the bundles of the product have coefficients in those of the
first factor, by a chart of the vacuum coefficient of the second.  This functor carries the colours.

## Main results

* `MainEquivalence.carriesColours_timesRoot`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra TensorProduct
  SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (QCoh point underlyingPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open FDComod (includeLeftBialgHom includeRightBialgHom)
open scoped MonObj

noncomputable section

namespace MainEquivalence

open VacuumUnique (IsMapsAlong VacuumChart rootMap)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)} {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}

/-- **Coefficients in the first factor**, by a chart of the vacuum coefficient of the second, carry
the colours of the first factor. -/
theorem carriesColours_timesRoot (hG₁ : IsReductive k H₁) (hG₂ : IsReductive k H₂)
    (hQ : IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))} (hL₁ : IsDetLine L₁)
    {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
      (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory}
    (hF : Nonempty (BasedFunctor.id _ ⟶ (bundlePair H₁ H₂ X).comp F))
    (φ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
      (L.pullback F)) {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hG : IsReductive k (H₁ ⊗[k] H₂)) (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂)
    (h₁ : P₁.IsDual Pd₁) (h₂ : P₂.IsDual Pd₂)
    (hQd : IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)
    {BG BG₁ : Prestack k} {ν : classifyingPoints k (Hd₁ ⊗[k] Hd₂) ⟶ BG.obj}
    (hν : IsClassifyingStack k (Hd₁ ⊗[k] Hd₂) ν) {ν₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj}
    (hν₁ : IsClassifyingStack k Hd₁ ν₁)
    {S : representationFamily X BG ⟶ (automorphicFamily k (H₁ ⊗[k] H₂) X : SSet.{u + 1})}
    (hS : IsSatakeMap Q.toBorelTorus Qd.toBorelTorus ν S)
    {coeff : (halfTwisted L₂ : SSet.{u + 1}) ⟶ QCoh (point k)}
    {S₁ : representationFamily X BG₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
    (hS₁ : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus ν₁ S₁) {q : BG ⟶ BG₁}
    (hq : IsInducedClassifyingMap (includeLeftBialgHom k Hd₁ Hd₂) ν ν₁ q)
    (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
      (representationRestriction X q ≫ S ≫ isogenyPullback (leftTransfer hG₁ hG) X))
    (C : VacuumChart P₂ θ coeff) {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) _))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L₁) _))).app _ C.sheaf)
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot φ (rootMap C.root))))
      (κ ≫ (halfTwisted L₁).ι)) :
    CarriesColours (representationRestriction X q ≫ S) S₁ κ := by
  have i₁ : algHomEquivSpec (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁) ≫ algHomEquivSpec
      (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂) = 𝟙 (hopfGroup k H₁) :=
    (Category.id_comp _).symm.trans ((Category.assoc _ _ _).symm.trans
      (comp_leftFactor_comp_includeLeft (𝟙 _)))
  have i₂ : algHomEquivSpec (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁) ≫ algHomEquivSpec
      (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂) =
        (1 : hopfGroup k H₁ ⟶ hopfGroup k H₂) :=
    (Category.id_comp _).symm.trans ((Category.assoc _ _ _).symm.trans
      (comp_leftFactor_comp_includeRight (𝟙 _)))
  have i₃ : (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁).comp
      (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂) =
        (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂) :=
    AlgHom.ext fun b => (leftFactor_tmul 1 b).trans (Algebra.algebraMap_eq_smul_one _).symm
  have hL : HasTrivialLine C.root.point :=
    C.point_eq ▸ hasTrivialLine_groupPoint hG₂ hθ C.isRhoTorsor C.bundle
  have H : CarriesColours _ _ _ := carriesColours_of_chart (φ₁ := includeLeftBialgHom k H₁ H₂)
    (φ₂ := includeRightBialgHom k H₁ H₂) (φ := leftFactor k H₁ H₂) (ρ := leftRetraction k H₁ H₂)
    i₁ i₂ i₃ (lieProduct k H₁ H₂) rfl hG₁ hG hL₁ φ hF.some hL C.coordinates C.isTensorWith hκ
    (splitsArcs_leftFactor X) (hQ.keepsPositions_left hG₁ hG₂ (f := .fst Λ₁ Λ₂) rfl rfl)
    isIntegralHom_leftFactor hQd.keepsHighestWeights_left hGd₁ (isReductive_tensorProduct hGd₁
      hGd₂).1 (hQ.isDual hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ hQd) hν₁ hν hq hS hS₁.1 h
  exact @H

end MainEquivalence

end
