import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductSatake
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ChartColours
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExchangedCharts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.MainEquivalence.Torsors.TrivialLine

/-!
# Coefficients in the second factor of a product carry its colours

Let the Satake map of the second factor of a product of groups be the restriction of that of the
product.  Half-twisted crystals on the bundles of the product have coefficients in those of the
second factor, by a chart of the vacuum coefficient of the first factor.  This functor carries the
colours.

## Main results

* `MainEquivalence.carriesColours_rootTimes`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra TensorProduct
  SatakeTheory.MainEquivalence CartesianMonoidalCategory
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
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)} {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}

/-- **Coefficients in the second factor**, by a chart of the vacuum coefficient of the first, carry
the colours of the second factor. -/
theorem carriesColours_rootTimes (hG₁ : IsReductive k H₁) (hG₂ : IsReductive k H₂)
    (hQ : IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))} (hL₂ : IsDetLine L₂)
    {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
      (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory}
    (hF : Nonempty (BasedFunctor.id _ ⟶ (bundlePair H₁ H₂ X).comp F))
    (φ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
      (L.pullback F)) {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hG : IsReductive k (H₁ ⊗[k] H₂)) (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂)
    (h₁ : P₁.IsDual Pd₁) (h₂ : P₂.IsDual Pd₂)
    (hQd : IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)
    {BG BG₂ : Prestack k} {ν : classifyingPoints k (Hd₁ ⊗[k] Hd₂) ⟶ BG.obj}
    (hν : IsClassifyingStack k (Hd₁ ⊗[k] Hd₂) ν) {ν₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj}
    (hν₂ : IsClassifyingStack k Hd₂ ν₂)
    {S : representationFamily X BG ⟶ (automorphicFamily k (H₁ ⊗[k] H₂) X : SSet.{u + 1})}
    (hS : IsSatakeMap Q.toBorelTorus Qd.toBorelTorus ν S)
    {coeff : (halfTwisted L₁ : SSet.{u + 1}) ⟶ QCoh (point k)}
    {S₂ : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
    (hS₂ : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus ν₂ S₂) {q : BG ⟶ BG₂}
    (hq : IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) ν ν₂ q)
    (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) S₂
      (representationRestriction X q ≫ S ≫ isogenyPullback (rightTransfer hG₂ hG) X))
    (C : VacuumChart P₁ θ coeff) {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₂}
    (hκ : IsMapsAlong (deRhamMap (prodSnd _ (squareRootGerbe L₂)))
      ((underlyingPullback (deRhamMap (prodFst _ (squareRootGerbe L₂)))).app _ C.sheaf)
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootTimes φ (rootMap C.root))))
      (κ ≫ (halfTwisted L₂).ι)) :
    CarriesColours (representationRestriction X q ≫ S) S₂ κ := by
  have := quasicategory_dgAlgebra k
  have : IsIso (lift (algHomEquivSpec (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂))
      (algHomEquivSpec (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂))) := by
    rw [← lift_braiding_hom]
    infer_instance
  have i₁ : algHomEquivSpec (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂) ≫ algHomEquivSpec
      (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂) = 𝟙 (hopfGroup k H₂) :=
    (Category.id_comp _).symm.trans ((Category.assoc _ _ _).symm.trans
      (comp_rightFactor_comp_includeRight (𝟙 _)))
  have i₂ : algHomEquivSpec (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂) ≫ algHomEquivSpec
      (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂) =
        (1 : hopfGroup k H₂ ⟶ hopfGroup k H₁) :=
    (Category.id_comp _).symm.trans ((Category.assoc _ _ _).symm.trans
      (comp_rightFactor_comp_includeLeft (𝟙 _)))
  have i₃ : (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂).comp
      (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂) =
        (Algebra.ofId k H₂).comp (Bialgebra.counitAlgHom k H₁) :=
    AlgHom.ext fun b => (rightFactor_tmul b 1).trans (Algebra.algebraMap_eq_smul_one _).symm
  have hL : HasTrivialLine C.root.point :=
    C.point_eq ▸ hasTrivialLine_groupPoint hG₁ hθ C.isRhoTorsor C.bundle
  have hκ' := isMapsAlong_timesRoot_exchangeLine φ (hasCompactUnits_deRhamSpec C.coordinates)
    C.isTensorWith hκ
  have H : CarriesColours _ _ _ := carriesColours_of_chart (φ₁ := includeRightBialgHom k H₁ H₂)
    (φ₂ := includeLeftBialgHom k H₁ H₂) (φ := rightFactor k H₁ H₂) (ρ := rightRetraction k H₁ H₂)
    i₁ i₂ i₃ (lieProduct k H₁ H₂).symm rfl hG₂ hG hL₂ (exchangeLine φ) hF.some hL
    C.coordinates C.isTensorWith hκ' (splitsArcs_rightFactor X)
    (hQ.keepsPositions_right hG₁ hG₂ (f := .snd Λ₁ Λ₂) rfl rfl)
    isIntegralHom_rightFactor hQd.keepsHighestWeights_right hGd₂ (isReductive_tensorProduct hGd₁
      hGd₂).1 (hQ.isDual hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ hQd) hν₂ hν hq hS hS₂.1 h
  exact @H

end MainEquivalence

end
