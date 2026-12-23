import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps

/-!
# Parts of induced pairs on the curve

The chains for `M` on the curve of induced pairs with chosen images go to those of their images
along maps of operations.

## Main results

* `MainEquivalence.nonempty_imagedCurve_transport`: parts of induced pairs are parts of their
  chains.
* `MainEquivalence.isPointEquivalence_imagedPairsPart`: induced pairs correspond along maps of
  operations if chains on the curve do.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

section Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {ρ σ : ModuleOperation.{u + 1}}

variable (ρ) in
/-- The chains of the first group without images. -/
abbrev imagedFirstChain :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (chainFibre hM ρ).toBasedCategory :=
  (forgetImages (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
    (InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.obj ρ)).comp
      (fibreFunctor (PairedChain.toFirst _) (𝟭 _) rfl (InducedPair.exists_isHomLift (i := i) hG hM)
        (InducedPair.existsUnique_factor (i := i) hG hM) (exists_isHomLift_of_leftFibrations hM)
        (existsUnique_factor_of_leftFibrations hM) (ModuleOperation.toOperation.obj ρ))

/-- The maps from these chains to their parts. -/
def imagedFirstArrows (o : ρ ⟶ σ) :
    PointArrows.ImageArrows (hfac := existsUnique_factor_of_leftFibrations hM)
      (ModuleOperation.toOperation.map o) (imagedFirstChain i hG hM ρ)
      ((imagedPairsPart i hG hM o).comp (imagedFirstChain i hG hM σ)) :=
  let A := imagedArrows (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
    (hfac := InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.map o)
  { hom E := (PairedChain.toFirst _).map (A.hom E)
    naturality f := ((PairedChain.toFirst _).map_comp _ _).symm.trans
      ((congrArg (PairedChain.toFirst _).map (A.naturality f)).trans
        ((PairedChain.toFirst _).map_comp _ _))
    isHomLift E := @InfinityCat.isHomLift_map_of_comp _ _ _ _ _ _ (PairedChain.toFirst _)
      (HeckeChain.toBase χ' hχ') _ _ _ _ _ _ (A.isHomLift E) }

end Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {ρ σ : ModuleOperation.{u + 1}}
  (o : ρ ⟶ σ)

/-- **Parts of induced pairs are parts of their chains on the curve.** -/
theorem nonempty_imagedCurve_transport :
    Nonempty ((imagedCurve i hG hM ρ).comp (rootedCurveTransport L o) ⟶
      (imagedPairsPart i hG hM o).comp (imagedCurve i hG hM σ)) := by
  have ε (τ : ModuleOperation.{u + 1}) :
      Nonempty ((chainProjection hM τ).comp (chainInclusion hM τ) ⟶ BasedFunctor.id _) :=
    (isPointEquivalence_chainProjection hM τ).nonempty_hom_of_comp (𝟙 (chainProjection hM τ))
  obtain ⟨a⟩ := ε ρ
  obtain ⟨b⟩ := ε σ
  refine (isPointEquivalence_chainInclusion hχ' hM σ).nonempty_hom_of_comp ?_
  exact BasedCategory.whiskerLeft (imagedCurve i hG hM ρ) (inclusionTransport hM o) ≫
    BasedCategory.whiskerRight (BasedCategory.whiskerLeft (imagedFirstChain i hG hM ρ) a)
      (operationTransport _ _ _ _) ≫ (imagedFirstArrows i hG hM o).toTransport ≫
    BasedCategory.whiskerLeft ((imagedPairsPart i hG hM o).comp
      (imagedFirstChain i hG hM σ)) (invTransformation b)

variable {o} in
/-- **Induced pairs correspond along maps of operations** if chains on the curve do. -/
theorem isPointEquivalence_imagedPairsPart (ho : IsPointEquivalence (rootedCurveTransport L o)) :
    IsPointEquivalence (imagedPairsPart i hG hM o) := by
  obtain ⟨α⟩ := nonempty_imagedCurve_transport i hG hM o
  exact .of_comp_hom (isPointEquivalence_imagedCurve i hG hM σ)
    ((isPointEquivalence_imagedCurve i hG hM ρ).comp ho) (invTransformation α)

end MainEquivalence

end
