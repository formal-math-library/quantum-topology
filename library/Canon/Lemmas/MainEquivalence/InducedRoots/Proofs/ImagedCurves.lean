import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedImages
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ModulePairs

/-!
# Induced chains with chosen images as chains on the curve

Let `M → G` be a map of groups.  The chains for `M`, paired with the chains that they induce for
`G`, are read with chosen images.  Over operations with the module as output they are chains for `M`
on the curve, and the chains for `G` with chosen images, with a lift of a part to such pairs, are
the chains for `G` on the curve with a reduction of this part to `M`.

## Main definitions

* `MainEquivalence.imagedChains`, `MainEquivalence.imagedPairs`: chains with chosen images.
* `MainEquivalence.imagedFirst`, `MainEquivalence.imagedSecond`: those of both groups.
* `MainEquivalence.imagedCurve`: the chains for `M` on the curve.

## Main results

* `MainEquivalence.isPointEquivalence_imagedCurve`: these are all of them.
* `MainEquivalence.exists_inducedLifts`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)

namespace MainEquivalence

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {ρ σ : ModuleOperation.{u + 1}}

variable (ρ) in
/-- Chains with chosen images over an operation with the module as output. -/
abbrev imagedChains : ClassicalPrestack k :=
  imagedPrestack (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.obj ρ)

/-- Parts of these chains. -/
abbrev imagedPart (o : ρ ⟶ σ) :
    (imagedChains hG ρ).toBasedCategory ⥤ᵇ (imagedChains hG σ).toBasedCategory :=
  imagedAlong (hlift := exists_isHomLift_of_leftFibrations hG)
    (hfac := existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.map o)

variable (ρ) in
/-- These chains without their images. -/
abbrev imagedFibre : (imagedChains hG ρ).toBasedCategory ⥤ᵇ (chainFibre hG ρ).toBasedCategory :=
  forgetImages (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.obj ρ)

variable (ρ) in
/-- Chains over an operation with the module as output are chains on the curve. -/
theorem isPointEquivalence_chainProjection : IsPointEquivalence (chainProjection hG ρ) :=
  have : (chainProjection hG ρ).toFunctor.IsEquivalence :=
    isEquivalence_curveProjection χ hχ _ (existsUnique_factor_of_leftFibrations hG) ρ
  .of_full_faithful (reachesPoints_curveProjection χ hχ _
    (existsUnique_factor_of_leftFibrations hG) ρ)

end Chains

section Pairs

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) (ρ : ModuleOperation.{u + 1})

/-- Induced chains with chosen images. -/
abbrev imagedPairs : ClassicalPrestack k :=
  imagedPrestack (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
    (InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.obj ρ)

/-- The chains of the first group. -/
abbrev imagedFirst :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (imagedChains hM ρ).toBasedCategory :=
  imagedMap (hlift' := exists_isHomLift_of_leftFibrations hM)
    (hfac' := existsUnique_factor_of_leftFibrations hM) rfl _

/-- The chains of the second group. -/
abbrev imagedSecond :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (imagedChains hG ρ).toBasedCategory :=
  imagedMap (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) (PairedChain.toSecond_comp _) _

/-- The chains on the curve without images. -/
abbrev pairProjection : (operationFibre (InducedPair.toBase i hχ hχ')
      (InducedPair.exists_isHomLift hG hM) (InducedPair.existsUnique_factor hG hM)
        (ModuleOperation.toOperation.obj ρ)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L ρ).toBasedCategory :=
  (fibreFunctor (PairedChain.toFirst _) (𝟭 _) rfl (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) (exists_isHomLift_of_leftFibrations hM)
    (existsUnique_factor_of_leftFibrations hM) (ModuleOperation.toOperation.obj ρ)).comp
      (chainProjection hM ρ)

/-- Induced pairs without images are chains on the curve. -/
theorem isPointEquivalence_pairProjection : IsPointEquivalence (pairProjection i hG hM ρ) := by
  have h : IsPointEquivalence (fibreFunctor (PairedChain.toFirst _) (𝟭 _) rfl
      (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM) (exists_isHomLift_of_leftFibrations hM)
      (existsUnique_factor_of_leftFibrations hM) (ModuleOperation.toOperation.obj ρ)) :=
    .of_isEquivalence_fibre fun R =>
      PairedChain.isEquivalence_toFirst _ _ _ _ _ (toBase_right_ne rfl) R
  exact h.comp (isPointEquivalence_chainProjection hM ρ)

/-- A chain on the curve comes back. -/
def inclusionPairProjection : (fibreFunctor Collage.inclLeft ModuleOperation.toOperation
      (inclLeft_comp_inducedPair (hχ := hχ) (hχ' := hχ') i) (rootedCurveBase_exists_lift L)
      (rootedCurveBase_existsUnique_factor L) (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM) ρ).comp (pairProjection i hG hM ρ) ⟶
    BasedFunctor.id _ where
  app := 𝟙
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  isHomLift' _ := IsHomLift.id rfl

/-- **The chains of the first group on the curve.** -/
abbrev imagedCurve :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory :=
  (forgetImages (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
    (InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.obj ρ)).comp
      (pairProjection i hG hM ρ)

/-- Induced pairs with chosen images are chains on the curve. -/
theorem isPointEquivalence_imagedCurve : IsPointEquivalence (imagedCurve i hG hM ρ) :=
  (isPointEquivalence_forgetImages _ _ _ _).comp (isPointEquivalence_pairProjection i hG hM ρ)

end Pairs

/-- Maps of morphisms of prestacks with maps of their targets compose. -/
private theorem exists_whiskered {k : Type u} [CommRing k]
    {Z Z' P P' P'' X Y Y' : ClassicalPrestack k}
    {Φ : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} {A : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    {Φ' : Z'.toBasedCategory ⥤ᵇ P'.toBasedCategory} {Ψ : P.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {f : P'.toBasedCategory ⥤ᵇ X.toBasedCategory} {g : P.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {s : P'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {t : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {e : P'.toBasedCategory ⥤ᵇ P''.toBasedCategory}
    {Φ'' : Z'.toBasedCategory ⥤ᵇ P''.toBasedCategory} {τ : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    {f' : P''.toBasedCategory ⥤ᵇ X.toBasedCategory} {s' : P''.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    (hΨ : IsPointEquivalence Ψ) (a : Φ.comp Ψ ⟶ A.comp Φ') (b : Ψ.comp f ⟶ g) (c : Ψ.comp s ⟶ t)
    (he : IsPointEquivalence e) (α : Φ'.comp e ⟶ Φ'') (β : e.comp f' ⟶ f)
    (γ : e.comp s' ⟶ s.comp τ) :
    ∃ Ψ' : P.toBasedCategory ⥤ᵇ P''.toBasedCategory, IsPointEquivalence Ψ' ∧
      Nonempty (Φ.comp Ψ' ⟶ A.comp Φ'') ∧ Nonempty (Ψ'.comp f' ⟶ g) ∧
        Nonempty (Ψ'.comp s' ⟶ t.comp τ) :=
  ⟨Ψ.comp e, hΨ.comp he, ⟨BasedCategory.whiskerRight a e ≫ BasedCategory.whiskerLeft _ α⟩,
    ⟨BasedCategory.whiskerLeft Ψ β ≫ b⟩,
    ⟨BasedCategory.whiskerLeft Ψ γ ≫ BasedCategory.whiskerRight c _⟩⟩

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Chains with a lift of a part, with the roots of the lift multiplied with a line. -/
theorem exists_twistedLifts :
    ∃ e : (PointArrows.imageLifts (rootedCurveBase_exists_lift L)
          (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift L₂)
            (rootedCurveBase_existsUnique_factor L₂) (inducedRoots i) rfl o).toBasedCategory ⥤ᵇ
        (curveLifts i o).toBasedCategory,
      IsPointEquivalence e ∧
        Nonempty ((PointArrows.toImageLifts (rootedCurveBase_exists_lift L)
          (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift L₂)
            (rootedCurveBase_existsUnique_factor L₂) (inducedRoots i) rfl o).comp e ⟶
              (twistedFibre (StackLine.Iso.refl _) ρ).comp (toCurveLifts i o)) ∧
        Nonempty (e.comp (fiberProductFst _ _) ⟶ fiberProductFst _ _) ∧
        Nonempty (e.comp (fiberProductSnd _ _) ⟶
          (fiberProductSnd _ _).comp (twistedFibre (StackLine.Iso.refl _) σ)) := by
  have hid {P : ClassicalPrestack k} : IsPointEquivalence (BasedFunctor.id P.toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  let β := PointArrows.fibreSquare (J := 𝟭 _)
    (I := twistedChains (StackLine.Iso.refl (L.tensor (R.tensor R)))) (I' := 𝟭 _)
    (R := inducedRoots i) (S := rootedGlobalFunctor X i) (hI := rfl) (hI' := rfl) (hS := rfl)
    (hR := rfl) (hp := rootedCurveBase_exists_lift _) (hp' := rootedCurveBase_existsUnique_factor _)
    (hr := rootedCurveBase_exists_lift L₂) (hr' := rootedCurveBase_existsUnique_factor L₂)
    (hq := rootedCurveBase_exists_lift _) (hq' := rootedCurveBase_existsUnique_factor _)
    (hs := rootedCurveBase_exists_lift L₂) (hs' := rootedCurveBase_existsUnique_factor L₂)
    (𝟙 (inducedRoots i)) fun _ => ⟨rfl, CategoryTheory.Functor.map_id _ _⟩
  exact ⟨PointArrows.imageLiftsMap o β, PointArrows.isPointEquivalence_imageLiftsMap (β := β)
    hid (isPointEquivalence_twistedFibre _ σ) hid,
    ⟨PointArrows.toImageLiftsOver o β fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm⟩, ⟨𝟙 (fiberProductFst _ _)⟩, ⟨𝟙 _⟩⟩

variable [Algebra.FiniteType k H₁] {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ}
  {χ' : RatioFamily.{u, u + 1} L} {hχ' : IsDetRatio χ'}
  (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- **Chains of the second group with chosen images, with a lift of a part** to induced pairs, are
its chains on the curve with a lift of this part. -/
theorem exists_inducedLifts :
    ∃ Ψ : (fiberProduct (imagedPart hG o) (imagedSecond i hG hM σ)).toBasedCategory ⥤ᵇ
        (curveLifts i o).toBasedCategory,
      IsPointEquivalence Ψ ∧
        Nonempty ((pairLift (imagedSecond i hG hM ρ)
          (imagedAlong (ModuleOperation.toOperation.map o))
            (eqToHom (imagedAlong_imagedMap (PairedChain.toSecond_comp _) _ _).symm)).comp
              Ψ ⟶ (imagedCurve i hG hM ρ).comp
                ((twistedFibre (StackLine.Iso.refl _) ρ).comp (toCurveLifts i o))) ∧
        Nonempty (Ψ.comp (fiberProductFst _ _) ⟶
          (fiberProductFst _ _).comp ((imagedFibre hG ρ).comp (chainProjection hG ρ))) ∧
        Nonempty (Ψ.comp (fiberProductSnd _ _) ⟶ ((fiberProductSnd _ _).comp
          (imagedCurve i hG hM σ)).comp (twistedFibre (StackLine.Iso.refl _) σ)) := by
  obtain ⟨Ψ, hΨ, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := PointArrows.exists_imagedLifts (J := ModuleOperation.toOperation)
    (I := Collage.inclLeft) (I' := Collage.inclLeft) (R := inducedRoots i)
    (S := PairedChain.toSecond _) (hI := inclLeft_comp_inducedPair i)
    (hI' := inclLeft_comp_toBase χ hχ) (hR := rfl) (hS := PairedChain.toSecond_comp _) (o := o)
    (hs := exists_isHomLift_of_leftFibrations hG) (hs' := existsUnique_factor_of_leftFibrations hG)
    (inclusionPairProjection i hG hM) (K' := chainProjection hG)
    (fun τ => 𝟙 (BasedFunctor.id (rootedCurveFibre L₂ τ).toBasedCategory)) rfl
    (isPointEquivalence_pairInclusion i hG hM) (isPointEquivalence_chainInclusion hχ hG)
  obtain ⟨e, he, ⟨α⟩, ⟨β⟩, ⟨γ⟩⟩ := exists_twistedLifts i o
  exact exists_whiskered hΨ a b c he α β γ

end MainEquivalence
