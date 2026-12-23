import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.EmbeddedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GlobalData
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ImageSquares
import Canon.Lemmas.MainEquivalence.Kunneth.GlobalCoordinateMaps
import Canon.Lemmas.MainEquivalence.Kunneth.HeckeBundles
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleLifts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoordinateInclusion

/-!
# Values at the module of sheaves pulled back to products of bundles

The bundles of one group with a point of affine space give bundles of another group, the products
with the line bundle of the point.  The universal values at the module of sheaves for the second
group pull back to universal values when the crystals at the inputs vanish at the chains over fields
whose part is of this kind while they are not.

## Main definitions

* `MainEquivalence.heckeBundleLifts`: the chains of the second group with a lift of their part.
* `MainEquivalence.bundleLiftsInclusion`: the chains on the curve among them.

## Main results

* `MainEquivalence.isUniversalValue_heckeBundles`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsStatement.ModuleOperation
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace MainEquivalence

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The points of the global Hecke spaces with a datum on their chains are the chains with a datum
over the reduced algebras. -/
theorem isPullback_globalElementChains (F : HeckeChain χ hχ ⥤ Type (u + 1)) :
    IsPullback (pullback.snd (globalAutomorphicPoints.toChains χ hχ)
        (nerveMap (CategoryOfElements.π F)))
      (lift ((nerveElements (globalAutomorphicPoints.toChains χ hχ) F).hom ≫
          globalAutomorphicPoints.toOperation χ hχ)
        ((nerveElements (globalAutomorphicPoints.toChains χ hχ) F).hom ≫
          globalAutomorphicPoints.toAlgebras χ hχ))
      (lift (smallNerveMap ((CategoryOfElements.π F ⋙ HeckeChain.toBase χ hχ) ⋙
          CategoryTheory.Prod.fst _ _))
        (nerveMap ((CategoryOfElements.π F ⋙ HeckeChain.toBase χ hχ) ⋙
          CategoryTheory.Prod.snd _ _)))
      (nerve HeckeOperation.{u} ◁ animatedAlgebras.reducedPiZero k) := by
  have h := (IsPullback.of_hasPullback (globalAutomorphicPoints.toChains χ hχ)
    (nerveMap (CategoryOfElements.π F))).flip.paste_vert (isPullback_globalChains χ hχ)
  rw [comp_lift] at h
  exact h

end Chains

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {ℓ : LineExtension.{u, u + 1} 𝓔 L₁ L₂} {d : DetExtension.{u, u + 1} 𝓔}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ₂ : RatioFamily.{u, u + 1} L₂} (hχ₁ : IsDetRatio χ₁)
  (hχ₂ : IsDetRatio χ₂) (s : RatioRoot ℓ d χ₁ χ₂)
  (hG₁ : leftFibrations (nerveMap (HeckeChain.toBase χ₁ hχ₁)))
  (hG₂ : leftFibrations (nerveMap (HeckeChain.toBase χ₂ hχ₂)))

/-- **The chains of Hecke actions of the second group with a lift of their part** to a chain with a
point of affine space. -/
abbrev heckeBundleLifts {ρ σ : HeckeOperation.{u}} (o : ρ ⟶ σ) : ClassicalPrestack k :=
  PointArrows.imageLifts (p := coordinateBase χ₁ hχ₁ n)
    (exists_lift_elements _ (exists_isHomLift_of_leftFibrations hG₁))
    (existsUnique_factor_elements _ (existsUnique_factor_of_leftFibrations hG₁))
    (exists_isHomLift_of_leftFibrations hG₂) (existsUnique_factor_of_leftFibrations hG₂)
    (heckeBundleFunctor e hχ₁ hχ₂ s) (heckeBundleFunctor_toBase e hχ₁ hχ₂ s) o

variable {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Chains on the curve give the same chains of the second group among all chains. -/
def curveBundleSquare : curveBundleFunctor e ℓ ⋙ Collage.inclLeft ⟶
    coordinateInclusion χ₁ hχ₁ n ⋙ heckeBundleFunctor e hχ₁ hχ₂ s :=
  𝟙 (curveBundleFunctor e ℓ ⋙ Collage.inclLeft)

/-- The same over one operation. -/
abbrev bundleFibreSquare (τ : ModuleOperation.{u + 1}) :=
  PointArrows.fibreSquare (J := ModuleOperation.toOperation)
    (hp := exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
    (hp' := existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
    (hr := rootedCurveBase_exists_lift L₂) (hr' := rootedCurveBase_existsUnique_factor L₂)
    (hq := exists_lift_elements _ (exists_isHomLift_of_leftFibrations hG₁))
    (hq' := existsUnique_factor_elements _ (existsUnique_factor_of_leftFibrations hG₁))
    (hs := exists_isHomLift_of_leftFibrations hG₂)
    (hs' := existsUnique_factor_of_leftFibrations hG₂) (hR := rfl)
    (hS := heckeBundleFunctor_toBase e hχ₁ hχ₂ s) (hI := coordinateInclusion_base χ₁ hχ₁ n)
    (hI' := inclLeft_comp_toBase χ₂ hχ₂) (curveBundleSquare e hχ₁ hχ₂ s)
    (fun _ => ⟨rfl, CategoryTheory.Functor.map_id _ _⟩) τ

/-- **The chains on the curve with a lift of a part** among those of Hecke actions. -/
abbrev bundleLiftsInclusion : (bundleLifts e ℓ o).toBasedCategory ⥤ᵇ
    (heckeBundleLifts e hχ₁ hχ₂ s hG₁ hG₂ (ModuleOperation.toOperation.map o)).toBasedCategory :=
  PointArrows.imageLiftsMap o (bundleFibreSquare e hχ₁ hχ₂ s hG₁ hG₂)

/-- They are all of these. -/
theorem isPointEquivalence_bundleLiftsInclusion :
    IsPointEquivalence (bundleLiftsInclusion e hχ₁ hχ₂ s hG₁ hG₂ o) :=
  PointArrows.isPointEquivalence_imageLiftsMap (β := bundleFibreSquare e hχ₁ hχ₂ s hG₁ hG₂)
    (isPointEquivalence_chainInclusion hχ₂ hG₂ ρ) (isPointEquivalence_coordinateInclusion σ)
      (isPointEquivalence_chainInclusion hχ₂ hG₂ σ)

section Values

variable [CharZero k] {Y Z : HeckeActionOperad.{u + 1}} {g : Y ⟶ Z}
  {t : partPoints (globalOperations χ₂ hχ₂) (ComposableArrows.mk₁ g) ⟶ moduleFamily k}
  (ht : IsCorrespondenceSection (globalOperations χ₂ hχ₂)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ₂ hχ₂) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₁ g) t)

/-- **Universal values at the module pull back to products of bundles** when the crystals at the
inputs vanish at the chains over fields that are no such products. -/
theorem isUniversalValue_heckeBundles
    (hW : leftFibrations (lift ((globalCoordinateSpace χ₁ hχ₁ n).hom ≫
      globalAutomorphicPoints.toOperation χ₁ hχ₁) ((globalCoordinateSpace χ₁ hχ₁ n).hom ≫
        globalAutomorphicPoints.toAlgebras χ₁ hχ₁)))
    (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap (operationTransport
      (HeckeChain.toBase χ₂ hχ₂) (exists_isHomLift_of_leftFibrations hG₂)
      (existsUnique_factor_of_leftFibrations hG₂) ((SubOperation.toOperation
        (ComposableArrows.mk₁ g)).map (pushHom (π := HeckeActionOperad.toFinPtd)
          (σ := ComposableArrows.mk₁ g) (modulePosition Z))))))
    (hff : ∀ a b, IsReduced ((coordinateCurveFibre L₁ n ⟨Y, Z, g⟩).p.obj b) → Function.Bijective
      ((toBundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)).map : (a ⟶ b) → _))
    (hS : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (toBundleLifts (n := n) e ℓ (toLastPart ⟨Y, Z, g⟩))))
    (hP : IsSeenAtFields (bundleLifts (n := n) e ℓ (toLastPart ⟨Y, Z, g⟩)))
    (hl : ∀ b ∈ pointsOff (toBundleLifts (n := n) e ℓ (toLastPart ⟨Y, Z, g⟩)),
      IsField ((bundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)).p.obj b) →
        ∃ i : Fin (startPart (π := HeckeActionOperad.toFinPtd) (σ := ComposableArrows.mk₁ g)
          (modulePosition Z)).leaves.card,
          VanishesAt (Prestack.sheafClass (leafCrystal (exists_isHomLift_of_leftFibrations hG₂)
            (existsUnique_factor_of_leftFibrations hG₂) (isPullback_globalChains χ₂ hχ₂)
            (ModuleFibre.leftFibrations_globalPoints hG₂) ht (modulePosition Z) i))
            ((operationTransport (HeckeChain.toBase χ₂ hχ₂)
              (exists_isHomLift_of_leftFibrations hG₂) (existsUnique_factor_of_leftFibrations hG₂)
              ((SubOperation.toOperation (ComposableArrows.mk₁ g)).map
                (leafHom (π := HeckeActionOperad.toFinPtd) (ρ := ComposableArrows.mk₁ g)
                  (modulePosition Z) i))).obj
              ((bundleLiftsInclusion e hχ₁ hχ₂ s hG₁ hG₂ (toLastPart ⟨Y, Z, g⟩)).obj b).fst))
    (hu : IsUniversalValue ht (pushHom (π := HeckeActionOperad.toFinPtd)
      (σ := ComposableArrows.mk₁ g) (modulePosition Z)) (𝟙 _)) :
    IsUniversalValue (ht.comp_map (moduleFamilyProj k)
      (dgPointsOverMap (globalCoordinateMap (heckeBundleFunctor_toBase (n := n) e hχ₁ hχ₂ s))
        (globalCoordinateMap_toAlgebras _)) (globalCoordinateMap_operations _)
        (pullback.lift_snd _ _ _)) (pushHom (π := HeckeActionOperad.toFinPtd)
          (σ := ComposableArrows.mk₁ g) (modulePosition Z)) (𝟙 _) := by
  have hI : IsPointEquivalence (fibreFunctor (coordinateInclusion χ₁ hχ₁ n)
      ModuleOperation.toOperation (coordinateInclusion_base χ₁ hχ₁ n)
      (exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
      (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
      (exists_lift_elements _ (exists_isHomLift_of_leftFibrations hG₁))
      (existsUnique_factor_elements _ (existsUnique_factor_of_leftFibrations hG₁)) ⟨Y, Z, g⟩) :=
    isPointEquivalence_coordinateInclusion _
  exact PointArrows.isUniversalValue_comp_map_of_vanishesAt
    (exists_lift_elements _ (exists_isHomLift_of_leftFibrations hG₁))
    (existsUnique_factor_elements _ (existsUnique_factor_of_leftFibrations hG₁))
    (isPullback_globalElementChains χ₁ hχ₁ (globalCoordinates χ₁ hχ₁ n)) hW
    (exists_isHomLift_of_leftFibrations hG₂) (existsUnique_factor_of_leftFibrations hG₂)
    (isPullback_globalChains χ₂ hχ₂) (ModuleFibre.leftFibrations_globalPoints hG₂)
    (heckeBundleFunctor e hχ₁ hχ₂ s) (heckeBundleFunctor_toBase e hχ₁ hχ₂ s)
    (globalCoordinateMap_toChains _) (pullback.lift_fst _ _ _) (globalCoordinateMap_operations _)
    (pullback.lift_snd _ _ _) hU ht hI
    (isPointEquivalence_bundleLiftsInclusion e hχ₁ hχ₂ s hG₁ hG₂ (toLastPart ⟨Y, Z, g⟩))
    (CoarseFunctor.invTransformation (PointArrows.toImageLiftsOver (toLastPart ⟨Y, Z, g⟩)
      (bundleFibreSquare e hχ₁ hχ₂ s hG₁ hG₂) fun a =>
        (curveBundleSquare e hχ₁ hχ₂ s).naturality _)) hff hS hP hl hu

end Values

end MainEquivalence

end
