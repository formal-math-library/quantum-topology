import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues
import Canon.Lemmas.MainEquivalence.Kunneth.CurveCoordinates

/-!
# Chains on the curve with a lift of a part to chains with a point of affine space

Let a bundle of a second group on the curve depend on a point of affine space.  The chains of
modifications on the curve of the first group with such a point map to the chains of the second
group with a lift of a part.

## Main definitions

* `MainEquivalence.coordinateCurveFibre L n ρ`: the chains over an operation with a point of affine
  space.
* `MainEquivalence.bundleLifts`: the chains of the second group with a lift of a part.
* `MainEquivalence.toBundleLifts`: the map to them.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori DerivedGeometry

namespace MainEquivalence

section Fibres

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] (L : StackLine (bunStack X G)) (n : ℕ)

/-- **The chains on the curve over an operation with a point of affine space.** -/
abbrev coordinateCurveFibre (ρ : ModuleOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (coordinateCurveBase L n)
    (exists_lift_elements _ (rootedCurveBase_exists_lift L))
    (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L)) ρ

end Fibres

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R) (ℓ : LineExtension 𝓔 L₁ L₂)
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **The chains of the second group with a lift of their part** to a chain with a point of affine
space. -/
abbrev bundleLifts : ClassicalPrestack k :=
  PointArrows.imageLifts (exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
    (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
    (rootedCurveBase_exists_lift L₂) (rootedCurveBase_existsUnique_factor L₂)
    (p := coordinateCurveBase L₁ n) (curveBundleFunctor e ℓ) rfl o

/-- **The map of the chains with a point of affine space to them.** -/
abbrev toBundleLifts :
    (coordinateCurveFibre L₁ n ρ).toBasedCategory ⥤ᵇ (bundleLifts e ℓ o).toBasedCategory :=
  PointArrows.toImageLifts (exists_lift_elements _ (rootedCurveBase_exists_lift L₁))
    (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁))
    (rootedCurveBase_exists_lift L₂) (rootedCurveBase_existsUnique_factor L₂)
    (p := coordinateCurveBase L₁ n) (curveBundleFunctor e ℓ) rfl o

end MainEquivalence
