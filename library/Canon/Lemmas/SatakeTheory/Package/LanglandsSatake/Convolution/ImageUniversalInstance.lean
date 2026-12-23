import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositionProfile
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ImageUniversalClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductImageLeftInvariance

/-!
# Universal classes for two windows

For modules `A` and `B` of the windows `(b, c)` and `(a, b)` the lowest cohomology of the image of
`L A ⊠ L B` along composition of graphs is holonomic, vanishes off the locus of loops and is
invariant under the jets on both sides. As the image is in degrees at least `-d(b)`, it
represents the classes by codimension on the window `(a, c)`.

## Main results

* `LanglandsSatake.exists_universal_windowKinds`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} (hG : HopfAlgebra.IsReductive k H)
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {a b c : ℕ}

include hG in
/-- **The image of two windows represents the classes by codimension.** -/
theorem exists_universal_windowKinds (hab : a ≤ b) (hbc : b ≤ c)
    (A : (windowModules ρ P b c).FullSubcategory) (B : (windowModules ρ P a b).FullSubcategory) :
    ∃ T : (windowModules ρ P a c).FullSubcategory, ∃ ψ ∈ windowKinds ρ P T A B,
      ∀ Z : (windowModules ρ P a c).FullSubcategory, Set.BijOn
        (fun f : Z ⟶ T => gradedPre
          ((modulePullback (graphComp ρ a b c)).map ((moduleWindowLift ρ P a c).map f)) ψ)
        Set.univ (windowKinds ρ P Z A B : Set _) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨A, hA⟩ := A
  obtain ⟨B, hB⟩ := B
  exact exists_universal_imageClasses hG hab hbc hA hB _ (Iso.refl _)
    (isGE_directImage_graphComp_externalProduct hG P ρ hab hbc hA.1 hA.2.1 hB.1 hB.2.1)
    (isHolonomicDModule_productImage ρ hA.1.1 hB.1.1 _)
    (isZeroOn_productImage ρ hA.1.1 hB.1.1 hab hbc _)
    (isInvariantAlong_rightJetAction_productImage ρ hA.1.1 hB.1.1
      (smoothOfRelativeDimension_jets hG (2 * a)) hab _)
    (isInvariantAlong_leftTranslation_productImage ρ hA.1.1 hB.1.1
      (smoothOfRelativeDimension_jets hG (2 * c)) hbc hA.1.2.2 _)

end SatakePackage.LanglandsSatake

end
