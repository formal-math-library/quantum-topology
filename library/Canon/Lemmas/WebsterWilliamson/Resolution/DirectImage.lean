import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Constructible
import Canon.Lemmas.WebsterWilliamson.Resolution.InjectiveImages
import Canon.Lemmas.WebsterWilliamson.Resolution.ProductFibres
import Canon.Lemmas.WebsterWilliamson.Resolution.UnimodularClasses
import Canon.Lemmas.WebsterWilliamson.Resolution.UniversalMaps

/-!
# Direct images for spaces of unimodular families

Let a smooth map of quotient stacks have the spaces of unimodular families of matrices as fibres.
Let `V` be a sheaf of modules on its target that is compatible with inverse images and that a power
of `ℓ` kills. Then `V` is the direct image of its inverse image, and the higher direct images of the
inverse image vanish in low degrees.

## Main results

* `WebsterWilliamson.Resolution.isIso_unit_and_isZero_directImage`
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace WebsterWilliamson.Resolution

open QuotientStack LisseEtale FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {P S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {φ : Map P S} {ℓ m : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {R : Type} [CommRing R]

/-- The direct images of the inverse image of a sheaf for a map whose fibres are the spaces of
unimodular families of `N + 2` matrices. -/
theorem isIso_unit_and_isZero_directImage (hφ : φ.IsSmooth) {n : Type} [Fintype n] [DecidableEq n]
    {N : ℕ} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (y : S.Points A),
      ∃ x : P.Points (UnimodularRing n (N + 2) A), φ.IsUniversal y x 1)
    [HasDerivedCategory (Sheaf (lisseEtaleTopology P F) (ModuleCat.{0} R))]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
    {G : Sheaf (lisseEtaleTopology P F) (ModuleCat.{0} R) ⥤
      Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} [G.Additive]
    (adj : Weil.sheafInverseImage F hφ R ⊣ G)
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hV : IsCartesian S F R V)
    (hV' : ℓ ^ m • 𝟙 V = 0) : IsIso (adj.unit.app V) ∧ ∀ j : ℤ, 0 < j → j ≤ N →
      IsZero ((Plus.homologyFunctor _ j).obj (G.rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor _ 0).obj ((Weil.sheafInverseImage F hφ R).obj V)))) := by
  have := HasExt.standard (Sheaf (lisseEtaleTopology P F) (ModuleCat.{0} R))
  have := HasExt.standard (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))
  have (X : (LisseEtale P F)ᵒᵖ ⥤ ModuleCat.{0} R) :
      (lisseMap F hφ).op.HasPointwiseRightKanExtension X := fun q ↦
    have : HasLimitsOfShape (StructuredArrow q (lisseMap F hφ).op) (ModuleCat.{0} R) :=
      hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
    inferInstance
  exact (hasProductFibres_lisseMap hφ h).isIso_unit_and_isZero_derivedFunctor
    (fun q ↦ ⟨.one n _ _⟩) adj (fun I _ p _ x ↦ ext_sheafInverseImage_eq_zero hφ p I x)
      (fun q ↦ ⟨q, ⟨.refl _⟩⟩) (isAcyclicBelow_unimodular_functions hV hV' n (N + 1))

end WebsterWilliamson.Resolution
