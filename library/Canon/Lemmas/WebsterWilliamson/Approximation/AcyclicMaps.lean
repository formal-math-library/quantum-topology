import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedComplexes
import Canon.Lemmas.WebsterWilliamson.Approximation.Members

/-!
# Constructible systems and maps with acyclic fibres

The members of a constructible `ℓ`-adic system are compatible with inverse images, and powers of `ℓ`
kill them. Let a smooth map have acyclic fibres for such sheaves, up to degree `n`. Then the inverse
image of systems is fully faithful for maps to constructible systems up to degree `n`.

## Main results

* `WebsterWilliamson.isFullUpTo_of_constructibleModule`
* `WebsterWilliamson.isIso_unit_of_constructibleModule`
-/

open CategoryTheory DerivedCategory Functor Limits FurtherNotions.WebsterWilliamson
open Supplements.WebsterWilliamson (constructibleModule)

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {φ : Map S T} (hφ : φ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  {G : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) ⥤
    Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E))}
  (adj : sheafInverseImage F hφ (IntegerRing E) ⊣ G) {V : Adic.ModuleSystem T F E}
  (hV : constructibleModule T F E V)

include hV

/-- A constructible system is the direct image of its inverse image, if this holds for the sheaves
that are compatible with inverse images and that a power of `ℓ` kills. -/
theorem isIso_unit_of_constructibleModule
    (h : ∀ (K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E))) (m : ℕ),
      IsCartesian T F _ K → ℓ ^ m • 𝟙 K = 0 → IsIso (adj.unit.app K)) :
    IsIso ((Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ _)).unit.app V.obj) :=
  Adjunction.isIso_unit_app_of_fullyFaithful _ (directImageAdjunction hφ adj) (T := 𝟭 _) (U := 𝟭 _)
    (rightUnitor _ ≪≫ (leftUnitor _).symm)
      (isIso_unit_directImageAdjunction hφ adj fun m ↦ h _ m (hV (.op m)).1 (V.property m))

/-- The inverse image is fully faithful for maps to a constructible system up to degree `n`, if the
sheaves that are compatible with inverse images and that a power of `ℓ` kills are the direct images
of their inverse images, without higher direct images up to degree `n`. -/
theorem isFullUpTo_of_constructibleModule [G.Additive]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)))]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E)))] {n : ℕ}
    (h : ∀ (K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E))) (m : ℕ),
      IsCartesian T F _ K → ℓ ^ m • 𝟙 K = 0 → IsIso (adj.unit.app K) ∧ ∀ j : ℤ, 0 < j → j ≤ n →
        IsZero ((Plus.homologyFunctor _ j).obj (G.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor _ 0).obj ((sheafInverseImage F hφ _).obj K))))) :
    Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ E).mapDerivedPlus n
      ((Plus.singleFunctor _ 0).obj V) :=
  isFullUpTo_adicInverseImage hφ adj (fun m ↦ (h _ m (hV (.op m)).1 (V.property m)).1)
    fun m ↦ (h _ m (hV (.op m)).1 (V.property m)).2

end WebsterWilliamson
