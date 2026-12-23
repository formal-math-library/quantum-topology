import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Isogeny.BundleCovering

/-!
# The kernel of an isogeny and inverse images of crystals

The kernel of an isogeny of groups acts on the bundles of the source by automorphisms that the
isogeny forgets. So it acts trivially on the half-twisted crystals that are inverse images.

## Main results

* `SatakeTheory.MainEquivalence.crystalCentre_app_pullHalfTwisted`: elements of the centre.
* `SatakeTheory.MainEquivalence.centralAction_app_pullHalfTwisted`: the kernel of an isogeny.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement SSet HopfAlgebra LanglandsTheory.BunPicard
open _root_.MainEquivalence (IsIsogeny)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- Elements of the centre that a morphism takes to identities act trivially on inverse images. -/
theorem crystalCentre_app_pullHalfTwisted {k : Type u} [Field k] [CharZero k]
    {X Y : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y}
    {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (e : StackLine.Iso M (L.pullback F))
    {β : lineStabiliser M} (hβ : ∀ b, F.map (β.1.1.app b) = 𝟙 _)
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    (crystalCentre M β).app ((pullHalfTwisted F e).obj N) = 𝟙 _ := by
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe M).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  refine (ofHalfTwisted M).map_injective ((map_crystalCentre_app _ _).trans ?_)
  refine (LanglandsTheory.sheafPullback_map_hoCentre_app (squareRootGerbeMap F e) (rootCentre M β) 1
    (fun P ↦ SquareRootPoint.Hom.ext (hβ P.point) rfl) ((ofHalfTwisted L).obj N)).symm.trans ?_
  rw [map_one]
  exact CategoryTheory.Functor.map_id _ _

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁}
  {f : Λ₂ →+ Λ₁} [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))}

/-- **The kernel of an isogeny acts trivially** on inverse images of half-twisted crystals. -/
theorem centralAction_app_pullHalfTwisted (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f))
    {L₂ : StackLine (bunStack X (hopfGroup k H₂))} {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L₁)
    (e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ))))
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range)))
    (N : StableHomotopy (isStableCategory_halfTwisted L₂)) :
    (centralAction hj hL z).app ((pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj N) = 𝟙 _ :=
  crystalCentre_app_pullHalfTwisted e (β := (bunCentre hj).codRestrict _ hL z)
    (bunStackMap_map_centralHom hj (isPullback_centralMul h₁ h₂ h).1.w z) N

end SatakeTheory.MainEquivalence

end
