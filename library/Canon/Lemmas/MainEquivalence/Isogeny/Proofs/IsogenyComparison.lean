import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.Centre.DeterminantLine
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.DirectImageRetraction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenousFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.RunDeterminants
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Langlands functors along an isogeny

Let `G₁ ⟶ G₂` be an isogeny with kernel `F`, and let `e₁`, `e₂` be the left adjoints of the
Langlands functors of the two groups.  Local systems of the dual of `G₂` induce local systems of the
dual of `G₁`, by a map `q`.  If the Satake functor of `G₁` is the pullback of that of `G₂`, then
`e₂ (q^* E)` is the direct image of `e₁ E` from the bundles of `G₁` to those of `G₂`.  The map from
`e₁ E` onto its part fixed by `F` factors through the inverse image of `e₂ (q^* E)`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isogenyComparison`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits
  DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence LanglandsTheory.BunPicard
  SatakeTheory.CoarseFunctor MonoidalCategory
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **Langlands functors along an isogeny**: the maps between their left adjoints. -/
theorem exists_isogenyComparison (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    {φd : Hd₁ →ₐc[k] Hd₂} (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X))
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) :
    ∃ (e : StackLine.Iso D₁.L (D₂.L.pullback (bunStackMap X (isogenyHom φ))))
      (v : D₁.e ⟶ hoPull (localSystemsMap X r) ⋙ D₂.e ⋙
        pullHalfTwisted (bunStackMap X (isogenyHom φ)) e)
      (t : hoPull (localSystemsMap X r) ⋙ D₂.e ⋙
        pullHalfTwisted (bunStackMap X (isogenyHom φ)) e ⟶ D₁.e),
      (∀ E, (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo (v.app E)) ∧
      (∀ E, v.app E ≫ t.app E = (centreAverage k (centralAction hj fun z =>
        bunCentre_mem_lineStabiliser hj z D₁.isDetLine)).app (D₁.e.obj E)) ∧
      ∀ E A, (∀ (ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X),
        (∀ s : X ⟶ ξ.tot, s ≫ ξ.proj ≠ 𝟙 X) →
        ∀ e' (g : A ⟶ (translation hj ξ e').obj (D₁.e.obj E)),
          (∀ z, g ≫ (centralAction hj (fun z =>
            bunCentre_mem_lineStabiliser hj z D₁.isDetLine) z).app _ = g) → g = 0) →
        ∀ w : A ⟶ (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj
          (D₂.e.obj ((hoPull (localSystemsMap X r)).obj E)), w ≫ t.app E ≫ v.app E = w := by
  obtain ⟨e, v, hv⟩ := exists_isUniversalArrowTo_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS
  obtain ⟨t, ht⟩ := exists_retraction_of_isUniversalArrowTo h₁ h₂ h hj e
    (fun z => bunCentre_mem_lineStabiliser hj z D₁.isDetLine) v hv
  exact ⟨e, v, t, hv, ht⟩

end SatakeTheory.MainEquivalence

end
