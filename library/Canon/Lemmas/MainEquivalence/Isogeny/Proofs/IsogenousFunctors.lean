import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointArrows
import Canon.Lemmas.MainEquivalence.Isogeny.DeterminantLines
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CarriedFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PlainPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.Isogeny.RunDeterminants
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.Coefficient

/-!
# Langlands functors of isogenous groups

Let `G₁ ⟶ G₂` be an isogeny, `r` the map of the classifying stacks of the dual groups, and `c₁` and
`c₂` the Langlands functors.  Inverse image of half-twisted crystals along the isogeny, followed by
`c₁`, is `c₂` followed by direct image along `r`.  So there are universal arrows from `e₁ E` to the
inverse image of `e₂ (r^* E)`, for the left adjoints `e₁` and `e₂` of `c₁` and `c₂`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_langlands_isogeny`
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_isogeny`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory HopfAlgebra DerivedGeometry.Prestack
  _root_.MainEquivalence LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor

noncomputable section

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

/-- **Langlands functors of isogenous groups**: inverse image of crystals corresponds to direct
image of sheaves on local systems. -/
theorem nonempty_iso_langlands_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    {φd : Hd₁ →ₐc[k] Hd₂} (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X))
    (e : StackLine.Iso D₁.L (D₂.L.pullback (bunStackMap X (isogenyHom φ))))
    {q : D₂.Sheaves ⥤ D₁.Sheaves} (adj : hoPull (localSystemsMap X r) ⊣ q) :
    Nonempty (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e ⋙
        StableHomotopy.map (isStableCategory_halfTwisted D₁.L) (isStableCategory_qcoh D₁.LS) D₁.c ≅
      StableHomotopy.map (isStableCategory_halfTwisted D₂.L) (isStableCategory_qcoh D₂.LS) D₂.c ⋙
        q) :=
  nonempty_iso_comp_directImage h₁ h₂ hd₁ D₁.isClassifyingStack D₁.isSatakeMap D₂.isSatakeMap
    (isCompactlyCorepresented_of_isVacuumCoefficient h₁ D₁.isVacuumCoefficient)
    D₁.hasLanglandsLaws
    (exists_plainMap_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁.isClassifyingStack
      D₂.isClassifyingStack hr D₁.isSatakeMap D₂.isSatakeMap hS e)
    (VacuumUnique.areNaturallyEquivalent_pullback_coefficient h₁ h₂ h e D₁.isVacuumCoefficient
      (hθ ▸ D₂.isVacuumCoefficient)) hd₂ D₂.isClassifyingStack
    (isCompactlyCorepresented_of_isVacuumCoefficient h₂ D₂.isVacuumCoefficient)
    D₂.hasLanglandsLaws adj

/-- **Left adjoints of the Langlands functors of isogenous groups**: universal arrows to inverse
images of crystals. -/
theorem exists_isUniversalArrowTo_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    {φd : Hd₁ →ₐc[k] Hd₂} (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X)) :
    ∃ (e : StackLine.Iso D₁.L (D₂.L.pullback (bunStackMap X (isogenyHom φ))))
      (v : D₁.e ⟶ hoPull (localSystemsMap X r) ⋙ D₂.e ⋙
        pullHalfTwisted (bunStackMap X (isogenyHom φ)) e),
      ∀ E, (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo (v.app E) := by
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  obtain ⟨e⟩ := nonempty_iso_pullback_isogeny h₁ h₂ h D₁.isDetLine D₂.isDetLine
  obtain ⟨q, ⟨adj⟩⟩ := exists_hoPull_adjunction
    (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack)
    (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₂ D₂.isClassifyingStack)
    (localSystemsMap X r)
  obtain ⟨α⟩ := nonempty_iso_langlands_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS e adj
  exact ⟨e, exists_natTrans_isUniversalArrowTo D₁.adj D₂.adj adj α⟩

end SatakeTheory.MainEquivalence

end
