import Canon.Lemmas.MainEquivalence.Comparison.Proofs.DatumExists
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeMap
import Canon.Lemmas.MainEquivalence.Isogeny.RunDeterminants

/-!
# Langlands functors along an isogeny

For an isogeny `G₁ → G₂` of reductive groups, crystals on the affine Grassmannians of `G₂` have
inverse images for `G₁`.  So a Satake functor of `G₂` gives one of `G₁`, and a Langlands functor of
`G₂` has one of `G₁` beside it that is built on this Satake functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_langlandsDatum_isogeny`: the Langlands functor of `G₁`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **A Langlands functor of `G₂` has a compatible one of `G₁`**, for an isogeny `G₁ → G₂`. -/
theorem exists_langlandsDatum_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (D₂ : LanglandsDatum X P₂ Pd₂) :
    ∃ (D₁ : LanglandsDatum X P₁ Pd₁) (r : D₂.BG ⟶ D₁.BG), D₁.θ = D₂.θ ∧
      IsInducedClassifyingMap φd D₂.η D₁.η r ∧
        AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
          (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X) := by
  obtain ⟨BG, η, hη⟩ : ∃ (BG : Prestack k) (η : classifyingPoints k Hd₁ ⟶ BG.obj),
      IsClassifyingStack k Hd₁ η :=
    have ⟨W, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k Hd₁)
    ⟨⟨W, hη.1⟩, η, hη⟩
  obtain ⟨r, hr⟩ := LanglandsTheory.exists_inducedMap D₂.isClassifyingStack hη φd
  have hS := isSatakeMap_isogeny (h.detTransfer h₁ h₂) h hd h₁ h₂ hd₁ hd₂ hdual₂ hη
    D₂.isClassifyingStack hr D₂.isSatakeMap
  have : InnerFibration (automorphicFamily.proj k H₁ X) :=
    (isCoCartesianFibration_fullSubfamily (SatakeTheory.isCoCartesianFibration_localHeckeSheaves h₁)
      (SatakeTheory.isPushforwardClosed_isHalfTwisted h₁)).1
  obtain ⟨D₁, hθ, r, hr, e⟩ := exists_langlandsDatum_of_isSatakeMap h₁ hd₁
    D₂.isLocallyFreeOfRank D₂.nonempty_iso hη hS (C := fun BG η S => ∃ r : D₂.BG ⟶ BG,
      IsInducedClassifyingMap φd D₂.η η r ∧ AreNaturallyEquivalentOver
        (automorphicFamily.proj k H₁ X) S (representationRestriction X r ≫ D₂.S ≫
          isogenyPullback (h.detTransfer h₁ h₂) X))
    ⟨r, hr, CatTransfer.areNaturallyEquivalentOver_rfl _⟩
  exact ⟨D₁, r, hθ, hr, e⟩

end SatakeTheory.MainEquivalence
