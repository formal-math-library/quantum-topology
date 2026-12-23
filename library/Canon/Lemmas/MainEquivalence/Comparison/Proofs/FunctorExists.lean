import Canon.Lemmas.MainEquivalence.Comparison.Proofs.DatumExists

/-!
# Langlands functors of a Satake functor

## Main results

* `SatakeTheory.MainEquivalence.exists_langlandsFunctor_of_isSatakeMap`: each Satake functor has a
  Langlands functor with a left adjoint.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Each Satake functor has a Langlands functor** with a left adjoint, for each square root of the
canonical bundle. -/
theorem exists_langlandsFunctor_of_isSatakeMap (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) :
    ∃ (L : StackLine (bunStack X (hopfGroup k H)))
      (coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
      (c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG))
      (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L)),
      IsDetLine L ∧ CoarseFunctor.IsVacuumCoefficient P θ coeff ∧
        SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c ∧
        Nonempty (e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c) := by
  obtain ⟨⟨θ, BG', η', L, S', coeff, c, e, _, _, _, hL, _, hcoeff, hc, hc', adj⟩, rfl, h⟩ :=
    exists_langlandsDatum_of_isSatakeMap hG hGd hθ hθω hη hS
      (C := fun BG' η' S' => (⟨BG', η', S'⟩ : Σ (BG : Prestack k)
        (_ : classifyingPoints k Hd ⟶ BG.obj),
        representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) = ⟨BG, η, S⟩) rfl
  cases h
  exact ⟨L, coeff, c, e, hL, hcoeff, hc, hc', ⟨adj⟩⟩

end SatakeTheory.MainEquivalence

end
