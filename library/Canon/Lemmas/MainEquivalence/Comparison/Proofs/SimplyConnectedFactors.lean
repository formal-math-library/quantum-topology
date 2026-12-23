import Canon.Lemmas.MainEquivalence.Comparison.Proofs.DatumExists
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductSatake
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.SimplyConnected
import Canon.Lemmas.MainEquivalence.Translates.Proofs.TorusFactors
import Canon.Lemmas.MainEquivalence.Translates.TrivialBundles

/-!
# Langlands functors of simply connected factors

Satake functors of simply connected groups are unique.  So a Langlands functor of a product has its
coefficients in any Langlands functors of simply connected factors with the same square root of the
canonical bundle, and in one of a torus factor.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairFactors`: two simply connected factors.
* `SatakeTheory.MainEquivalence.exists_torusFactor`: a simply connected factor and a torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra FDComod
  SatakeTheory.CoarseFunctor TensorProduct
open _root_.MainEquivalence (isReductive_tensorProduct isogenyPullback representationRestriction
  rightTransfer)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (lineClassAlong)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)} {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}
  (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁) (h₁ : P₁.IsDual Pd₁)
  (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) (h₂ : P₂.IsDual Pd₂)
  (hQ : _root_.MainEquivalence.IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)

include hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hQ hQd

/-- **Coefficients in simply connected factors**: Langlands functors take them to direct images. -/
theorem exists_pairFactors (hP₁ : AddSubgroup.closure P₁.positiveCoroots = ⊤)
    (hP₂ : AddSubgroup.closure P₂.positiveCoroots = ⊤) (D : LanglandsDatum X Q Qd)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) (hθ₁ : D₁.θ = D.θ)
    (hθ₂ : D₂.θ = D.θ) {q₁ : D.BG ⟶ D₁.BG}
    (hq₁ : IsInducedClassifyingMap (includeLeftBialgHom k Hd₁ Hd₂) D.η D₁.η q₁)
    {q₂ : D.BG ⟶ D₂.BG}
    (hq₂ : IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) D.η D₂.η q₂) :
    ∃ (E : LanglandsDatum.FactorFunctors (includeLeftBialgHom k Hd₁ Hd₂)
        (includeRightBialgHom k Hd₁ Hd₂) D D₁ D₂)
      (E' : LanglandsDatum.FactorFunctors (includeRightBialgHom k Hd₁ Hd₂)
        (includeLeftBialgHom k Hd₁ Hd₂) D D₂ D₁),
      E.q₁ = q₁ ∧ E.q₂ = q₂ ∧ E'.q₁ = q₂ ∧ E'.q₂ = q₁ ∧
      E.IsEquivariant (includeLeftBialgHom k H₁ H₂) (includeRightBialgHom k H₁ H₂) ∧
      E'.IsEquivariant (includeRightBialgHom k H₁ H₂) (includeLeftBialgHom k H₁ H₂) := by
  have hG := (isReductive_tensorProduct hG₁ hG₂).1
  obtain ⟨-, -, -, E, E', ⟨e₁, e₂, -⟩, ⟨e₁', e₂', -⟩, hE, hE'⟩ := exists_factorFunctors_of_satake
    hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hG hQ hQd D D₁ D₂ hθ₁ hθ₂ hq₁ hq₂
    (areNaturallyEquivalentOver_of_closure_positiveCoroots hG₁ hGd₁ h₁ hP₁ D₁.isClassifyingStack
      D₁.isSatakeMap (hQ.isSatakeMap_left hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack
        D.isSatakeMap _ D₁.isClassifyingStack hq₁))
    (areNaturallyEquivalentOver_of_closure_positiveCoroots hG₂ hGd₂ h₂ hP₂ D₂.isClassifyingStack
      D₂.isSatakeMap (hQ.isSatakeMap_right hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack
        D.isSatakeMap _ D₂.isClassifyingStack hq₂))
  exact ⟨E, E', e₁, e₂, e₁', e₂', hE, hE'⟩

/-- **Coefficients for a torus factor**: let the first factor be simply connected and the second a
torus.  The coefficient in the torus kills the crystals that vanish over the bundles with a trivial
line along a character of the torus. -/
theorem exists_torusFactor (hP₁ : AddSubgroup.closure P₁.positiveCoroots = ⊤)
    (hT : Function.Injective P₂.torus) (D : LanglandsDatum X Q Qd) (D₁ : LanglandsDatum X P₁ Pd₁)
    (hθ : D₁.θ = D.θ) :
    ∃ (D₂ : LanglandsDatum X P₂ Pd₂)
      (E : LanglandsDatum.FactorFunctors (includeLeftBialgHom k Hd₁ Hd₂)
        (includeRightBialgHom k Hd₁ Hd₂) D D₁ D₂)
      (E' : LanglandsDatum.FactorFunctors (includeRightBialgHom k Hd₁ Hd₂)
        (includeLeftBialgHom k Hd₁ Hd₂) D D₂ D₁),
      E'.q₁ = E.q₂ ∧ E'.q₂ = E.q₁ ∧
      E.IsEquivariant (includeLeftBialgHom k H₁ H₂) (includeRightBialgHom k H₁ H₂) ∧
      E'.IsEquivariant (includeRightBialgHom k H₁ H₂) (includeLeftBialgHom k H₁ H₂) ∧
      ∀ (χ : hopfGroup k H₂ ⟶ multiplicativeGroup k) [IsMonHom χ] (N : D.Crystals),
        ZeroOver {a | lineClassAlong (isogenyHom (includeRightBialgHom k H₁ H₂) ≫ χ)
          (BunPoint.torsor (SquareRootPoint.point (L := D.L) a)) = 1} ((ofHalfTwisted D.L).obj N) →
            Limits.IsZero (E.κ₁.obj N) := by
  have hG := (isReductive_tensorProduct hG₁ hG₂).1
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨B, η, -, hη, -⟩ := exists_classifyingStack_point k Hd₂ (isEquivalence_toAnimated k)
  obtain ⟨r₂, i₂⟩ := exists_inducedMap D.isClassifyingStack hη (includeRightBialgHom k Hd₁ Hd₂)
  obtain ⟨q₁, hq₁⟩ := exists_inducedMap D.isClassifyingStack D₁.isClassifyingStack
    (includeLeftBialgHom k Hd₁ Hd₂)
  have : InnerFibration (automorphicFamily.proj k H₂ X) :=
    (isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hG₂)
      (isPushforwardClosed_isHalfTwisted hG₂)).1
  obtain ⟨D₂, hθ₂, q₂, hq₂, hS₂⟩ := exists_langlandsDatum_of_isSatakeMap hG₂ hGd₂
    D.isLocallyFreeOfRank D.nonempty_iso hη
    (hQ.isSatakeMap_right hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack D.isSatakeMap
      (rightTransfer hG₂ hG) hη i₂)
    (C := fun BG η S => ∃ q : D.BG ⟶ BG,
      IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) D.η η q ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) S
        (representationRestriction X q ≫ D.S ≫ isogenyPullback (rightTransfer hG₂ hG) X))
    ⟨_, i₂, CatTransfer.areNaturallyEquivalentOver_rfl _⟩
  obtain ⟨C, -, -, E, E', ⟨e₁, e₂, h, -⟩, ⟨e₁', e₂', -⟩, hE, hE'⟩ := exists_factorFunctors_of_satake
    hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hG hQ hQd D D₁ D₂ hθ hθ₂ hq₁ hq₂
    (areNaturallyEquivalentOver_of_closure_positiveCoroots hG₁ hGd₁ h₁ hP₁ D₁.isClassifyingStack
      D₁.isSatakeMap (hQ.isSatakeMap_left hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack
        D.isSatakeMap _ D₁.isClassifyingStack hq₁)) hS₂
  refine ⟨D₂, E, E', e₁'.trans e₂.symm, e₂'.trans e₁.symm, hE, hE', fun χ _ N hN => ?_⟩
  rw [h]
  refine isZero_map_of_lineClassAlong_eq_one C.lineIso C.toPair (χ := χ)
    ?_ C.isMapsAlong_toLeft hN
  have := lineClassAlong_groupPoint hT C.right.isRhoTorsor C.right.bundle χ
  rwa [← C.right.point_eq] at this

end SatakeTheory.MainEquivalence

end
