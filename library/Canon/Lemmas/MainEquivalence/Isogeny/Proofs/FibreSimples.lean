import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FibreRestriction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianAdjoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianFields
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianPullback
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedSimples
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.TriangleSimples
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction

/-!
# Simple perverse crystals on affine Grassmannians, along a map of groups

The restriction of a half-twisted crystal to the affine Grassmannian at a point of the curve is
negated by the sign of the roots.  Let it be a simple perverse crystal without values at the points
that do not lift along a map of groups.  Then its pullback is simple perverse too.

## Main results

* `MainEquivalence.negatedCrystals_fibreRestriction`: the sign of the roots.
* `MainEquivalence.isSimplePerverse_fibreRestriction_localHeckePullback`: pullbacks of simple
  perverse crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsTheory HopfAlgebra Limits
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory hiding hoPullback
open SatakeTheory.MainEquivalence (isogenyHom)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace MainEquivalence

section Negated

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **The restriction of a half-twisted crystal to an affine Grassmannian** is negated by the sign
of the roots. -/
theorem negatedCrystals_fibreRestriction {M : (localHeckeSheaves k H X) _⦋0⦌} (hT : IsHalfTwisted M)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    negatedCrystals ((grassmannianGerbeAt (H := H) x).hoCentre (pointSign x))
      (SSet.hoObj (fibreRestriction M hM x)) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have h₁ := SatakeTheory.LocalHecke.negatedCrystals_grassmannianRestriction
    (leftFibrations_chains hH).1 hH (x := ⟨M, (vertex_mem_fibre_iff _ _ _).2 hM⟩) hM hT
  have h₂ := SatakeTheory.negatedCrystals_hoPullback (grassmannianGerbeAt.inclusion x)
    (β := pointSign x) (γ := grassmannianSign k H X 0) (fun _ => rfl) h₁
  exact h₂

end Negated

section Simple

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] (B : BorelTorus k H₁ Λ₁)
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ) (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁)
  (hH₂ : IsReductive k H₂) {M : (localHeckeSheaves k H₂ X) _⦋0⦌} (hT : IsHalfTwisted M)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

include B hi hH₁ hH₂ hT in
/-- **Simple perverse crystals on an affine Grassmannian pull back to simple perverse crystals**
along a map of groups, for half-twisted crystals without values at the points that do not lift. -/
theorem isSimplePerverse_fibreRestriction_localHeckePullback
    (hz : fibreRestriction M hM x ∈ zeroCrystals _ (pointsOff (grassmannianFibreMap hφ hH₂ x)))
    (h : IsSimplePerverse _ (fibreRestriction M hM x)) :
    IsSimplePerverse _ (fibreRestriction ((localHeckePullback hφ X).app _ M) hM x) := by
  have e := fibreRestriction_eq_pullback x
    (grassmannianRestriction_localHeckePullback hφ hH₂ 0 M hM)
  have hff := bijective_grassmannianFibreMap_map hφ x hi hH₁ hH₂
  have hΦ := isUniversallyLeftAdjointable_grassmannianFibreMap hφ x hi hH₁ hH₂
  have hP := isSeenAtFields_grassmannianFibre x hH₂
  have hg := liftsGenerically_grassmannianFibreMap hφ hH₁ hH₂ x
  have hn := negatedCrystals_fibreRestriction hH₁ (isHalfTwisted_localHeckePullback hφ hT) hM x
  rw [e] at hn ⊢
  refine isSimplePerverse_of_distTriang hH₁ B x ?_ ?_ hn fun T hT h₁ h₂ h₂' h₃ =>
    isIso_of_isSimplePerverse_of_distTriang hff hΦ hP hg hz h hT h₁ h₂ h₂' h₃
  · obtain ⟨N, ⟨i⟩, hN⟩ := exists_isShift_isPerverse_pullback hff hΦ hP hg (s := 0) hz
      ⟨_, ⟨Iso.refl _⟩, h.1⟩
    exact isPerverse_of_retract (Retract.ofIso i) hN
  · intro h₀
    let M₀ : StableHomotopy (isStableCategory_qcoh (grassmannianGerbeAt (H := H₂) x).deRham) :=
      SSet.hoObj (fibreRestriction M hM x)
    have h' : 𝟙 M₀ = 0 := (bijective_hoPullback_map_of_pointsOff hff hΦ hP (M := M₀) (N := M₀) hz).1
      (h₀.eq_of_src _ _)
    exact ((h.2 _ h.1 (𝟙 _) fun _ _ _ _ h =>
      (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))).1 inferInstance)
      ((FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh _)).2
        ((IsZero.iff_id_eq_zero M₀).2 h'))

end Simple

end MainEquivalence

end
