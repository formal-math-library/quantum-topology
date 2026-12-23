import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Contraction
import Canon.Lemmas.MainEquivalence.Torsors.CovectorForms
import Canon.Lemmas.MainEquivalence.Torsors.GluedCovectors

/-!
# Limits of covectors of a half-twisted crystal

Suppose a half-twisted crystal on the stack of bundles has a covector that is nilpotent and regular
at the generic point of the curve. The torus contracts this covector to the one of a split pair, so
the crystal has it too.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.exists_isSplitCovector`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry
  DerivedGeometry.ClassicalPrestack ClassicalLanglands HopfAlgebra LanglandsStatement
  MonoidalCategory Opposite
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b b' : D.P.Base}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}

/-- **The covector of a split pair as a limit.** -/
theorem IsCovectorOf.exists_isSplitCovector (hξ : IsCovectorOf α ξ)
    (hG : HopfAlgebra.IsReductive k H) (hsurj : Function.Surjective D.torus)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {p : RootPair X D b}
    (hp : IsCovectorAt (D.loopUnipotent b') {i | b.IsPos i} p ξ) :
    ∃ (T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (ξ' : Covector (X := bunStack X (hopfGroup k H))
        (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H))),
      IsSplitCovector p ξ' ∧ IsCovectorOf α ξ' := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have h := hp.exists_contractedForm hμ hsurj hb'
  obtain ⟨C, B, σ, m, t, l, ℓ, hl', hm, hσ, hℓ, hl, hd, hd', hη⟩ := h
  obtain ⟨T', σ', hσ'⟩ := BunG.TwoChartTorsor.exists_isGluedFrame (D.tor t)
  have h := exists_restriction_family_eq C T'
  obtain ⟨E', B', rfl⟩ := h
  let l' := ((l.isTransitionForm hσ hl).contractedForm_zero hm hℓ).adjointForm hσ'
  refine ⟨E', l'.covector hμ, isSplitCovector_covector hσ' hℓ (fun κ ↦ rfl) hd hd' hη hμ, ?_⟩
  rw [← hl'] at hξ
  exact hξ.of_contraction hμ hG hm hσ hσ' hℓ hl fun κ ↦ rfl

end SatakeTheory.MainEquivalence
