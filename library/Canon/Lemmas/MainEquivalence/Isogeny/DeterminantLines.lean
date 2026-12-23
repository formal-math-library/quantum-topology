import Canon.Lemmas.MainEquivalence.Centre.TwistedDetLine
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointSections
import Canon.Lemmas.FurtherNotions.DetCohomology.BunMultiplicative
import Canon.MainEquivalence.IsogenyHom

/-!
# The determinant line goes along isogenies

An isogeny of reductive groups in characteristic zero has a bijective differential, so the Lie
algebras of both groups are isomorphic representations of the first group.  Hence the determinant
line on the stack of bundles of the first group is the inverse image of the determinant line of the
second.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_pullback_isogeny`: the two lines are isomorphic.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsStatement _root_.MainEquivalence _root_.MainEquivalence.LeviTwist

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁}

/-- A homomorphism with bijective differential identifies the adjoint representation of its source
with the restriction of that of its target. -/
def adjointRestrictIso (hφ : Function.Bijective (PointDerivation.map φ)) :
    (adjointComodule k H₂).restrict φ.toCoalgHom ≅ adjointComodule k H₁ :=
  FDComod.isoOfLinearEquiv (lieEquiv hφ) <| LinearMap.ext fun v => by
    have h := coact_lieEquiv hφ v
    rw [AlgHom.toLinearMap_id, LinearMap.lTensor_id] at h
    exact h

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}

/-- **The determinant line goes along isogenies.** -/
theorem nonempty_iso_pullback_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f) {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    (hL₁ : IsDetLine L₁) {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (hL₂ : IsDetLine L₂) :
    Nonempty (StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ)))) := by
  have d₁ := Bun.isLineBundle_detAdjoint H₁ X
  have d₂ := Bun.isLineBundle_detAdjoint H₂ X
  obtain ⟨i₁⟩ := nonempty_iso_sectionsLine hL₁ d₁
  obtain ⟨i₂⟩ := nonempty_iso_sectionsLine hL₂ d₂
  obtain ⟨a⟩ := nonempty_pullbackAlong_detAdjoint (X := X) φ
  obtain ⟨b⟩ := FurtherNotions.nonempty_normalisedDet_iso_of_iso (C := X)
    (Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := X.left) ⊤⟩)
    (adjointRestrictIso (h.bijective_map h₁ h₂))
  exact ⟨i₁.trans ((sectionsIso _ _ (a ≪≫ b).symm).trans ((sectionsPullbackIso φ d₂).symm.trans
    (i₂.symm.pullback _)))⟩

end SatakeTheory.MainEquivalence

end
