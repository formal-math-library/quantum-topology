import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Factorisation.OperationParts
import Canon.Lemmas.SatakeTheory.Factorisation.RootedFactorisation

/-!
# Factorisation of chains with roots of a reductive group

For a connected reductive group the laws of relative determinants of runs hold, so every
operation with Hecke output in which no Hecke input precedes another has parts that single out
its inputs, and over every algebra its chains with roots are the families over those parts with
the points of one tuple, disjoint for different clusters.

## Main results

* `SatakeTheory.Factorisation.exists_isEquivalence_partsFunctor_of_reductive`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsSpectral
open LanglandsStatement.FactorisationOperation HopfAlgebra

namespace SatakeTheory.Factorisation

/-- **Chains with roots factorise over disjoint loci** for a connected reductive group. -/
theorem exists_isEquivalence_partsFunctor_of_reductive {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {ρ : FactorisationOperation.{u + 1}} (hρ : ∀ a b, ¬ Precedes ρ a b)
    (hk : (colour ρ).isHecke = true) (R : CommAlgCat.{u} k) :
    ∃ (P : heckeInputs ρ → FactorisationOperation.{u + 1}) (f : ∀ a, ρ ⟶ P a)
      (hlift : HasLifts (RootedChainPoint.toBase.{u} k H X))
      (hfac : HasFactors (RootedChainPoint.toBase.{u} k H X)),
      (∀ a, IsInputPart (f a) a.1) ∧ (partsFunctor f R hlift hfac).IsEquivalence := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  choose P f hf using fun a : heckeInputs ρ => exists_isInputPart ρ a
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
      ∃ p : A.RunDet D →ₛₗ[g.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed g h x y ↔ y = p x :=
    fun {_ _} g {_ _} h => exists_runPushMap hH g h
  have hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap g.operation D₁ E₁) (h₂ : RootSet.IsComap g.operation D₂ E₂)
      (h₃ : RootSet.IsComap g.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed g h₁ a₁ b₁ → ChainPoint.IsRunPushed g h₂ a₂ b₂ →
        ChainPoint.IsRunPushed g h₃ a₃ b₃ → A.IsRunComposite h a₁ a₂ a₃ →
          B.IsRunComposite h' b₁ b₂ b₃ :=
    fun {_ _} g {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH g h₁ h₂ h₃ h h'
  have hmul := fun (Q : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet Q.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH Q h
  refine ⟨P, f, hasLifts_toBase hinv hpush hmul hcomp, hasFactors_toBase hpush, hf,
    isEquivalence_partsFunctor hρ hk f hf R _ _ hinv hpush hmul hcomp ?_ ?_⟩
  · exact fun Q {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH Q h₁₂ h h₂₃ h'
  · exact fun Q {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap Q hH h h'

end SatakeTheory.Factorisation

end
