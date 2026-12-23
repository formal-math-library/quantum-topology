import Canon.Lemmas.MainEquivalence.InducedRoots.LeviSplitting
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LocalFrames
import Canon.Lemmas.MainEquivalence.RootRatio.Proofs.StepScalars
import Canon.MainEquivalence.RadicalLine

/-!
# Half-twisted crystals on the chains of bundles of a Levi subgroup

Let `M` be a Levi subgroup of a reductive group `G`.  A crystal on the loops of `G` gives a
half-twisted crystal on the chains of `G`-bundles on the curve with one label.  On the chains that
come from chains of `M`-bundles it is the half-twisted crystal that its restriction to the loops of
`M` gives.

## Main results

* `MainEquivalence.exists_rootProduct`: the canonical roots of a chain of `M`-bundles times the
  quotients of the values of the determinant line of the unipotent radical are those of the chain of
  `G`-bundles.
* `MainEquivalence.exists_leviCrystals_iso`: half-twisted crystals on chains of `M`-bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet
open PositiveGradedBialgebra SatakeTheory.Parabolic
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.HeckeActionOperad SatakeTheory.OneLabel SatakeTheory.Tori
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) (hH' : IsReductive k H')
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)] (hρ : (colour ρ).isHecke = true)
  {l : Λ →+ ℤ} {π : H →ₐc[k] H'} (B : BorelTorus k H Λ)
  (hπ : ∀ a ∈ fixedIdeal (innerAction B.torus) l, π a = 0)
  (hinj : Function.Injective (PointDerivation.map π))
  (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal (innerAction B.torus) l) ↔
    ∃ η, PointDerivation.map π η = ξ) {θ : X.left.Modules}
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))

include hinj hrange hθω hρ in
/-- **Canonical roots of chains of a Levi subgroup.**  On the chains with one label of a smooth
cover the canonical roots for the Levi subgroup times the quotients of the values of the determinant
line of the unipotent radical are canonical roots for the group. -/
theorem exists_rootProduct : ∃ (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (F' : AdjointForm k H')
    (P : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H')))
    (hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B), (∀ B, P B → B.operation = ρ) ∧
      (∀ {B B'}, (B ⟶ B') → B'.operation = ρ → P B → P B') ∧
      HoldsSmoothLocally (X := chainsOver k H' X ρ) (fun b => P b.1) ∧
      Nonempty (RootProduct hH hH' (radicalLine (innerAction B.torus) hπ hθ) hP) := by
  obtain ⟨F⟩ := nonempty_adjointForm hH
  let S := LeviTwist.leviSplitting hH B F hπ hinj hrange
  obtain ⟨𝒜, ⟨M⟩⟩ := nonempty_stepScalars hθ hθω S.pos
  exact ⟨𝒜, F, _, hasStepFrames 𝒜 S ρ, _, fun B hB => hB.1, hasStepFrames_of_hom hH hH' S,
    holdsSmoothLocally_hasStepFrames hH hH' S hρ, nonempty_rootProduct_hasStepFrames hH hH' S M⟩

include hinj hrange hθω in
/-- **Half-twisted crystals on the chains of bundles of a Levi subgroup.**  The half-twisted crystal
of a crystal on the loops of the group, on the chains that come from the Levi subgroup, is that of
its restriction to the loops of the Levi subgroup. -/
theorem exists_leviCrystals_iso : ∃ (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (F' : AdjointForm k H'), ∀ {L : StackLine (bunStack X (hopfGroup k H))}
      {L' : StackLine (bunStack X (hopfGroup k H'))}
      (i : StackLine.Iso (L'.tensor ((radicalLine (innerAction B.torus) hπ hθ).tensor
        (radicalLine (innerAction B.torus) hπ hθ))) (L.pullback (bunHopfMap X π)))
      {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
      {hχ' : IsDetRatio χ'} (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
      (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
      (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
      (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {s : ℕ} (e : Fin 1 → Fin s)
      {I : Type} [Nonempty I] (c : I → ChainNode discOperation.{u}),
        Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL c ⋙
            crystalPullback ((inducedFibre i _).comp (curveToDisc hL hG e)) ≅
          (crystalPullback (T' := loopPrestack k H' I) (T := loopPrestack k H I)
              (LoopChain.induce π I) ⋙
            rootedCrystals hH' 𝒜 F' hasOneLabel_discOperation hL' c) ⋙
              crystalPullback (curveToDisc hL' hG' e)) := by
  have := (hasOneLabel_discOperation.{u}).subsingleton
  obtain ⟨𝒜, F, F', P, hP, h₀, h₁, h₂, ⟨M⟩⟩ :=
    exists_rootProduct hH hH' (hasOneLabel_discOperation.{u}).isHecke B hπ hinj hrange hθ hθω
  exact ⟨𝒜, F, F', fun {_ _} i {_ _ _ _} hL hL' hG hG' {_} e {_} _ c =>
    nonempty_crystals_iso hH hH' i h₀ h₁ h₂ M hL hL' hG hG' e c⟩

end MainEquivalence
