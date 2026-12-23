import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AgreeingJoins
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConvolvedKernels

/-!
# The universal arrow to the kernel of a convolution

The kernel of a convolution of two sheaves gets a universal arrow from the product of their kernels.
It is an isomorphism on the chains by which one of them acts trivially, if its crystal vanishes off
the trivial chains.

## Main results

* `SatakeTheory.MainEquivalence.isIso_map_chainSheaves`: the universal arrow is an isomorphism there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands SSet Simplicial DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsStatement.HeckeActionOperad LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh)
open SatakeTheory.LocalHecke
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.OneLabel (ZeroOver)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]
  {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)
  {d : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
    SSet.{u + 1}) _⦋0⦌}
  {c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌}
  {c' : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject r).points) : SSet.{u + 1}) _⦋0⦌}
  {c'' : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject t).points) : SSet.{u + 1}) _⦋0⦌}
  (hc : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (keepFirst n r)
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c)))
  (hc' : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r))
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c')))
  (hc'' : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (pairJoin q hq)
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c'')))
  (hx : (twistedIndex k H X).obj (HomotopyCategory.mk d.1) = (pairObject n r).points)
  {b : Fin 2}
  {D : (QCoh (localFibre hL (colourIdentity (pairObject n r).points b)).deRham : SSet.{u + 1}) _⦋0⦌}
  (hD : sheafClass D = pullbackClass (chainsIso hL (colourIdentity (pairObject n r).points b)).hom
      (crystalClass hL hx b)) (hz : ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj D))
  (hp : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd (pairJoin.{u} q hq) a =
    some (0 : Fin 1))
  {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ (joinDisc hL (pairJoin q hq)).toBasedCategory}
  (hψ : IsJointDisc hG hL (pairJoin q hq) e ψ)

include hH hc hc' hc'' hD hz hψ in
/-- **The universal arrow to the kernel of a convolution** is an isomorphism where one of the two
colours acts by trivial chains, if the crystal of this colour vanishes off these. -/
theorem isIso_map_chainSheaves {M : sheafColours (pairFibre L q hq e).deRham}
    {N : sheafColours (labelsActionFibre L e).deRham}
    {η : M ⟶ (colourPullback (deRhamMap (joinOfPair L q hq e))).obj N}
    (hη : (colourPullback (deRhamMap (joinOfPair L q hq e))).IsUniversalArrowTo η)
    (hM : toSkeleton M = pullbackClass (deRhamMap (firstOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ leftLabel n r)).app _ c)) *
      pullbackClass (deRhamMap (laterOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ rightLabel n r)).app _ c')))
    {Z : ClassicalPrestack k} {T : Z.toBasedCategory ⥤ᵇ (pairFibre L q hq e).toBasedCategory}
    (hT : ∀ z, (localTransport hL (toInputIdentity (hp b))).obj (ψ.obj (T.obj z)) ∈
      agreeing hL Set.univ) : IsIso ((colourPullback (deRhamMap T)).map η) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨θ, hθ⟩ := exists_isStronglyCocartesian_of_carries hc
  obtain ⟨θ', hθ'⟩ := exists_isStronglyCocartesian_of_carries hc'
  obtain ⟨θ'', hθ''⟩ := exists_isStronglyCocartesian_of_carries hc''
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) (keepFirst n r) θ
  have hy' := IsHomLift.codomain_eq (twistedIndex k H X) (Hom.points (actFirstMap n r)) θ'
  have hb := (by decide : ∀ b : Fin 2, Equiv.swap (0 : Fin 2) 1 b ≠ b ∧
    ∀ x, x = Equiv.swap (0 : Fin 2) 1 b ∨ x = b) b
  refine isIso_map_joint (Y := (pairObject.{u + 1} n r).points) hL hH hG hp hψ hθ'' hx hb.1 hb.2
    (isHecke_pair n r _) (isHecke_pair n r b) hD hz hη (hM.trans (Eq.symm
      ((Fin.prod_univ_two _).trans (congrArg₂ (· * ·) ?_ ?_)))) hT
  · exact (pullbackClass_firstOfPair hG hL hp hψ hx hH hθ hy).symm.trans
      (congrArg _ (sheafClass_chainSheaves hG hL _ c hy).symm)
  · exact (pullbackClass_laterOfPair hG hL hp hψ hx hH hθ' hy').symm.trans
      (congrArg _ (sheafClass_chainSheaves hG hL _ c' hy').symm)

end SatakeTheory.MainEquivalence

end
