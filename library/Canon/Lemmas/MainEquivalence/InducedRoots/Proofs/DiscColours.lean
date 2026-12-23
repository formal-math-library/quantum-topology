import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs

/-!
# Colours on chains and on their discs

The sheaf of a colour with one label on the chains over its action is the pullback of its sheaf on
the discs of the chains.

## Main result

* `MainEquivalence.sheafClass_labelsChainSheaf_eq_disc`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory ClassicalLanglands DerivedGeometry
  InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral
  LanglandsTheory SSet SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} (e : Fin 1 → Fin s)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The sheaf of a colour with one label on chains** is its sheaf on their discs. -/
theorem sheafClass_labelsChainSheaf_eq_disc : sheafClass (labelsChainSheaf hG e hv₀) =
    pullbackClass (deRhamMap (curveToDisc hL hG e)) (sheafClass (discSheaf hL hv₀)) := by
  refine (sheafClass_chainSheaf hG hv₀ (e := e)).trans ?_
  rw [colourSheaf_eq_pullback hL hG s hv₀, ← Prestack.pullbackClass_sheafClass,
    ← Tori.pullbackClass_deRhamMap_comp]

end MainEquivalence
