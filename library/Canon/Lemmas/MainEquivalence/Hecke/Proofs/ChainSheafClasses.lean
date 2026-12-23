import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs

/-!
# The classes of the kernels of Hecke colours

The kernel of a half-twisted Hecke colour is its D-module on the chains by which it acts.  Its class
is pulled back from that of the crystal of the colour, along the map to the discs of the labels.

## Main results

* `SatakeTheory.MainEquivalence.sheafClass_chainSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands SSet Simplicial
  Limits LanglandsStatement LanglandsTheory SatakeTheory.Tori LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.LocalHecke (chainsIso colourIdentity crystalClass twistedIndex)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A colour is a section of correspondences. -/
theorem exists_labelsSection {n : ℕ} (c : (fibre (automorphicFamily.proj k H X)
    (nerveEquiv.symm (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀), c.1.1 = ⟨_, v₀, hv₀⟩ := by
  have h := app_fibre_vertex c
  obtain ⟨⟨⟨σ, v, hv⟩, hm⟩, h₀⟩ := c
  obtain rfl : σ = colourChain n := h
  exact ⟨v, hv, rfl⟩

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)] {n s : ℕ} (e : Fin (n + 1) → Fin s)
  (c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌)

/-- **The class of the kernel of a colour** is that of its crystal on the discs. -/
theorem sheafClass_chainSheaves (hc : (twistedIndex k H X).obj
      (HomotopyCategory.mk ((toFullFibre _ _).app _ c).1) = (heckeObject n).points) :
    sheafClass ((chainSheaves hG e).app _ c) = pullbackClass (deRhamMap (actionDisc hG hL e))
      (pullbackClass (chainsIso hL (colourIdentity (heckeObject n).points (0 : Fin 1))).hom
        (crystalClass hL hc (0 : Fin 1))) := by
  obtain ⟨v₀, hv₀, h⟩ := exists_labelsSection ((toFullFibre (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points)).app _ c)
  have h₁ : (chainSheaves hG e).app _ c = labelsChainSheaf hG e hv₀ :=
    congrArg ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv₀ h)
  have h₂ : sheafClass (labelsSheaf hG hv₀ s) =
      pullbackClass (deRhamMap (labelsDiscChain hL hG n s)) (sheafClass (labelsDiscSheaf hL hv₀)) :=
    (congrArg sheafClass (labelsSheaf_eq_pullback hL hG hv₀)).trans
      (Prestack.pullbackClass_sheafClass _ _).symm
  rw [h₁, sheafClass_labelsChainSheaf, h₂, sheafClass_labelsDiscSheaf hL hv₀ h hc]
  exact (pullbackClass_deRhamMap_comp _ _ _).symm

end SatakeTheory.MainEquivalence

end
