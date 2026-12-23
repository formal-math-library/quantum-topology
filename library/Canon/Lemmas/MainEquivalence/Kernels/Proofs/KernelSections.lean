import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses

/-!
# Kernels of colours by sections

The colour of a sheaf goes to a section of correspondences, whose sheaf on the chains of bundles is
the kernel by which the colour acts.

## Main result

* `MainEquivalence.IsActionKernelClass.exists_section`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat LanglandsTheory
  LanglandsStatement Limits Simplicial SatakeTheory SatakeTheory.MainEquivalence SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The class of a kernel** is that of the sheaf of a section. -/
theorem IsActionKernelClass.exists_section
    {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
    {f : SheafClasses (labelsActionFibre L e).deRham} (h : IsActionKernelClass S hG e a f) :
    ∃ (O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)
      (v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (LanglandsTheory.colourChain.{u} n) ⟶ moduleFamily k)
      (hv : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (LanglandsTheory.colourChain.{u} n) v), sheafClass O = a ∧
      (S.app _ ((fromSpreadSheaves X BG n).app _ O).1).1 = ⟨_, v, hv⟩ ∧
        sheafClass (labelsChainSheaf hG e hv) = f := by
  obtain ⟨O, c, hO, hc, rfl⟩ := h
  obtain ⟨v, hv, h⟩ := exists_labelsSection ((toFullFibre _ _).app _ c)
  exact ⟨O, v, hv, hO, (congrArg Subtype.val hc).symm.trans h, congrArg sheafClass (congrArg
    ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv h)).symm⟩

end MainEquivalence

end
