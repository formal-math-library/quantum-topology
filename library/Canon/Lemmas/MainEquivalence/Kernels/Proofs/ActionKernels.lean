import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints

/-!
# Kernels of the actions of colours

A Satake map takes sheaves on the spread classifying stack to Hecke colours.  A colour acts by the
chains on the curve with a D-module on them, its kernel.

## Main definitions

* `MainEquivalence.IsActionKernel`: the functor from sheaves to kernels.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsStatement.HeckeActionOperad
  SatakeTheory SatakeTheory.MainEquivalence AlgebraicGeometry
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The functor takes colours to the kernels of their actions. -/
def IsActionKernel (𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)) : Prop :=
  ∃ C : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      sectionsInto (LocalHecke.halfTwistedObjects k H X)
        (ComposableArrows.mk₀ (heckeObject n).points),
    AreNaturallyEquivalent (C ≫ toFullFibre _ _) (fromSpreadSheaves X BG n ≫ fibreMap S hS _) ∧
      Nonempty (toSheafColours _ ⋙ 𝒦 ≅ (hoFunctor.map (C ≫ chainSheaves hG e)).toFunctor)

end MainEquivalence

end
