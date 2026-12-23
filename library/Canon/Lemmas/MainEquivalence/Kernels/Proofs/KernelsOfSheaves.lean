import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses

/-!
# The functor from sheaves to the kernels of their actions

A map from the family of representations to that of half-twisted crystals takes sheaves on the
spread classifying stack to Hecke colours, which act by their kernels.  This is a functor.

## Main result

* `MainEquivalence.exists_isActionKernel`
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
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hL in
/-- **There is a functor from sheaves to kernels.** -/
theorem exists_isActionKernel : ∃ 𝒦, IsActionKernel hS hG e 𝒦 := by
  obtain ⟨_, _, G, h, h'⟩ := isEquivalence_halfTwistedSections hL (heckeObject.{u + 1} n).points
  let F := fromSpreadSheaves X BG n ≫ fibreMap S hS _
  let T := toSheafColours (spreadPrestack X BG (Labels.{u} n))
  have : T.IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor (spreadPrestack X BG (Labels.{u} n)))
  exact ⟨T.inv ⋙ (hoFunctor.map ((F ≫ G) ≫ chainSheaves hG e)).toFunctor, F ≫ G,
    AreNaturallyEquivalent.comp_left h' F,
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight T.asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _⟩⟩

end MainEquivalence

end
