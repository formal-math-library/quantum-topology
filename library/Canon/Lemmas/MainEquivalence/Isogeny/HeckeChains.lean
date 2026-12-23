import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.MainEquivalence.Isogeny.RootedCrossChains

/-!
# Chains of Hecke actions along an isogeny

Chains over the operations of Hecke actions are chains of modifications on the curve, chains on
discs or scalars, with the restrictions from the curve to discs.  An isogeny takes them to such
chains for a second group, over the same operations and algebras.

## Main definitions

* `MainEquivalence.heckeChainFunctor`

## Main results

* `MainEquivalence.heckeChainFunctor_toBase`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {χ : RatioFamily.{u, u + 1} L₂}
  (hχ : IsDetRatio χ)

variable (X) in
/-- The chains over the outputs other than the module, along an isogeny. -/
def partChainFunctor : PartChain k H₁ X ⥤ PartChain k H₂ X :=
  (rootedColourFunctor X hφ).sum (𝟭 (ScalarPoint k))

/-- **The chains of Hecke actions along an isogeny.** -/
def heckeChainFunctor :
    HeckeChain (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) ⥤ HeckeChain χ hχ :=
  Collage.mkFunctor (rootedGlobalFunctor X i ⋙ Collage.inclLeft)
    (partChainFunctor hφ X ⋙ Collage.inclRight)
    (fun _ B x => match B, x with
      | .inl _, x => rootedCrossMap hφ i hχ x
      | .inr _, x => x)
    (fun {A A'} f B x => by
      rcases B with B | B
      · exact rootedCrossMap_precomp hφ i hχ f x
      · rfl)
    (fun A {B B'} h x => by
      induction h using Sum.homInduction with
      | inl B B' h => exact rootedCrossMap_postcomp hφ i hχ x h
      | inr B B' h => rfl)

/-- The operation and the algebra are kept. -/
theorem heckeChainFunctor_toBase : heckeChainFunctor hφ i hχ ⋙ HeckeChain.toBase χ hχ =
    HeckeChain.toBase (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (A | B | s) <;> rfl
  · rintro (A | B) (A' | B') f
    · rfl
    · rcases B' with B' | s <;> rfl
    · exact PEmpty.elim f
    · change B ⟶ B' at f
      induction f using Sum.homInduction with
      | inl _ _ _ => rfl
      | inr _ _ _ => rfl

end MainEquivalence
