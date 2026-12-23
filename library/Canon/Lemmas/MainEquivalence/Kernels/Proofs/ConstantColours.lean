import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantLines

/-!
# Hecke colours at a constant point of the curve

The colour of a representation is a crystal on the discs of its chains times a line with connection
on the curve.  On chains at a constant point the line is trivial, and so the colour is the crystal.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_chainSheaf_iso`
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  InfinityCat LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement SSet
  SatakeTheory.CoarseFunctor SatakeTheory.LocalHecke SatakeTheory.OneLabel SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The colour of a representation on chains at a constant point** is its crystal. -/
theorem nonempty_chainSheaf_iso {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {V : FDComod.{u, u} k Hd} {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : IsKernelUpToLine hL η S V J) {v : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀)
    (h₀ : (S.app _ v).1 = ⟨_, v₀, hv₀⟩) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {T : ClassicalPrestack k}
    (c : T.toBasedCategory ⥤ᵇ (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory)
    {y : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (β : c.comp (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
      y.comp (withConstant x (squareRootGerbe L))) :
    Nonempty ((colourPullback (deRhamMap c)).obj
        ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ≅
      (toSheafColours _).obj ((crystalPullback (c.comp ((chainColour hG id).comp
        (discChain hL hG (0 + 1))))).obj J)) := by
  obtain ⟨l, hl, h⟩ := hJ
  let d := (chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp (discChain hL hG (0 + 1))
  have h₁ : pullbackClass (deRhamMap (c.comp d)) (sheafClass (discSheaf hL hv₀)) =
      pullbackClass (deRhamMap (c.comp d)) (sheafClass J.as.as) :=
    (congrArg (pullbackClass (deRhamMap (c.comp d))) (h v hv v₀ hv₀ h₀)).trans
      ((map_mul _ _ _).trans ((congrArg (· * _)
        ((pullbackClass_deRhamMap_comp (c.comp d) (stepPoint hL) _).symm.trans
          (pullbackClass_stepPoint_eq_one hG hL hl c β))).trans (one_mul _)))
  have h₂ : pullbackClass (deRhamMap c) (sheafClass (chainSheaf hG hv₀ (e := id))) =
      pullbackClass (deRhamMap (c.comp d)) (sheafClass J.as.as) := by
    rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL, ← Prestack.pullbackClass_sheafClass,
      ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp, ← h₁]
    rfl
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
  rw [Tori.toSkeleton_colourPullback]
  exact h₂.trans (Prestack.pullbackClass_sheafClass _ _)

end SatakeTheory.MainEquivalence

end
