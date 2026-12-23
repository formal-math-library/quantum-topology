import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses

/-!
# Colours of sheaves as vertices

The colour of a sheaf in the family of representations is a vertex.  A map to half-twisted crystals
takes it to a section, and this gives the kernels by which the colour acts.

## Main result

* `SatakeTheory.MainEquivalence.exists_colourVertex`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
  LanglandsSpectral LanglandsStatement Simplicial SatakeTheory.Tori SSet _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass underlyingPullback)
open LanglandsTheory (toFullFibre)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (heckeObject)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hS in
/-- **The colour of a sheaf as a vertex**, with the kernels by which it acts. -/
theorem exists_colourVertex (Q : NewLabels.{u + 1} 0)
    (D : sheafColours (spreadPrestack X BG (Labels.{u} Q.card))) :
    ∃ (T : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌)
      (v : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (LanglandsTheory.colourChain.{u} Q.card) ⟶
          moduleFamily k)
      (hv : IsCorrespondenceSection
        (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
        (moduleFamilyProj k) (LanglandsTheory.colourChain.{u} Q.card) v)
      (κ : Truncated.HomotopyCategory.mk T ≅ ((representationColours X BG).colour Q).obj D),
      (S.app _ T).1 = ⟨_, v, hv⟩ ∧
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj Q.card)) κ.hom ∧
      ∀ {s} (e : Fin (Q.card + 1) → Fin s),
        IsActionKernelClass S hG e (toSkeleton D) (sheafClass (labelsChainSheaf hG e hv)) := by
  obtain ⟨O, hO⟩ := Prestack.exists_sheafClass_eq (toSkeleton D)
  obtain ⟨i⟩ := Prestack.toSkeleton_eq_toSkeleton_iff.1 hO
  obtain ⟨κ, hκ⟩ := exists_colourIso Q O i
  obtain ⟨c, hc⟩ := exists_toFullFibre_eq
    ((fibreMap S hS _).app _ ((fromSpreadSheaves X BG Q.card).app _ O))
  obtain ⟨v, hv, h⟩ := exists_labelsSection ((toFullFibre (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} Q.card).points)).app _ c)
  refine ⟨_, v, hv, κ.symm, (congrArg Subtype.val (congrArg Subtype.val hc)).symm.trans h,
    IsHomLift.lift_id_inv _ _ κ, fun {s} e => ⟨O, c, hO, congrArg Subtype.val hc, ?_⟩⟩
  exact congrArg sheafClass (congrArg ((underlyingPullback (deRhamMap
    (labelsChainColour hG e))).app _) (colourSheaves_app_eq hG s hv h))

end SatakeTheory.MainEquivalence

end
