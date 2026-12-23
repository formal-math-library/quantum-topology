import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedDiscs
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# The structure sheaf on trivial modifications

A Satake functor takes the structure sheaf with one label to a crystal on modifications of bundles
on discs.  On the chains with trivial modification that crystal is the structure sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.exists_trivialValue`: the value of a colour on trivial modifications is
  that of a sheaf.
* `SatakeTheory.CoarseFunctor.pullbackClass_discSheaf_trivial`: for the structure sheaf it has the
  class one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.Tori LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh structureSheaf)

namespace SatakeTheory.CoarseFunctor

section Value

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The value of a colour on trivial modifications** is that of a sheaf. -/
theorem exists_trivialValue :
    ∃ x : (QCoh (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌,
      (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀ := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity n)
  let U := (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG)
    (unitPoints χ hχ n) (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n)
  refine exists_sheaf_eq_map (operationSpaceIso χ hχ hG _).hom
    (operationSpaceIso_hom_base χ hχ hG (droppedOperation.{u} n)) ?_ fun e =>
      isCoCartesianEdge_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) (colourIdentity n) ⟨_, v₀, hv₀⟩ (colourPart n)
        (colourPart_toOperation n) (U.app _ e)
  refine (Category.assoc _ _ _).trans ((congrArg (U ≫ ·) (keptValue_proj algebraEmbedding
    (moduleFamilyProj k) (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) (colourIdentity n) ⟨_, v₀, hv₀⟩ (colourPart n)
    (colourPart_toOperation n) (colourPart_toFinPtd n))).trans ?_)
  refine (CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ CartesianMonoidalCategory.lift ?_ (SSet.comp_const _ _))
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (ι₁ ≫ ·) (InsertionData.SingleInsertion.carry_β _ _ _ _ _)).trans ?_
  rw [SSet.ι₁_fst_assoc]

end Value

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hS : UnitAssociative.HasUnitValues P S)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}

include hH hS in
/-- **The structure sheaf, as a colour, is the structure sheaf on trivial modifications.** -/
theorem pullbackClass_discSheaf_trivial
    (h₀ : (S.app _ ((fromSpreadSheaves X BG 0).app _ (structureSheaf _)).1).1 = ⟨_, v₀, hv₀⟩) :
    pullbackClass (deRhamMap ((trivialFibreMap χ hχ 0 hG).comp (heckeDisc hG hL)))
      (sheafClass (discSheaf hL hv₀)) = 1 := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  have hR := exists_isHomLift_of_leftFibrations hL
  have hW := leftFibrations_localPoints hL
  have htriples := UnitAssociative.hasInjectiveTriples_of_hasUnitValues hS hH
  obtain ⟨x, hx⟩ := exists_trivialValue hG (hχ := hχ) hv₀
  have h₁ := HeckeUnit.sheafClass_trivialValue_unitColour_eq_one hH hχ hS hG htriples
    (UnitAssociative.hasUnitTriples_of_hasUnitValues hS hH)
    (sheafClass_mul_self_unitCrystal_of_values hH hS hR (existsUnique_factor_of_leftFibrations hL)
      hW (UnitAssociative.isInvertibleEdge_valueEdgeAt_unitImage hR
        (existsUnique_factor_of_leftFibrations hL) hW hH hS htriples))
    (sheafClass_mul_self_unitImage hχ hG hR (existsUnique_factor_of_leftFibrations hL) hW hH hS
      htriples) hv₀
    ((congrArg (fun z => (S.app _ z).1) fromSpreadSheaves_structureSheaf.symm).trans h₀) x hx
  have h₂ := sheafClass_eq_partClass_of_trivialValue hχ hG hR
    (existsUnique_factor_of_leftFibrations hL) hW hv₀ (card_leaves_eq_one _ rfl)
    (ζ := (trivialFibreMap χ hχ 0 hG).comp (heckeDisc hG hL))
    ((natOver_heckeDisc hG hL).precomp (trivialFibreMap χ hχ 0 hG)) x hx
  refine Eq.trans (congrArg (pullbackClass _) (congrArg sheafClass ?_)) (h₂.symm.trans h₁)
  refine LanglandsTheory.HeckeAction.sheaf_ext ((sectionMap_discSheaf hL hv₀).trans ?_)
  exact (sectionMap_pulledSheaf hv₀ (colourPart.{u} 0) _ _ _).symm

end SatakeTheory.CoarseFunctor

end
