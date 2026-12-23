import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransformLinear

/-!
# Values of twisted pullbacks

A colour over powers of the curve that acts on a module as the evaluation of a transform on local
systems with a tuple of points does so after tensoring with any crystal on the tuples.

## Main results

* `SatakeTheory.Tori.isAction_twisted`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
  DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ} {K : SSet.{u + 1}}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
  {c : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
  {D : (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}

omit [IsProper X.hom] in
/-- Evaluation of a twisted pullback on local systems with a tuple. -/
theorem areNaturallyEquivalent_restrictToTuple_twisted
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {J : Type u} {T T₀}
    (hT : (qcohMonoidal hq (spreadPrestack X BG J)).IsTensorProduct T)
    (hT₀ : (qcohMonoidal hq (localSystemsWithTuples X BG J)).IsTensorProduct T₀)
    (O : (QCoh (spreadPrestack X BG J) : SSet.{u + 1}) _⦋0⦌)
    (V : K ⟶ (QCoh (tuplesDeRham X J) : SSet.{u + 1})) :
    AreNaturallyEquivalent
      ((lift (V ≫ underlyingPullback (spreadProj X BG J)) (SSet.const O) ≫ T) ≫
        underlyingPullback (restrictToTuple X BG J))
      (lift (SSet.const ((underlyingPullback (restrictToTuple X BG J)).app _ O))
        (V ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X J))) ≫ T₀) := by
  have := quasicategory_qcoh (localSystemsWithTuples X BG J)
  have h := (areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hq (spreadPrestack X BG J))
    (D := qcohMonoidal hq (localSystemsWithTuples X BG J))
    (isSymMonFunctor_pullback hq (restrictToTuple X BG J)) hT hT₀
    (V ≫ underlyingPullback (spreadProj X BG J)) (SSet.const O)).symm.trans
    (areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq (localSystemsWithTuples X BG J)) hT₀
      _ _)
  refine (congrArg (AreNaturallyEquivalent _) (congrArg₂ (lift · · ≫ T₀) (SSet.const_comp _ _)
    ((Category.assoc _ _ _).trans (congrArg (V ≫ ·) ?_)))).mp h
  rw [← restrictToTuple_comp_spreadProj]
  exact (Prestack.underlyingPullback_comp _ _).symm

include hI hG hL hA in
/-- **Values of twisted pullbacks**: if a colour acts as its evaluation on local systems with a
tuple of points, so do its tensor products with crystals on the tuples. -/
theorem isAction_twisted (hW : IsPerfectArtinStack (localSystems X BG))
    (h : IsTupleTransform (Labels.{u} n) hq e c D)
    {T : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} n))).IsTensorProduct T)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) : SSet.{u + 1})}
    {m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1))) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (ModuleFibre.relabelModule _ Fin.elim0) m₀ m)
    (hO : ModuleFibre.IsAction χ hχ id
      (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m
      (SSet.const (D.app _ ((underlyingPullback (restrictToTuple X BG (Labels.{u} n))).app _ O)) ≫
        ModuleFibre.crystalsToFibre hG (n + 1)))
    (V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})) :
    ModuleFibre.IsAction χ hχ id ((lift (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n)))
        (SSet.const O) ≫ T) ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m
      (((lift (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))) (SSet.const O) ≫ T) ≫
        underlyingPullback (restrictToTuple X BG (Labels.{u} n)) ≫ D) ≫
          ModuleFibre.crystalsToFibre hG (n + 1)) := by
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} n)))
  obtain ⟨x, pr, u, hu⟩ := h.exists_isPointwiseTensorOf hW hT₀
    (SSet.const ((underlyingPullback (restrictToTuple X BG (Labels.{u} n))).app _ O)) V
  rw [← actingTuple_eq_tuplePart] at hu
  replace hu := (congrArg (fun N => IsPointwiseTensorOf _ ![_, N ≫ _] x pr _ u)
    (SSet.const_comp _ D)).mp hu
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    (P := V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))) (Q := SSet.const O)
    (areNaturallyEquivalent_refl _)
  have h₁ := hO.tensor_base hS hI hG hL hA ht.isTensorOfSheaves hm hu
  have := hA.1
  have := (isEquivalence_halfTwistedProd_prodSection (pointsStack X (Labels.{u} n)) e).1
  refine h₁.of_areNaturallyEquivalent hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (AreNaturallyEquivalent.comp_right ?_ _)
  have h₂ := (areNaturallyEquivalent_restrictToTuple_twisted hq hT hT₀ O V).comp_right D
  rw [Category.assoc] at h₂
  exact h₂.symm

end SatakeTheory.Tori

end
