import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialBijective
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedSection

/-!
# Pullback along trivial modifications with further labels

The chains without the colour, with a tuple of points at further labels, are a section of the gerbe
over them of roots at the start, and this gerbe is the locus of trivial modifications.  So pullback
along trivial modifications is bijective on the maps out of a sheaf supported there into one, when
the sign before the modification fixes both.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_map_sheafPullback_actedSection`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory ClassicalLanglands SSet
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint deRhamMap)
open DerivedGeometry.Prestack (sheafPullback qcohHo valueTuple)
open LanglandsStatement.HeckeActionOperad (heckeMap)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ) {s : ℕ}
  (e : Fin (n + 1) → Fin s)

/-- The chains over the Hecke map of chains with further labels, among those of all outputs. -/
abbrev heckeInclusion : (rootedCurveFibre L (actedModule.{u} n e)).toBasedCategory ⥤ᵇ
    (chainPrestack χ hχ hG (actedOperation.{u} n)).toBasedCategory :=
  (rootedCurveTransport L (toHeckeMap n e)).comp (actedInclusion χ hχ n hG)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The gerbe of roots at the start has trivial modifications. -/
theorem actedGerbe_mem (z : (squareRootGerbe (pairLine L n e)).obj)
    (hz : IsReduced ((squareRootGerbe (pairLine L n e)).p.obj z)) :
    (heckeInclusion χ hχ hG n e).obj ((actedGerbe L n e).obj z) ∈ trivialLocus χ hχ n hG := by
  let B := squareRootGerbeMap (fiberProductFst (droppedPoints L n)
    (stepTuple X (actionLabels.{u} e))) (StackLine.Iso.refl (pairLine L n e))
  let t : (pairGerbe L n e).obj z ⟶ (actedPair L n e).obj ((actedGerbe L n e).obj z) :=
    (invTransformation (actedGerbePair L n e)).toNatTrans.app z
  refine (cutOut_trivialLocus χ hχ n hG).mem_of_hom
    ((actedInclusion χ hχ n hG).map (FiberProductPoint.Hom.fst t)) ?_ ?_
    (trivialGerbeMap_mem χ hχ n hG (B.obj z))
  · exact ((B.comp (trivialGerbeMap χ hχ n hG)).w_obj z).symm ▸ hz
  · exact (((actedGerbe L n e).comp (heckeInclusion χ hχ hG n e)).w_obj z).symm ▸ hz

/-- **Pullback along trivial modifications with further labels is bijective** on the maps out of a
D-module supported on the chains with trivial modification, when the sign at the start fixes the
source and the target. -/
theorem bijective_map_sheafPullback_actedSection (hH : HopfAlgebra.IsReductive k H)
    [Quasicategory (Prestack.QCoh (rootedCurveFibre L (actedModule.{u} n e)).deRham :
      SSet.{u + 1})]
    {M N : qcohHo.obj (op (rootedCurveFibre L (actedModule.{u} n e)).deRham)}
    (hM₀ : ∀ y, (heckeInclusion χ hχ hG n e).obj (ClassicalPrestack.classicalPointAt y) ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (i : ℤ) a,
      ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes i)
    (hM : ((rootedCurveFibre L _).hoCentre (startCentre L (actedModule n e))).app M = 𝟙 M)
    (hN : ((rootedCurveFibre L _).hoCentre (startCentre L (actedModule n e))).app N = 𝟙 N) :
    Function.Bijective ((sheafPullback (deRhamMap (actedSection L n e))).map : (M ⟶ N) → _) := by
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe (pairLine L n e)).deRham).quasicategory
  have hσ : deRhamMap (pairRoots L n e) ≫ deRhamMap (squareRootGerbeProj (pairLine L n e)) =
      𝟙 _ :=
    (deRhamMap_comp (pairRoots L n e) (squareRootGerbeProj (pairLine L n e))).symm.trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))
  exact bijective_map_sheafPullback_gerbeSection
    (fun x hx => exists_descended_droppedPairs L n e hH x hx) (pairRoots L n e) hσ
    (Kashiwara.CutOut.preimage (cutOut_trivialLocus χ hχ n hG) (heckeInclusion χ hχ hG n e))
    (actedGerbe L n e) (actedGerbe_mem χ hχ hG n e) (fun _ _ _ => bijective_map_actedGerbe L n e)
    (fun b hb _ => exists_hom_actedGerbe L n e b (hb _ rfl)) (actedSection L n e) rfl
    (startCentre L (actedModule n e)) (actedGerbe_map_gerbeCentre L n e) hM₀ hM hN

end SatakeTheory.CoarseFunctor

end
