import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MovedChains

/-!
# The ends of the chains of pairs of bundles

The chain of a pair of bundles with roots starts at the first bundle and ends at the second one, at
the points of the pair.

## Main definitions

* `SatakeTheory.MainEquivalence.PairLabels.chainsStart`,
  `SatakeTheory.MainEquivalence.PairLabels.chainsFinish`: the bundles at the ends of the chains.
* `SatakeTheory.MainEquivalence.PairLabels.tuples`: the points of a family of pairs.
* `SatakeTheory.MainEquivalence.PairLabels.chainsTuples`: they are the points of the chains.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} {D : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}

/-- The restrictions of a pair are identified over its algebra. -/
theorem agreement_map (y : (rootedPairsOff L p v).obj) :
    (agreement y).map = eqToHom (FiberProductPoint.base_eq y) := by
  have h := y.isHomLift
  have h' : (partialBundles p (hopfGroup k H)).p.IsHomLift (𝟙 y.fst.point.fst.algebra)
      (agreement y) := @IsHomLift.lift_id_inv _ _ _ _ (partialBundles p (hopfGroup k H)).p _ _ _
        ((forgetRoots L p v).obj y).iso h
  exact (@IsHomLift.fac' _ _ _ _ (partialBundles p (hopfGroup k H)).p _ _ _ _
    (𝟙 y.fst.point.fst.algebra) (agreement y) h').trans (by simp)

namespace PairLabels

/-- The points of a family of pairs. -/
def tuples (z : PairLabels β l) : D.toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory where
  obj a := ⟨(β.obj a).fst.point.fst.algebra, fun j => z.point a j.down⟩
  map μ := ⟨BunPoint.Hom.map (β.map μ).fst.point.fst,
    funext fun j => (z.point_map μ j.down).symm⟩
  map_id a := CategoryOfElements.ext _ _ _ (congrArg (fun m =>
    (rootedPairsOff L p v).p.map m) (β.map_id a))
  map_comp μ μ' := CategoryOfElements.ext _ _ _ ((congrArg (fun m =>
    (rootedPairsOff L p v).p.map m) (β.map_comp μ μ')).trans
      ((rootedPairsOff L p v).p.map_comp _ _))
  w := β.w

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Mono (lift v p)]
  (z : PairLabels β l) (h : IsStep l)

/-- The first bundles of a family of pairs are those at the starts of the chains. -/
def chainsStart : β.comp ((fiberProductFst _ _).comp (rootOver L)) ⟶
    (z.chains h).comp (rootFunctor L (GlobalCut.start ρ)) where
  app a := (z.fitted h a).first
  naturality _ _ μ := ((z.isFittedHom_map h μ).first (cutAt_lift ((forgetCurveRoots L ρ).map
    ((z.chains h).map μ)) (GlobalCut.start ρ))).symm
  isHomLift' a := IsHomLift.of_fac' _ _ _ (β.w_obj a)
    (((z.chains h).comp (rootFunctor L (GlobalCut.start ρ))).w_obj a)
    ((congrArg BunPoint.Hom.map (z.fitted h a).first_point).trans
      ((z.fitted h a).map_point.trans (by simp)))

/-- The second bundles of a family of pairs are those at the ends of the chains. -/
def chainsFinish : β.comp ((fiberProductSnd _ _).comp (rootOver L)) ⟶
    (z.chains h).comp (rootFunctor L (finish ρ)) where
  app a := (z.fitted h a).second
  naturality _ _ μ := ((z.isFittedHom_map h μ).second (cutAt_lift ((forgetCurveRoots L ρ).map
    ((z.chains h).map μ)) (finish ρ))).symm
  isHomLift' a := IsHomLift.of_fac' _ _ _
    ((β.comp ((fiberProductSnd _ _).comp (rootOver L))).w_obj a)
    (((z.chains h).comp (rootFunctor L (finish ρ))).w_obj a)
    ((congrArg BunPoint.Hom.map (z.fitted h a).second_point).trans
      ((congrArg₂ (· ≫ ·) (agreement_map (β.obj a)) ((congrArg BunPoint.Hom.map
        (z.fitted h a).modified_eq).trans (z.fitted h a).map_point)).trans (by simp)))

/-- **The points of the pairs are those of the chains.** -/
def chainsTuples : z.tuples ⟶ (z.chains h).comp ((forgetCurveRoots L ρ).comp
    (tupleFunctor X (hopfGroup k H) ρ)) where
  app a := ⟨eqToHom (z.fitted h a).algebra_eq,
    funext fun j => ((z.fitted h a).points_eq j.down).symm⟩
  naturality _ _ μ := CategoryOfElements.ext _ _ _ ((z.isFittedHom_map h μ).map_eq (.id l)).symm
  isHomLift' a := IsHomLift.of_fac' _ _ _ (z.tuples.w_obj a) (((z.chains h).comp
    ((forgetCurveRoots L ρ).comp (tupleFunctor X (hopfGroup k H) ρ))).w_obj a) (by simp; rfl)

end PairLabels

end SatakeTheory.MainEquivalence

end
