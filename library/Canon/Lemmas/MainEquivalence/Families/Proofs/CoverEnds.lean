import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainEnds
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootLifts

/-!
# The bundles of the chains of pairs over a cover

Pairs of bundles over a cover that agree on a part of the curve are chains in which a colour acts at
the points of the cover.  The bundles at the ends of these chains, with these points, are the two
bundles of the pairs.

## Main definitions

* `SatakeTheory.MainEquivalence.coverFirst`, `SatakeTheory.MainEquivalence.coverSecond`: the bundles of
  a pair over a cover.
* `SatakeTheory.MainEquivalence.coverTuple`: bundles over a cover with its points.
* `SatakeTheory.MainEquivalence.coverStart`, `SatakeTheory.MainEquivalence.coverFinish`: they are the
  bundles at the ends of the chains.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S R : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

/-- The base of the second bundle of a pair is that of the first one. -/
theorem pairsToBase_eq : pairsToBase (p := p) (v := v) L =
    (fiberProductSnd (restrictRoots L p v) (restrictRoots L p v)).comp (rootBase L S) :=
  eq_of_hom_affineBase (pairsBase L)

variable (φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)

/-- **The first bundle of a pair over a cover.** -/
@[reducible] def coverFirst : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory ⥤ᵇ
    (fiberProduct φ (rootBase L S)).toBasedCategory :=
  pairOfEq (A := fiberProductFst _ _)
    (B := (fiberProductSnd φ (pairsToBase L)).comp
      (fiberProductFst (restrictRoots L p v) (restrictRoots L p v)))
    (fiberProduct_condition φ (pairsToBase L))

/-- **The second bundle of a pair over a cover.** -/
@[reducible] def coverSecond : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory ⥤ᵇ
    (fiberProduct φ (rootBase L S)).toBasedCategory :=
  pairOfEq (A := fiberProductFst _ _)
    (B := (fiberProductSnd φ (pairsToBase L)).comp
      (fiberProductSnd (restrictRoots L p v) (restrictRoots L p v)))
    ((fiberProduct_condition φ (pairsToBase L)).trans
      (congrArg (fiberProductSnd φ (pairsToBase L)).comp (pairsToBase_eq L)))

/-- **The bundles over a cover with the labelled points** of the curve over the cover. -/
@[reducible] def coverTuple {m : ℕ} (z : Fin m → ((algSpec (.of k)).obj (op R) ⟶ X)) :
    (fiberProduct φ (rootBase L S)).toBasedCategory ⥤ᵇ (rootedTuples L m).toBasedCategory :=
  prodLift ((fiberProductSnd φ (rootBase L S)).comp (rootOver L))
    ((fiberProductFst φ (rootBase L S)).comp (pointsOver fun i : ULift.{u} (Fin m) => z i.down))

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {n : ℕ}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)

/-- The labels of a pair over the cover are the points of the cover. -/
def coverPoints : (fiberProductFst φ (pairsToBase L)).comp
      (pointsOver fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶
    (coverLabels L hq d hd).tuples where
  app a := ⟨eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj a).symm, funext fun i => by
    have h : labelBase (fiberProductSnd φ (pairsToBase L)) (fiberProductFst φ (pairsToBase L)) a =
        ((fiberProductFst φ (pairsToBase L)).obj a).2 ≫
          eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj a).symm :=
      congrArg (· ≫ _) (Category.comp_id _)
    refine ((congrArg (fun g => testHom g ≫ z i.down) h).trans ?_).symm
    rw [PuncturedDiscData.testHom_comp, Category.assoc]
    rfl⟩
  naturality a c μ := CategoryOfElements.ext _ _ _ (by
    have h : (rootedPairsOff L p v).p.map ((fiberProductSnd φ (pairsToBase L)).map μ) =
        eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj a) ≫
          (fiberProduct φ (pairsToBase L)).p.map μ ≫
            eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj c).symm :=
      CategoryTheory.Functor.congr_hom (fiberProductSnd φ (pairsToBase L)).w μ
    change (fiberProduct φ (pairsToBase L)).p.map μ ≫
      eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj c).symm =
        eqToHom ((fiberProductSnd φ (pairsToBase L)).w_obj a).symm ≫
          (rootedPairsOff L p v).p.map ((fiberProductSnd φ (pairsToBase L)).map μ)
    rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  isHomLift' a := IsHomLift.of_fac' _ _ _ rfl ((coverLabels L hq d hd).tuples.w_obj a) (by
    rw [Category.id_comp, eqToHom_trans]
    rfl)

variable [Mono (lift v p)]

/-- **The first bundle of a pair, with the points,** is the first one of the chain. -/
def coverStart : (coverFirst L φ).comp (coverTuple L φ z) ⟶
    ((coverLabels L hq d hd).chains (isStep_colourAction.{u} id)).comp
      (cutTuple L (GlobalCut.start _)) :=
  prodLiftMap ((coverLabels L hq d hd).chainsStart _)
    (coverPoints hq d hd ≫ (coverLabels L hq d hd).chainsTuples _)

/-- **The second bundle of a pair, with the points,** is the last one of the chain. -/
def coverFinish : (coverSecond L φ).comp (coverTuple L φ z) ⟶
    ((coverLabels L hq d hd).chains (isStep_colourAction.{u} id)).comp (cutTuple L (finish _)) :=
  prodLiftMap ((coverLabels L hq d hd).chainsFinish _)
    (coverPoints hq d hd ≫ (coverLabels L hq d hd).chainsTuples _)

end SatakeTheory.MainEquivalence

end
