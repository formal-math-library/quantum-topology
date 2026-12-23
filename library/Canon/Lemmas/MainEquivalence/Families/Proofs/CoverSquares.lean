import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverEnds
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainComparison
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ComparedChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsOverPoints

/-!
# The second bundle of the pairs over a cover as a base change

Pairs of bundles over a cover that agree on a part of the curve are the chains over the points of
the cover, and the bundles over the cover are the bundles over its points.  So the second bundle of
a pair is a base change of the last bundle of a chain.

## Main definitions

* `SatakeTheory.MainEquivalence.coverPairs`, `SatakeTheory.MainEquivalence.coverRoots`: pairs and
  bundles over an extension of the base, with points of the extension.
* `SatakeTheory.MainEquivalence.coverDiagonal`: bundles as pairs of equal bundles.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_coverChainsOver`: the pairs are the chains.
* `SatakeTheory.MainEquivalence.isPointEquivalence_coverTuple`: bundles over the points of the cover.
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_coverSecond`: the second bundle of a pair
  is a base change of the last bundle of a chain.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} (v : U ⟶ X)
  (φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)

/-- A map of affine bases is the map of functors of points of its algebras. -/
theorem eq_ofFunctorMap : φ = ofFunctorMap (coyoneda.map (affineMap φ).op) :=
  affineMap_injective (Category.comp_id (affineMap φ)).symm

variable {φ} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))

/-- **Pairs over an extension of the base,** as pairs with a point of the extension. -/
def coverPairs : (rootedPairsOff L p' (q ≫ v)).toBasedCategory ⥤ᵇ
    (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory :=
  pairOfEq (A := pairsToBase L) (B := extendPairs L hq v)
    (congrArg (pairsToBase L).comp (eq_ofFunctorMap φ))

/-- The second pair over the extension of the base. -/
theorem coverPairs_comp_snd :
    (coverPairs L v hq).comp (fiberProductSnd φ (pairsToBase L)) = extendPairs L hq v :=
  pairOfEq_comp_snd _

theorem isPointEquivalence_coverPairs : IsPointEquivalence (coverPairs L v hq) :=
  isPointEquivalence_pairLift_of_eq (isPointEquivalence_extendPairs L hq v)
    (eq_ofFunctorMap φ).symm rfl _

variable (φ)

/-- **Bundles over an extension of the base,** as bundles with a point of the extension. -/
def coverRoots : (squareRootGerbe (lineOver L R)).toBasedCategory ⥤ᵇ
    (fiberProduct φ (rootBase L S)).toBasedCategory :=
  pairOfEq (A := rootBase L R) (B := rootsForgetBase L (affineMap φ))
    (congrArg (rootBase L R).comp (eq_ofFunctorMap φ))

theorem isPointEquivalence_coverRoots : IsPointEquivalence (coverRoots L φ) :=
  isPointEquivalence_pairLift_of_eq (isPointEquivalence_pairLift_swap
    (isPointEquivalence_rootsForgetBase L (affineMap φ))) (eq_ofFunctorMap φ).symm rfl _

/-- The points of the cover are the points over the extension. -/
theorem coverRoots_comp_coverTuple {m : ℕ} (z : Fin m → ((algSpec (.of k)).obj (op R) ⟶ X)) :
    (coverRoots L φ).comp (coverTuple L φ z) = overTuples L z :=
  (DerivedFoundations.existsUnique_prodLift _ _).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- **Bundles over a cover are bundles over its points.** -/
theorem isPointEquivalence_coverTuple {ρ : ModuleOperation.{u + 1}}
    {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (γ : (coverTuple L φ z).comp (fiberProductSnd _ _) ⟶ (fiberProductFst φ (rootBase L S)).comp
      (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down)) :
    IsPointEquivalence (pairLift (coverTuple L φ z) (fiberProductFst φ (rootBase L S)) γ) := by
  refine (isPointEquivalence_coverRoots L φ).of_comp_left ?_
  exact IsPointEquivalence.pairLift_of_ofFunctor (isPointEquivalence_overTuples L z)
    (c := (coverRoots L φ).comp (coverTuple L φ z)) .id .id
    (eqToHom (coverRoots_comp_coverTuple L φ z).symm) (𝟙 _) (𝟙 _)
    (BasedCategory.whiskerLeft (coverRoots L φ) γ)

variable (p)

/-- **Bundles over a cover,** as pairs of equal bundles. -/
def coverDiagonal : (fiberProduct φ (rootBase L S)).toBasedCategory ⥤ᵇ
    (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory :=
  pairOfEq (A := fiberProductFst φ (rootBase L S))
    (B := (fiberProductSnd φ (rootBase L S)).comp (pairLift (.id _) (.id _) (𝟙 _)))
    (fiberProduct_condition φ (rootBase L S))

theorem coverDiagonal_comp_coverSecond :
    (coverDiagonal L p v φ).comp (coverSecond L φ) = BasedFunctor.id _ :=
  fiberProduct_ext rfl rfl

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))

section

variable {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}

variable [Mono (lift v p)] {d : graphsComplement (fun i => z (l i)) ≅ U'}
  (hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι fun i => z (l i)) (h : IsStep l)

/-- **Pairs over a cover are the chains over its points.** -/
theorem isPointEquivalence_coverChainsOver
    (δ : ((extensionLabels (fiberProduct_condition φ (pairsToBase L)) hq d.hom hd).chains h).comp
        ((chainRoots L h).comp (fiberProductSnd _ _)) ⟶
      (fiberProductFst φ (pairsToBase L)).comp
        (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down)) :
    IsPointEquivalence (pairLift ((extensionLabels (fiberProduct_condition φ (pairsToBase L)) hq
      d.hom hd).chains h) (fiberProductFst φ (pairsToBase L)) δ) := by
  obtain ⟨w, hw, hw'⟩ := exists_labels_of_comp (fiberProduct_condition φ (pairsToBase L)) hq d.hom
    hd (x := coverPairs L v hq) (t := pairsToBase L) (g := BasedFunctor.id _) rfl
    (coverPairs_comp_snd L v hq) (z' := z)
    (fun j => (congrArg (fun g => testHom g ≫ z j) (Category.comp_id _)).trans
      ((congrArg (· ≫ z j) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _))) h
  obtain ⟨α⟩ := nonempty_labelledPairs_chains hq hw d.hom hd (h := h)
  rw [hw'] at α
  refine (isPointEquivalence_coverPairs L v hq).of_comp_left ?_
  exact IsPointEquivalence.pairLift_of_ofFunctor
    (c := (coverPairs L v hq).comp ((extensionLabels (fiberProduct_condition φ (pairsToBase L)) hq
      d.hom hd).chains h)) (u' := BasedFunctor.id _)
    (r := (chainRoots L h).comp (fiberProductSnd (rootedModificationPoints L) (stepTuple X l)))
    (isPointEquivalence_labelledPairsOver L d hd)
    (CoarseFunctor.isPointEquivalence_chainRoots L h) .id α (𝟙 _) (𝟙 _)
    (BasedCategory.whiskerLeft (coverPairs L v hq) δ)

end

variable {n : ℕ} {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U'}
  (hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι _) [Mono (lift v p)] {W V : ClassicalPrestack k}
  {I : (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n id))).toBasedCategory ⥤ᵇ
    W.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {t : V.toBasedCategory ⥤ᵇ (rootedTuples L (n + 1)).toBasedCategory}
  {c : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory ⥤ᵇ W.toBasedCategory}
  {h : (fiberProduct φ (rootBase L S)).toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **The second bundle of the pairs over a cover is a base change** of every map that is the last
bundle of a chain along equivalences. -/
theorem isPointEquivalence_pairLift_coverSecond (hI : IsPointEquivalence I)
    (ht : IsPointEquivalence t) (ε : cutTuple L (finish _) ⟶ I.comp (b.comp t))
    (κ : ((coverLabels L hq d.hom hd).chains (isStep_colourAction.{u} id)).comp I ⟶ c)
    (θ : c.comp b ⟶ (coverSecond L φ).comp h) :
    IsPointEquivalence (pairLift c (coverSecond L φ) θ) := by
  have hQ := isPointEquivalence_coverTuple L φ (ρ := mapOperation (colourAction.{u + 1} n id))
    (z := z) (𝟙 _)
  have hP := isPointEquivalence_coverChainsOver (L := L)
    (ρ := mapOperation (colourAction.{u + 1} n id)) (l := actionLabels.{u} id) (z := z) hq hd
    (isStep_colourAction.{u} id) (CoarseFunctor.invTransformation
      (coverPoints hq d.hom hd ≫ (coverLabels L hq d.hom hd).chainsTuples _))
  exact hP.pairLift_of_section hQ (coverDiagonal_comp_coverSecond L p v φ)
    (coverFinish hq d.hom hd) (𝟙 _) hI ht ε κ θ

end SatakeTheory.MainEquivalence

end
