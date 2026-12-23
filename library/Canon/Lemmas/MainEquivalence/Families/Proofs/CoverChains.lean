import Canon.Lemmas.MainEquivalence.Families.LabelActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledCovers
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe

/-!
# The chains of pairs of bundles over ordered zeros, with the permutations

Let the complement of a part of the curve be covered by the graphs of points after a base change to
a cover on which the permutations of these points act.  The pairs of bundles over the cover that
agree on the part are chains in which a colour acts at the points, and the permutations act on them.

## Main definitions and results

* `SatakeTheory.MainEquivalence.permuteStep`: the permutations on the operation of the chains.
* `SatakeTheory.MainEquivalence.keepsStep_permuteStep`: they keep the step.
* `SatakeTheory.MainEquivalence.coverLabels`, `SatakeTheory.MainEquivalence.coverMove`: the points of
  the pairs over the cover, and the moves by permutations.
* `SatakeTheory.MainEquivalence.coverChains`: the chains with the action.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

variable {n : ℕ}

/-- The map of the operation of a permutation of the labels. -/
@[reducible] def permuteStep (σ : Equiv.Perm (Fin (n + 1))) :
    mapOperation (colourAction.{u + 1} n id) ⟶ mapOperation (colourAction n id) :=
  moduleMove (labelsAction n) Ends.isInitial Ends.isTerminal positionMap_labelsAction σ

/-- It permutes the labels. -/
theorem labelMap_permuteStep (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ModuleOperation.labelMap (permuteStep.{u} σ) j = σ j :=
  rfl

/-- **Permutations of the labels keep the step.** -/
theorem keepsStep_permuteStep (σ : Equiv.Perm (Fin (n + 1))) :
    KeepsStep (actionLabels.{u} id) (actionLabels id) (permuteStep.{u} σ) :=
  .of_range (fun _ => rfl) (fun b => Fin.elim0 b)
    ((σ.surjective.comp ULift.down_surjective).range_eq.trans ULift.down_surjective.range_eq.symm)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))

variable (L) in
/-- The labels over the cover. -/
@[reducible] def coverLabels : PairLabels (L := L) (p := p) (v := v)
    (ρ := mapOperation (colourAction.{u + 1} n id)) (fiberProductSnd φ (pairsToBase L))
    (actionLabels.{u} id) :=
  extensionLabels (fiberProduct_condition φ (pairsToBase L)) hq d hd

variable (L) in
/-- The permutations move the pairs over the cover. -/
@[reducible] def coverMove (σ : Equiv.Perm (Fin (n + 1))) :
    (coverLabels L hq d hd).Move (coverLabels L hq d hd) (permuteStep σ) :=
  extensionMove (ρ := mapOperation (colourAction.{u + 1} n id)) (l := actionLabels.{u} id)
    (fiberProduct_condition φ (pairsToBase L)) hq d hd (s := moveFirst (pairsToBase L) (hφ σ))
    (b := b σ) (w := permuteStep.{u} σ) (moveFirst_comp_snd (hφ σ)) (moveFirst_comp_fst (hφ σ))
    fun j => (hz σ j).trans (congrArg z (labelMap_permuteStep.{u} σ j).symm)

variable [Mono (lift v p)]

/-- **The chains of the pairs over the cover with the action of the permutations.** -/
def coverChains : Deck.ActedChains Ends.isInitial Ends.isTerminal
    (positionMap_labelsAction (n := n)) (HeckeChain.toBase χ hχ)
    (fiberProduct φ (pairsToBase (p := p) (v := v) L)).p :=
  actedPairs χ hχ (labelsAction n) Ends.isInitial Ends.isTerminal positionMap_labelsAction
    (isStep_colourAction id) keepsStep_permuteStep (coverMove L hq d hd hφ hz) fun σ τ =>
      moveFirst_comp (hφ σ) (hφ τ) (hφ (σ * τ)) (hb σ τ)

variable {χ hχ} in
/-- They have images over all operations of the action. -/
theorem nonempty_baseImages_coverChains
    (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) :
    Nonempty (Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz)) :=
  Deck.nonempty_baseImages _ (LanglandsTheory.exists_isHomLift_of_leftFibrations hG)

end SatakeTheory.MainEquivalence

end
