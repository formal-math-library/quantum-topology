import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.MainEquivalence.Families.PairedFibres
import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons
import Canon.MainEquivalence.InducedRoots

/-!
# Readings of two groups at chains of one of them

A chain on the curve for a group `M` induces one for `G`.  So the automorphic families of both
groups have readings at the chains of `M`, with pairs of chains on discs for both groups.

## Main definitions

* `SatakeTheory.MainEquivalence.inducedPairs`: the chains.
* `SatakeTheory.MainEquivalence.sourceReadings`: the readings of the family of `M`.
* `SatakeTheory.MainEquivalence.inducedReadings`: the readings of the family of `G`.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsTheory
  LanglandsStatement SSet
open MainEquivalence (inducedRoots)
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) {χ' : RatioFamily.{u, u + 1} L'}
  (hχ' : IsDetRatio χ')

/-- A chain and the induced one have the same operation and algebra. -/
theorem inducedRoots_comp_toBase : (inducedRoots i ⋙ Collage.inclLeft) ⋙ HeckeChain.toBase χ hχ =
    Collage.inclLeft ⋙ HeckeChain.toBase χ' hχ' :=
  rfl

/-- **Chains on the curve with the induced chains**, and pairs of chains on discs. -/
abbrev InducedPair : Type (u + 1) :=
  PairedChain (inducedRoots_comp_toBase i hχ hχ')

/-- The operation and the algebra. -/
abbrev InducedPair.toBase : InducedPair i hχ hχ' ⥤ HeckeOperationWithAlgebra k :=
  PairedChain.toFirst _ ⋙ HeckeChain.toBase χ' hχ'

variable {i hχ hχ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

include hG hM in
theorem InducedPair.exists_isHomLift (a : InducedPair i hχ hχ') {d : HeckeOperationWithAlgebra k}
    (f : (InducedPair.toBase i hχ hχ').obj a ⟶ d) :
    ∃ (b : InducedPair i hχ hχ') (φ : a ⟶ b), (InducedPair.toBase i hχ hχ').IsHomLift f φ :=
  PairedChain.exists_isHomLift _ (exists_isHomLift_of_leftFibrations hM)
    (exists_isHomLift_of_leftFibrations hG) a f

include hG hM in
theorem InducedPair.existsUnique_factor {a b c : InducedPair i hχ hχ'} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (InducedPair.toBase i hχ hχ').obj b ⟶ (InducedPair.toBase i hχ hχ').obj c)
    (hw : (InducedPair.toBase i hχ hχ').map φ ≫ w = (InducedPair.toBase i hχ hχ').map g) :
    ∃! χ : b ⟶ c, (InducedPair.toBase i hχ hχ').map χ = w ∧ φ ≫ χ = g :=
  PairedChain.existsUnique_factor _ (existsUnique_factor_of_leftFibrations hM)
    (existsUnique_factor_of_leftFibrations hG) φ g w hw

/-- Readings at these chains. -/
abbrev InducedReadings {𝒴 : Type*} [Category* 𝒴] (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) :=
  ImagedReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P

variable (i) [CharZero k]

/-- **The readings of the family of `M`.** -/
def sourceReadings (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) :
    InducedReadings (i := i) hG hM (indexFunctor (globalAutomorphicFamily.proj χ' hχ')) :=
  .ofFamily (isPullback_globalChains χ' hχ') rfl hA (globalAutomorphicFamily χ' hχ').ι rfl

/-- **The readings of the family of `G`** at the induced chains. -/
def inducedReadings (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    InducedReadings (i := i) hG hM (indexFunctor (globalAutomorphicFamily.proj χ hχ)) :=
  .ofFamily (isPullback_globalChains χ hχ) (PairedChain.toSecond_comp _) hA
    (globalAutomorphicFamily χ hχ).ι rfl

end SatakeTheory.MainEquivalence

end
