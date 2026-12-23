import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.MainEquivalence.LeviTwist.Splitting

/-!
# The determinant line of a unipotent radical

Let a torus act on a group `G`, let `M` be the fixed subgroup of a cocharacter and `𝔫` the Lie
algebra of the unipotent radical of its attractor.  For a line bundle `θ` on the curve the
determinants of cohomology of `𝔫 ⊗ θ`, twisted by `M`-bundles, are a line on their stack.

## Main definitions

* `MainEquivalence.radicalLine`: the line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup Λ]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **The determinant line of the unipotent radical** of a cocharacter `l`, twisted by `θ`: the
normalised determinant of cohomology of the bundles that it gives for the fixed subgroup. -/
def radicalLine (T : CharacterAction k H Λ) {l : Λ →+ ℤ} {π : H →ₐc[k] H'}
    (hπ : ∀ a ∈ fixedIdeal T l, π a = 0) {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) : StackLine (bunStack C (hopfGroup k H')) :=
  sectionsLine (Bun.isLineBundle_normalisedDet (LeviTwist.radicalRep T hπ fun _ h => h)
    hθ.isVectorBundle)

end MainEquivalence
