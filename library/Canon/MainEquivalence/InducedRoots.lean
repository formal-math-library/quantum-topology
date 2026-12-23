import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.MainEquivalence.Isogeny.RootedGlobalChains
import Canon.MainEquivalence.TwistedChains

/-!
# Induced chains with roots

Along a homomorphism `M → G` let the line `L` of `G` become the line `L'` of `M` times the square of
a line `R`.  A chain of `M`-bundles on the curve with roots of `L'` gives one of `G`-bundles with
roots of `L`: the induced bundles, with the products of the roots with `R`.

## Main definitions

* `MainEquivalence.inducedRoots`: the functor of chains with roots.
* `MainEquivalence.tensorRatio`: the product of ratios of two lines at the cuts of a chain.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

section Ratios

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L R : StackLine (bunStack X G)}
  {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}

/-- The product of ratios of two lines. -/
def tensorRatio (f : CrossChain A B) {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {hn' : n'.punctured = ∅} (c : f.LineRatio L n n' hn hn') (r : f.LineRatio R n n' hn hn') :
    f.LineRatio (L.tensor R) n n' hn hn' :=
  TensorProduct.map (R := A.algebra) (R₂ := A.algebra) (M := f.cutLine L n hn)
    (M₂ := f.cutLine L n' hn') (N := f.cutLine R n hn) (N₂ := f.cutLine R n' hn') c r

end Ratios

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}

/-- **Induced chains with roots**, the products of the given roots with a line. -/
def inducedRoots (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))) :
    RootedGlobalChain.{u, w} L' ⥤ RootedGlobalChain.{u, w} L :=
  twistedChains (StackLine.Iso.refl _) ⋙ rootedGlobalFunctor X i

end MainEquivalence
