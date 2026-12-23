import Canon.Lemmas.LanglandsSpectral.LS.ConnectedRelativeFibres
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SplitShape

/-!
# The pieces of the square of a split extension

On the square of `T ⊕ N[j]` with `T` as terminal vertex the piece at the apex is the projection of
`T ⊕ N[j]` and the piece at the end is, up to an isomorphism, that of `T ⊕ N[j + 1]`.  So the
relative fibres on the two pieces are connected where deformations are, and conversely deformations
are connected one degree up when those on the piece at the end are.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (leftFibrations hoObj edgeClass)

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The quotient by the module, followed by its identification with `T`, is the projection. -/
theorem commQuotientMap_quotientAugment (j : ℤ) :
    commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann ≫ quotientAugment k T N j =
      splitAugment k T N j :=
  DerivedGeometry.hom_ext_apply fun _ => rfl

end SatakeTheory.RankOne.LanglandsSpectral

end
