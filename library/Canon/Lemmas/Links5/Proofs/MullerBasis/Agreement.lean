/-
The two reduced stated skein algebras of a marked surface, with their bases.
-/
import Canon.Lemmas.Links5.Proofs.MullerBasis.Basis
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Algebra
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc

/-!
# The two reduced stated skein algebras of a marked surface

The reduced stated skein algebra of tangles of bands and the one of tangles of framed curves are
isomorphic, with Muller's skein algebra, its standard basis and Müller's basis.

* `Links5.reducedSkeinAlgEquiv`: the isomorphism.
* `Links5.map_reducedSkeinAlgEquiv`, `Links5.image_reducedSkeinAlgEquiv`: it carries Muller's skein
  algebra to Muller's skein algebra and the bases to the bases.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R] {r : Rˣ}

variable (S r) in
/-- **The two reduced stated skein algebras are isomorphic.** -/
def reducedSkeinAlgEquiv : Skein.ReducedStatedSkein (puncturedOrientation S) R r ≃ₐ[R]
    Canon.Skein.ReducedStatedSkeinAlgebra S r :=
  reducedSkeinEquiv (hasSameRelations _ r) (image_badArcs _)

/-- The isomorphism takes the class of a tangle of bands to that of the framed curves along it. -/
theorem reducedSkeinAlgEquiv_mk {α : Canon.Skein.StatedTangle S.punctured}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Thickens α T) :
    reducedSkeinAlgEquiv S r (Skein.ReducedStatedSkein.ofStatedSkein (puncturedOrientation S) R r
        (Skein.StatedSkein.mk (puncturedOrientation S) R r T)) =
      Canon.Skein.ReducedStatedSkeinAlgebra.mk S r α :=
  reducedSkeinEquiv_mk _ _ hT

/-- **Muller's skein algebras correspond.** -/
theorem map_reducedSkeinAlgEquiv :
    (Published5.reducedPlusSubalgebra (puncturedOrientation S) R r).map
        (reducedSkeinAlgEquiv S r : _ →ₐ[R] _) =
      Canon.Skein.ReducedStatedSkeinAlgebra.plusSubalgebra S r :=
  map_reducedPlusSubalgebra _ _

/-- **The standard bases of Muller's skein algebras and Müller's bases correspond.** -/
theorem image_reducedSkeinAlgEquiv (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    reducedSkeinAlgEquiv S r '' Published5.reducedPlusBasis (puncturedOrientation S) R r =
        Canon.Skein.ReducedStatedSkeinAlgebra.mullerBasis S r ∧
      reducedSkeinAlgEquiv S r '' ReducedStatedSkein.mullerBasis (puncturedOrientation S) R r =
        Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis S r :=
  ⟨image_reducedPlusBasis _ _ hS, image_mullerBasis _ _ hS⟩

end Links5
