import Canon.AlgebraicGeometry.EtaleCohomology.FundamentalGroup
import Canon.AlgebraicGeometry.EtaleCohomology.FundamentalGroup.Sanity

noncomputable section

open CategoryTheory

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.FundamentalGroup

/-- The fibre functor `A ↦ Hom_ℚ(A, ℚ̄)` on finite étale `ℚ`-algebras is pro-represented by the
system `ℚ̃` of all finite Galois extensions of `ℚ` inside `ℚ̄`, indexed by the directed lattice
`FiniteGaloisIntermediateField ℚ ℚ̄` with the inclusions as transitions:
`Hom_ℚ(A, ℚ̄) = colim_i Hom_ℚ(A, k_i)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 28.
See more: Stacks Project, Tag 03QR and section Galois categories.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
def ratGaloisProRep :
    (CommAlgCat.FiniteEtale.fiber ℚ (AlgebraicClosure ℚ) ⋙
      forget FintypeCat).ProRepresentation.{0} :=
  haveI := CommAlgCat.FiniteEtale.isGalois_algebraicClosure_rat_aux
  CommAlgCat.FiniteEtale.galoisProRepresentationAux ℚ (AlgebraicClosure ℚ)

/-- The index set of `ratGaloisProRep` is the lattice of finite Galois subextensions of `ℚ̄/ℚ`. -/
theorem ratGaloisProRep_I :
    ratGaloisProRep.I = FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := rfl

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.FundamentalGroup

