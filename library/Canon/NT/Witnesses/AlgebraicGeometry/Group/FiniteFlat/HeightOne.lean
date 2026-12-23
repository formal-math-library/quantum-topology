import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne
import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Sanity

namespace NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.HeightOne

/-- `G(V)` exists for the p-Lie algebra of `μ₂` over `𝔽₂`: it is `μ₂`. -/
theorem nonempty_associatedGroupScheme_muTwo :
    Nonempty PLieAlgebra.muTwo.AssociatedGroupScheme :=
  ⟨PLieAlgebra.AssociatedGroupScheme.muTwo⟩

end NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.HeightOne
