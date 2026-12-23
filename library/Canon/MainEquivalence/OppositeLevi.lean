import Canon.Lemmas.MainEquivalence.OpenCell.ColumnMinors
import Canon.Lemmas.MainEquivalence.Parabolic.Groups

/-!
# The fixed points in the opposite attractor

The fixed points of a one-parameter group `l` lie in the attractor of `l` and in that of `-l`.

## Main definition

* `MainEquivalence.leviToOpposite`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus ClassicalLanglands
  PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  (T : CharacterAction k H Λ) (l : Λ →+ ℤ)

/-- The inclusion of the fixed points of a one-parameter group into the attractor of its inverse. -/
def leviToOpposite : leviGroup T l ⟶ parabolicGroup T (-l) :=
  algHomEquivSpec (inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal T l) :
    H ⧸ attractorIdeal T (-l) →ₐ[k] H ⧸ fixedIdeal T l)

instance isMonHom_leviToOpposite : IsMonHom (leviToOpposite T l) :=
  isMonHom_algHomEquivSpec _

end MainEquivalence

end
