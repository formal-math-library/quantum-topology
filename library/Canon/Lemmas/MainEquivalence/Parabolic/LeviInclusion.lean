import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Parabolic.Groups

/-!
# The inclusion of the fixed points of a one-parameter group

For a reductive group this is the inclusion of a Levi subgroup.

## Main definition

* `MainEquivalence.leviInclusion`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The inclusion of the fixed points into the group. -/
abbrev leviInclusion : leviGroup T l ⟶ (Spec (.of H)).asOver (Spec (CommRingCat.of k)) :=
  groupMap (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l))

/-- The inclusion factors through the attractor. -/
@[reassoc (attr := simp)]
theorem leviToParabolic_parabolicInclusion :
    leviToParabolic T l ≫ parabolicInclusion T l = leviInclusion T l :=
  (algHomEquivSpec_comp _ _).symm

end MainEquivalence

end
