import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.SatakeTheory.Parabolic.Unipotent

/-!
# Bundles for the attractor of a one-parameter group

A one-parameter group `l` of a torus that acts on an affine group `G` gives the closed subgroups
`P` (its attractor) and `M` (its fixed points), with `M ⊆ P ⊆ G` and a projection `P → M`. For a
reductive group, `P` is a parabolic subgroup and `M` its Levi subgroup. This file has them as group
schemes, with the maps of stacks of bundles `Bun_P → Bun_G`, `Bun_P → Bun_M` and
`Bun_M → Bun_P`.

## Main definitions

* `MainEquivalence.parabolicGroup`, `MainEquivalence.leviGroup`: the group schemes `P` and `M`.
* `MainEquivalence.parabolicInclusion`, `MainEquivalence.parabolicToLevi`,
  `MainEquivalence.leviToParabolic`: their homomorphisms.
* `MainEquivalence.Reductions`: the bundles for `P` with a given bundle for `M`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic
open LanglandsTheory.BunPicard HopfAlgebra.BorelTorus PositiveGradedBialgebra

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The attractor of a one-parameter group, as a group scheme. -/
abbrev parabolicGroup : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (H ⧸ attractorIdeal T l))).asOver (Spec (CommRingCat.of k))

/-- The fixed points of a one-parameter group, as a group scheme. -/
abbrev leviGroup : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (H ⧸ fixedIdeal T l))).asOver (Spec (CommRingCat.of k))

/-- The inclusion of the attractor into the group. -/
def parabolicInclusion :
    parabolicGroup T l ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  algHomEquivSpec (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l) :
    H →ₐ[k] H ⧸ attractorIdeal T l)

/-- The projection of the attractor onto the fixed points. -/
def parabolicToLevi : parabolicGroup T l ⟶ leviGroup T l :=
  algHomEquivSpec (leviHom T l : H ⧸ fixedIdeal T l →ₐ[k] H ⧸ attractorIdeal T l)

/-- The inclusion of the fixed points into the attractor. -/
def leviToParabolic : leviGroup T l ⟶ parabolicGroup T l :=
  algHomEquivSpec (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) :
    H ⧸ attractorIdeal T l →ₐ[k] H ⧸ fixedIdeal T l)

instance isMonHom_parabolicInclusion : IsMonHom (parabolicInclusion T l) :=
  isMonHom_algHomEquivSpec _

instance isMonHom_parabolicToLevi : IsMonHom (parabolicToLevi T l) :=
  isMonHom_algHomEquivSpec _

instance isMonHom_leviToParabolic : IsMonHom (leviToParabolic T l) :=
  isMonHom_algHomEquivSpec _

/-- The projection is the identity on the fixed points. -/
@[reassoc (attr := simp)]
theorem leviToParabolic_parabolicToLevi :
    leviToParabolic T l ≫ parabolicToLevi T l = 𝟙 _ := by
  rw [leviToParabolic, parabolicToLevi, ← algHomEquivSpec_comp, ← algHomEquivSpec_id]
  exact congrArg algHomEquivSpec (AlgHom.ext (inclusionHom_leviHom T l))

instance isAffineHom_leviGroup : IsAffineHom (leviGroup T l).hom :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (H ⧸ fixedIdeal T l)))))

instance isAffineHom_parabolicGroup : IsAffineHom (parabolicGroup T l).hom :=
  inferInstanceAs
    (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (H ⧸ attractorIdeal T l)))))

instance flat_leviGroup : Flat (leviGroup T l).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance flat_parabolicGroup : Flat (parabolicGroup T l).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable [Algebra.FiniteType k H]

instance locallyOfFinitePresentation_leviGroup :
    LocallyOfFinitePresentation (leviGroup T l).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

instance locallyOfFinitePresentation_parabolicGroup :
    LocallyOfFinitePresentation (parabolicGroup T l).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

variable {T l} {C : Over (Spec (CommRingCat.of k))}

/-- The bundles for the attractor whose bundle for the fixed points is the inverse image of a given
one, over the algebras over that of the given bundle. -/
abbrev Reductions (F : BunPoint C (leviGroup T l)) :=
  StructuredArrow F (LanglandsTheory.BunPicard.inducedFunctor C (parabolicToLevi T l))

end MainEquivalence

end
