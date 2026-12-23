import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Bundles from maximal Levi subgroups

The centraliser of a cocharacter that is fundamental for a simple root is a maximal Levi subgroup.
Its bundles induce bundles for the whole group.

## Main definitions

* `HopfAlgebra.BorelTorus.IsFundamental`: fundamental cocharacters.
* `MainEquivalence.leviBundle`: the induced bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard

/-- A dominant cocharacter is *fundamental* for a simple root `α` if it has the value one on `α` and
vanishes on the other simple roots. -/
def HopfAlgebra.BorelTorus.IsFundamental {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.BorelTorus k H Λ) (α : Λ) (l : Λ →+ ℤ) : Prop :=
  P.IsDominant l ∧ l α = 1 ∧ ∀ β ∈ P.simpleRoots, β ≠ α → l β = 0

/-- The bundle for a group that a bundle for the Levi subgroup of a cocharacter induces. -/
def MainEquivalence.leviBundle {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [AddCommGroup Λ] {X : Over (Spec (CommRingCat.of k))}
    {T : PositiveGradedBialgebra.CharacterAction k H Λ} {l : Λ →+ ℤ}
    (F : BunPoint X (leviGroup T l)) : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
  haveI := StatementNotions.isAffineHom_asOver k H
  haveI := StatementNotions.locallyOfFinitePresentation_asOver k H
  (inducedFunctor X (parabolicInclusion T l)).obj ((inducedFunctor X (leviToParabolic T l)).obj F)

end
