/-
Spaces whose fundamental group has a homomorphism to a given group with non-commutative image.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Representations with non-commutative image

A knot can be coloured with three colours when its group has a homomorphism to the permutations of
three letters with non-commutative image.  The same is asked here of every space and every group.

## Main definitions and results

* `StatementNotions.NullType.IsColourable`: the property.
* `StatementNotions.NullType.IsColourable.exists_at`: change of the base point.
* `StatementNotions.NullType.IsColourable.of_surjective`: maps onto on fundamental groups.
-/

open FundamentalGroup

namespace StatementNotions.NullType

/-- The space `X` is **colourable** by the group `G`: some fundamental group of it has a
homomorphism to `G` with non-commutative image. -/
def IsColourable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (x : X) (φ : FundamentalGroup X x →* G) (g g' : FundamentalGroup X x),
    φ g * φ g' ≠ φ g' * φ g

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a path-connected space the base point does not matter. -/
theorem IsColourable.exists_at [PathConnectedSpace X] (h : IsColourable G X) (y : X) :
    ∃ (φ : FundamentalGroup X y →* G) (g g' : FundamentalGroup X y),
      φ g * φ g' ≠ φ g' * φ g := by
  obtain ⟨x, φ, g, g', hg⟩ := h
  let E := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)
  exact ⟨φ.comp E.toMonoidHom, E.symm g, E.symm g', by simpa using hg⟩

/-- A map which is onto on fundamental groups carries colourings back. -/
theorem IsColourable.of_surjective [PathConnectedSpace Y] (h : IsColourable G Y) (f : C(X, Y))
    {x : X} (hf : Function.Surjective (FundamentalGroup.map f x)) :
    ∃ (ψ : FundamentalGroup Y (f x) →* G) (g g' : FundamentalGroup X x),
      ψ (FundamentalGroup.map f x g) * ψ (FundamentalGroup.map f x g') ≠
        ψ (FundamentalGroup.map f x g') * ψ (FundamentalGroup.map f x g) := by
  obtain ⟨φ, g, g', hg⟩ := h.exists_at (f x)
  obtain ⟨g, rfl⟩ := hf g
  obtain ⟨g', rfl⟩ := hf g'
  exact ⟨φ, g, g', hg⟩

end StatementNotions.NullType
