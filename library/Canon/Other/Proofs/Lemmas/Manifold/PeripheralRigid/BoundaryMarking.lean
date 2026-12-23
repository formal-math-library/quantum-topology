import Canon.Other.Proofs.Lemmas.GroupTheory.BoundaryWords
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPeripheral

/-!
# Markings of bounded surfaces

A space with boundary is marked at a boundary point when its fundamental group there is free and
the boundary loops, tied to the point, are the words of a boundary system. The boundary then
satisfies a relation in the abelianised group, which is all that is needed of the source of a map
between surfaces.

## Main definitions

* `Canon.BoundaryMarking`: a marking of a space with boundary at a boundary point.
* `Canon.BoundaryRelation`: a relation of the boundary loops in the abelianised group.

## Main results

* `Canon.BoundaryMarking.boundaryRelation`
-/

noncomputable section

open Function
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures (tie tieHom)

variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]

/-- A free basis of the fundamental group at a boundary point in which the loops of the boundary
circles near that point, tied to it, are the words of a boundary system. -/
structure BoundaryMarking (i : C(A, M)) (a : A) where
  /-- The letters. -/
  gen : Type
  /-- The boundary circles. -/
  circles : Type
  [fintype : Fintype circles]
  /-- The word of a circle. -/
  word : circles → List (gen × Bool)
  isBoundarySystem : IsBoundarySystem word
  /-- The free basis. -/
  equiv : FreeGroup gen ≃* FundamentalGroup M (i a)
  /-- A point on each circle. -/
  point : circles → A
  /-- The loop of each circle. -/
  loop : ∀ j, Quotient (point j) (point j)
  /-- A path to each circle. -/
  path : ∀ j, Quotient (i a) (i (point j))
  equiv_word : ∀ j, equiv (FreeGroup.mk (word j)) = tie (path j) ((loop j).map i)
  mem_zpowers : ∀ j (c : FundamentalGroup A (point j)),
    c ∈ Subgroup.zpowers (FundamentalGroup.fromPath (loop j))
  loop_ne_one : ∀ j, FundamentalGroup.fromPath (loop j) ≠ 1
  not_joined : Pairwise fun j k => ¬ Joined (point j) (point k)
  exists_joined : ∀ y, Joined (i a) (i y) → ∃ j, Joined y (point j)

/-- Boundary loops near a point, on different circles and none of them trivial in the boundary, a
combination of which with non-zero coefficients dies in the abelianised fundamental group. -/
structure BoundaryRelation (i : C(A, M)) (a : A) where
  /-- The boundary circles. -/
  circles : Type
  [fintype : Fintype circles]
  [nonempty : Nonempty circles]
  /-- A point on each circle. -/
  point : circles → A
  /-- The loop of each circle. -/
  loop : ∀ j, Quotient (point j) (point j)
  /-- A path to each circle. -/
  path : ∀ j, Quotient (i a) (i (point j))
  /-- The coefficient of each circle. -/
  coeff : circles → ℤ
  coeff_ne_zero : ∀ j, coeff j ≠ 0
  loop_ne_one : ∀ j, FundamentalGroup.fromPath (loop j) ≠ 1
  not_joined : Pairwise fun j k => ¬ Joined (point j) (point k)
  sum_eq_zero : ∑ j, coeff j •
    Additive.ofMul (Abelianization.of (tie (path j) ((loop j).map i))) = 0

instance {i : C(A, M)} {a : A} (P : BoundaryMarking i a) : Fintype P.circles := P.fintype

instance {i : C(A, M)} {a : A} (R : BoundaryRelation i a) : Fintype R.circles := R.fintype

instance {i : C(A, M)} {a : A} (R : BoundaryRelation i a) : Nonempty R.circles := R.nonempty

/-- The boundary loops of a marking sum to zero. -/
def BoundaryMarking.boundaryRelation {i : C(A, M)} {a : A} (P : BoundaryMarking i a) :
    BoundaryRelation i a where
  circles := P.circles
  nonempty := ⟨(P.exists_joined a (.refl _)).choose⟩
  point := P.point
  loop := P.loop
  path := P.path
  coeff _ := 1
  coeff_ne_zero _ := one_ne_zero
  loop_ne_one := P.loop_ne_one
  not_joined := P.not_joined
  sum_eq_zero := by
    have h := congrArg (MonoidHom.toAdditive (Abelianization.map P.equiv.toMonoidHom))
      P.isBoundarySystem.sum_abelianization_eq_zero
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [one_smul, ← P.equiv_word]
    rfl

end Canon
