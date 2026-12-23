import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.TwoUnitors

/-!
# The 2-unitors of the homotopy 2-category are its comparisons of companions

An isomorphism of 0-cells gives a 1-morphism, its companion, up to one isomorphism.  The unit can be
removed from a threefold tensor product in two ways, both given by the same isomorphism of 0-cells,
and the 2-unitors of the homotopy 2-category are the comparisons of the two.

## Main results

* `StatementNotions.HomotopyTwoCategory.isComparison_iff_eq_twoUnitors`: there are no others.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-- **The 2-unitors of the homotopy 2-category are the comparisons of companions**: modifications
`λ`, `μ` and `ρ` that remove the unit in the first, in the second and in the third place of a
tensor product are the 2-unitors exactly when each of their components compares the 1-morphisms that
one isomorphism of 0-cells gives. -/
theorem isComparison_iff_eq_twoUnitors {C : Dicategory smc.{u, v}}
    (ν : TwoUnitors (unitWithUnitors C)) :
    (∀ A B, IsComparison (ν.lambda A B).hom ∧ IsComparison (ν.mu A B).hom ∧
        IsComparison (ν.rho A B).hom) ↔
      ν.lambda = (leftTwoUnitor C).1 ∧ ν.mu = (middleTwoUnitor C).1 ∧
        ν.rho = (rightTwoUnitor C).1 := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨hl, hm, hr⟩ A B => ?_⟩
  · exact funext fun A => funext fun B => Iso.ext ((h A B).1.eq
      ⟨isCoherent_eqToIso (leftUnitor_tensorHom A.cell B.cell) _ _⟩)
  · exact funext fun A => funext fun B => Iso.ext ((h A B).2.1.eq
      ⟨isCoherent_eqToIso (triangle_tensorHom A.cell B.cell) _ _⟩)
  · exact funext fun A => funext fun B => Iso.ext ((h A B).2.2.eq
      ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom A.cell B.cell) _⟩)
  · rw [hl, hm, hr]
    exact ⟨⟨isCoherent_eqToIso (leftUnitor_tensorHom A.cell B.cell) _ _⟩,
      ⟨isCoherent_eqToIso (triangle_tensorHom A.cell B.cell) _ _⟩,
      ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom A.cell B.cell) _⟩⟩

end StatementNotions.HomotopyTwoCategory
