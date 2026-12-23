/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.UnitStages
import Canon.Lemmas.OblomkovRozansky.UnitorIso

/-!
# The unit law of the convolution

Convolution with a unit factorisation, on either side, is naturally isomorphic to the identity of
the homotopy category of factorisations of the potential of `𝒳_2`.

## Main results

* `OblomkovRozansky.IsUnitFactorization.nonempty_leftUnitor`,
  `OblomkovRozansky.IsUnitFactorization.nonempty_rightUnitor`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}

/-- `G` acts trivially on a unit factorisation. -/
theorem IsUnitFactorization.leftTrivial (hU : IsUnitFactorization U) : U.LeftTrivial := by
  obtain ⟨e, hS⟩ := hU.exists_isSplitBasis
  intro g w
  refine LinearMap.congr_fun (f := U.rep ((g, 1, 1) : EquivGroup _ n 2)) (g := LinearMap.id)
    (e.ext fun A => ?_) w
  rw [← BorelSpace.strongIncl_left, hS.rep]
  simp [unitBottom, unitRowWeight]

/-- **The left unit law**: convolution with the unit on the left is naturally isomorphic to the
identity. -/
theorem IsUnitFactorization.nonempty_leftUnitor (hU : IsUnitFactorization U) :
    Nonempty (Prod.sectR ((CategoryTheory.Quotient.functor
        (@homotopic _ _ _ _ _ (configurationSpace n 2) (potential n) _)).obj U) _ ⋙ convolution n ≅
      𝟭 (LargeHomotopyCategory (configurationSpace n 2) (potential n) true false)) := by
  obtain ⟨e, hS⟩ := hU.exists_isSplitBasis
  exact nonempty_leftUnitorIso hU.leftTrivial hS.splitBottom_comp_sign_unit
    fun Y C i hC hY => hS.isAcyclicMap_leftUnitMap hU.leftTrivial hY hC i

/-- **The right unit law**: convolution with the unit on the right is naturally isomorphic to the
identity. -/
theorem IsUnitFactorization.nonempty_rightUnitor (hU : IsUnitFactorization U) :
    Nonempty (Prod.sectL _ ((CategoryTheory.Quotient.functor
        (@homotopic _ _ _ _ _ (configurationSpace n 2) (potential n) _)).obj U) ⋙ convolution n ≅
      𝟭 (LargeHomotopyCategory (configurationSpace n 2) (potential n) true false)) := by
  obtain ⟨e, hS⟩ := hU.exists_isSplitBasis
  exact nonempty_rightUnitorIso hU.leftTrivial
    fun Y C i hC hY => hS.isAcyclicMap_rightUnitMap hU.leftTrivial hY hC i

end OblomkovRozansky
