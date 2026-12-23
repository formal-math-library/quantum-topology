/-
The chosen cells of nets that are made of identity sectors.
-/
import Canon.Lemmas.Supplements.ConformalNets.Swap
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations

/-!
# The chosen identity cells

The passes, the identity expansions, the flip and the swap of the chosen dicategory of nets are the
maps of the source, for the `1 ⊠ 1` isomorphism, the collapse and the commutator of the gap shift,
and the chosen twists of the identity sectors.

## Main results

* `Supplements.ConformalNets.hasIdentityCells`: these cells are those of nets.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

/-- **The chosen cells made of identity sectors are those of nets.** -/
theorem hasIdentityCells (C : LawfulChoices) : HasIdentityCells C.op C.transformations := by
  obtain ⟨Ω, -⟩ := exists_vacuumFusion C.toChoices
  refine ⟨Ω, C.gap.left, fun _ _ D => C.leftVacuumTwist D, fun _ _ D => C.rightVacuumTwist D, _, _,
    C.gap.gap, [gapPair C.gap], ⟨(isUnitFunctor_twisting C.toChoices).1,
      (isUnitFunctor_twisting C.toChoices).2, HEq.rfl, HEq.rfl⟩,
    fun {A B D E} H x hx => ?_, fun {A B N} D E x y e hx hy => ?_, fun A a ha => ?_⟩
  · cases hx
    exact ⟨_, _, HEq.rfl, HEq.rfl, isIdentityPass_passIso C.toChoices H⟩
  · cases hx; cases hy; cases e
    exact ⟨⟨_, _, HEq.rfl, HEq.rfl, isIdentityExpansion_expansionIso C.toChoices Ω D E⟩,
      _, HEq.rfl, isIdentityFlip_flipIso C.toChoices D E⟩
  · cases ha
    exact ⟨_, HEq.rfl, isIdentitySwap_swapIso C.toChoices A⟩

end Supplements.ConformalNets

end
