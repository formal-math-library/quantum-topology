import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects

/-!
# Compact generators of the homotopy category

The homotopy category of a compactly generated stable infinity-category has compact generators.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `SatakeTheory.StableHomotopy.hasCompactGenerators`
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

variable [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] {C : SSet.{u}} {hC : IsStableCategory C}

/-- **Compact generators** of the homotopy category. -/
theorem hasCompactGenerators (h : InfinityCat.IsCompactlyGenerated.{w} C) :
    CoarseFunctor.HasCompactGenerators.{w} (StableHomotopy hC) := by
  obtain ⟨-, hco, hsmall, S, _, hS, hgen⟩ := h
  have hcoc : SSet.IsCocomplete.{w} C := hco
  have := hC.quasicategory
  refine ⟨locallySmall_hoFunctor hsmall, Shrink.{w} S, fun s => hoObj ((equivShrink S).symm s).1,
    fun s => (isCardinalCompact_iff hcoc _).1 (hS _ ((equivShrink S).symm s).2), fun X hX => ?_⟩
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) X
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  refine isZero_of_forall_hom_eq_zero_of_generates (suspensionShiftIso hC) hC (S := S)
    (fun y => ?_) (N := N) fun s hs n => ?_
  · obtain ⟨K, -, p, c, -, hp, hc, hy⟩ := hgen y
    refine ⟨K, coconeCylinder c, hy ▸ isColimitCocone_of_sset hc, fun k => ?_⟩
    rw [ι₀_coconeCylinder]
    exact hp k
  · have h := hX (equivShrink S ⟨s, hs⟩) n
    beta_reduce at h
    rw [Equiv.symm_apply_apply] at h
    exact h

end SatakeTheory.StableHomotopy

end
