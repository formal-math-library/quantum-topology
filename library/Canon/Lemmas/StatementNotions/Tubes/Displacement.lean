/-
Injective maps that move no point far.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Injective maps that move no point far

Such a map of a finite-dimensional space to itself is open, proper and hence onto.

## Main results

* `StatementNotions.Tubes.exists_homeomorph_of_norm_sub_le`
-/

open Filter Function

namespace StatementNotions.Tubes

/-- **An injective map that moves no point far is a homeomorphism.** -/
theorem exists_homeomorph_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f) (hi : Injective f) {C : ℝ}
    (hC : ∀ x, ‖f x - x‖ ≤ C) : ∃ e : E ≃ₜ E, ⇑e = f := by
  have ho : IsOpenMap f := fun _ hU =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hf.continuousOn hi.injOn
  have hc : IsClosedMap f := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf, tendsto_cocompact_cocompact_of_norm
      fun r => ⟨r + C, fun x hx => ?_⟩⟩).isClosedMap
    linarith [norm_le_norm_add_norm_sub (f x) x, hC x]
  have hs : Surjective f := Set.range_eq_univ.1 <|
    IsClopen.eq_univ ⟨hc.isClosed_range, ho.isOpen_range⟩ (Set.range_nonempty f)
  exact ⟨(Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousOpen hf ho, rfl⟩

end StatementNotions.Tubes
