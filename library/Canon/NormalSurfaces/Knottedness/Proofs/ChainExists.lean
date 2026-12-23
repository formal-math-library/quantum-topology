import Canon.NormalSurfaces.Knottedness.Proofs.Chain

/-!
# Accepted chains from a falling potential

If every good stage either passes the test or has a short vector that leads to a good stage of
smaller potential, then a good stage starts an accepted chain with at most as many vectors as its
potential.  The potential may be any number; for a hierarchy it is the sum over the cells of three
to the power of their complexities.

## Main results

* `Knottedness.runChain_cons`: the stages after the first vector.
* `Knottedness.exists_chain_of_potential`.
-/

namespace NormalSurfaces.Knottedness

/-- A chain after a step that succeeds goes on from the new stage. -/
theorem runChain_cons {step : DartTable → List ℕ → Option DartTable} {cap : ℕ} {t t' : DartTable}
    {v : List ℕ} {vs : List (List ℕ)} (h : step t v = some t')
    (hs : isSmallComplex cap t' = true) :
    runChain step cap t (v :: vs) = runChain step cap t' vs := by
  simp [runChain, h, Option.filter, hs]

/-- **A falling potential gives an accepted chain.** -/
theorem exists_chain_of_potential {step : DartTable → List ℕ → Option DartTable}
    {final : DartTable → Bool} {cap m b : ℕ} (good : DartTable → Prop) (pot : DartTable → ℕ)
    (hstep : ∀ t, good t → final t = true ∨ ∃ v t', v.length ≤ m ∧ (∀ x ∈ v, x < 2 ^ b) ∧
      step t v = some t' ∧ isSmallComplex cap t' = true ∧ good t' ∧ pot t' < pot t)
    {t : DartTable} (ht : good t) :
    ∃ vs : List (List ℕ), vs.length ≤ pot t ∧ (∀ v ∈ vs, v.length ≤ m) ∧
      (∀ v ∈ vs, ∀ x ∈ v, x < 2 ^ b) ∧ acceptsChain step final cap t vs = true := by
  induction hn : pot t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hn
    rcases hstep t ht with h | ⟨v, t', hv, hb, hs, hc, hg, hlt⟩
    · exact ⟨[], Nat.zero_le _, by simp, by simp, by simpa [acceptsChain, runChain] using h⟩
    · obtain ⟨vs, h₁, h₂, h₃, h₄⟩ := ih _ hlt hg rfl
      refine ⟨v :: vs, by simp only [List.length_cons]; omega, List.forall_mem_cons.2 ⟨hv, h₂⟩,
        List.forall_mem_cons.2 ⟨hb, h₃⟩, ?_⟩
      rw [acceptsChain, runChain_cons hs hc]
      exact h₄

end NormalSurfaces.Knottedness
