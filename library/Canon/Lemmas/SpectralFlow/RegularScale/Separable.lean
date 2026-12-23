/-
The completion of a space with a solvable operator is separable.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.TotallyBounded
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# Separability

A space with a solvable operator is a countable union of sets that are bounded in the graph norm.
Their images in the completion are totally bounded, so the completion is separable.

## Main result

* `SpectralFlow.SolvableOperator.separableSpace_completion`
-/

open Module Set TopologicalSpace UniformSpace

namespace SpectralFlow.SolvableOperator

/-- The completion of a space with a solvable operator is separable. -/
theorem separableSpace_completion {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) : SeparableSpace (Completion S) := by
  have h (n : ℕ) : TotallyBounded (((↑) : S → Completion S) '' {v | ‖v‖ ≤ n ∧ ‖T v‖ ≤ n}) :=
    SeibergWitten.Cylinder.totallyBounded_of_forall_subseq_cauchySeq fun x hx => by
      choose u hu hux using hx
      obtain rfl : (fun k => (u k : Completion S)) = x := funext hux
      obtain ⟨φ, hφ, hc⟩ := hT.exists_cauchySeq_subseq n u (fun k => (hu k).1) fun k => (hu k).2
      exact ⟨φ, hφ, hc.map (Completion.uniformContinuous_coe S)⟩
  rw [← isSeparable_univ_iff, ← Completion.denseRange_coe.closure_range]
  refine (IsSeparable.iUnion fun n => (h n).isSeparable).closure.mono (closure_mono ?_)
  rintro _ ⟨v, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖v‖ ‖T v‖)
  exact mem_iUnion.2 ⟨n, v, ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩, rfl⟩

end SpectralFlow.SolvableOperator
