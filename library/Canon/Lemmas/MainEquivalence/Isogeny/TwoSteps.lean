import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor

/-!
# Sets of steps of the convolution of two steps

The convolution of two steps has three sets of steps closed under predecessors: none, the first step
and both.  So a property of such sets that holds for none and for both, and before a step when it
holds after it and conversely, holds for all.

## Main definitions and results

* `MainEquivalence.twoSteps`: the convolution of two steps.
* `MainEquivalence.forall_inputs_twoSteps`: the statement on properties of sets of steps.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement FactorisationOperation
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory (convolveSteps)

namespace MainEquivalence

/-- The convolution of two steps at one label. -/
abbrev twoSteps : FactorisationOperation.{u + 1} :=
  ⟨steps 2, steps 1, convolveSteps 1, (0 : Fin 1)⟩

/-- Steps precede one another in their order. -/
theorem precedes_twoSteps_iff (a b : Fin 2) : Precedes twoSteps.{u} a b ↔ a < b :=
  ⟨fun ⟨_, h⟩ => h.2.2, fun h => ⟨(0 : Fin 1), Subsingleton.elim _ _, Subsingleton.elim _ _, h⟩⟩

/-- **A property holds for all sets of steps** if it holds for none and for all steps, and holds
before one of the steps exactly when it holds after it. -/
theorem forall_inputs_twoSteps {ρ : FactorisationOperation.{u + 1}} (h : ρ = twoSteps)
    {Q : Set (Fin ρ.src.index.card) → Prop} (h₀ : Q ∅) (h₁ : Q (heckeInputs ρ))
    {a : Fin ρ.src.index.card} (h₂ : Q (predecessors ρ {a}) ↔ Q ({a} ∪ predecessors ρ {a}))
    {U : Set (Fin ρ.src.index.card)} (hU : ∀ a b, Precedes ρ a b → b ∈ U → a ∈ U) : Q U := by
  subst h
  change Set (Fin 2) → Prop at Q
  change Set (Fin 2) at U
  change Fin 2 at a
  have hT (a b : Fin 2) : Relation.TransGen (Precedes twoSteps.{u}) a b ↔ a < b := by
    refine ⟨fun h => ?_, fun h => .single ((precedes_twoSteps_iff a b).2 h)⟩
    induction h with
    | single h => exact (precedes_twoSteps_iff a _).1 h
    | tail _ h ih => exact ih.trans ((precedes_twoSteps_iff _ _).1 h)
  have hp : predecessors twoSteps.{u} {a} = Set.Iio a := Set.ext fun b =>
    ⟨fun ⟨_, _, hc, h⟩ => (hT b a).1 (hc ▸ h), fun h => ⟨ne_of_lt h, a, rfl, (hT b a).2 h⟩⟩
  have hh : heckeInputs twoSteps.{u} = Set.univ := Set.eq_univ_of_forall fun _ => ⟨rfl, rfl⟩
  rw [hp] at h₂
  rw [hh] at h₁
  by_cases h1 : (1 : Fin 2) ∈ U
  · have h0 : (0 : Fin 2) ∈ U := hU 0 1 ((precedes_twoSteps_iff 0 1).2 (by decide)) h1
    rwa [show U = Set.univ from Set.eq_univ_of_forall (Fin.forall_fin_two.2 ⟨h0, h1⟩)]
  by_cases h0 : (0 : Fin 2) ∈ U
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · have e : U = {0} ∪ Set.Iio 0 := Set.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩)
      have e' : Set.Iio (0 : Fin 2) = ∅ := by simp
      rw [e]
      exact h₂.1 (e' ▸ h₀)
    · have e : U = Set.Iio 1 := Set.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩)
      have e' : {1} ∪ Set.Iio (1 : Fin 2) = Set.univ :=
        Set.eq_univ_of_forall (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      rw [e]
      exact h₂.2 (e' ▸ h₁)
  · rwa [show U = ∅ from Set.eq_empty_of_forall_notMem (Fin.forall_fin_two.2 ⟨h0, h1⟩)]

end MainEquivalence
