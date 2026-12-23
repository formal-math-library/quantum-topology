import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignOrder

/-!
# The runs of the exchange of two steps

A step has one run, and the runs of one input of a join come from the steps.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.exists_eq_comap_stepRun`: the runs of one input of a join.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperation FactorisationOperad
open LanglandsTheory (inputRun)
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

section Runs

variable {ρ ρ' : FactorisationOperation.{w}}

/-- An operation with one input has at most one run. -/
theorem subsingleton_rootSet (h : ρ.src.index.card = 1) : Subsingleton (RootSet ρ) :=
  have : Subsingleton (Fin ρ.src.index.card) := h ▸ inferInstance
  ⟨fun D D' => RootSet.ext (Set.ext fun b => iff_of_true
    (D.nonempty.elim fun a h => Subsingleton.elim a b ▸ h)
    (D'.nonempty.elim fun a h => Subsingleton.elim a b ▸ h))⟩

/-- A run of an operation with one input is no composite. -/
theorem not_isSplit_of_card (h : ρ.src.index.card = 1) {D₁ D₂ D₃ : RootSet ρ} :
    ¬ RootSet.IsSplit D₁ D₂ D₃ := fun hs =>
  have := subsingleton_rootSet h
  have ⟨_, ha⟩ := D₁.nonempty
  Set.disjoint_left.1 hs.disjoint ha (Subsingleton.elim D₁ D₂ ▸ ha)

/-- A run of one input. -/
theorem exists_eq_inputRun {D : RootSet ρ} (h : D.carrier.Subsingleton) :
    ∃ (a : _) (ha : a ∈ heckeInputs ρ), D = inputRun ha := by
  obtain ⟨a, ha⟩ := D.nonempty
  exact ⟨a, D.subset_heckeInputs ha, RootSet.ext (h.eq_singleton_of_mem ha)⟩

end Runs

/-- The run of a step. -/
def stepRun (a : Fin 2) : RootSet (partAt (𝟙 (steps.{w} 2)) a) :=
  inputRun (x := a) ⟨rfl, rfl⟩

theorem eq_stepRun {a : Fin 2} (D : RootSet (partAt (𝟙 (steps.{w} 2)) a)) : D = stepRun a := by
  have h : ∀ b ∈ D.carrier, b = a := fun b hb => Option.some_injective _ (D.subset_heckeInputs hb).2
  obtain ⟨b, hb⟩ := D.nonempty
  exact RootSet.ext (Set.ext fun c => ⟨h c, fun hc => (hc.trans (h b hb).symm) ▸ hb⟩)

theorem carrier_comap_joinToStep (i a : Fin 2) (D : RootSet (partAt (𝟙 (steps.{w} 2)) a)) :
    (RootSet.comap (joinToStep i a) D).carrier = {a} := by
  refine Set.ext fun (b : Fin 2) => (mem_inputsOver_joinToStep_iff i a).trans ?_
  rw [eq_stepRun D]
  exact and_self_iff (a := b = a)

/-- The runs of one input of a join are those of the steps. -/
theorem exists_eq_comap_stepRun {i : Fin 2} {D : RootSet (partAt (join.{w} i) (0 : Fin 1))}
    (h : D.carrier.Subsingleton) : ∃ a, D = RootSet.comap (joinToStep i a) (stepRun a) := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_inputRun h
  exact ⟨a, RootSet.ext (carrier_comap_joinToStep i a _).symm⟩

end SatakeTheory
