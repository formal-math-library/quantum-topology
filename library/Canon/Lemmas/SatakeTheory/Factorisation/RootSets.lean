import Canon.Lemmas.SatakeTheory.Factorisation.InputParts

/-!
# The runs of the parts of single inputs

A part that singles out one Hecke input has one run, which lies under the run of that input.

## Main results

* `SatakeTheory.Factorisation.IsInputPart.exists_isComap`, `eq_of_isComap`
* `SatakeTheory.Factorisation.exists_carrier_eq_singleton`
-/

universe w

open InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace SatakeTheory.Factorisation

variable {ρ ρ' : FactorisationOperation.{w}} {a : Fin ρ.src.index.card}

/-- A run of one input is the run of a Hecke input. -/
theorem exists_carrier_eq_singleton {D : RootSet ρ} (hD : D.carrier.Subsingleton) :
    ∃ a : heckeInputs ρ, D.carrier = {a.1} :=
  have ⟨b, hb⟩ := D.nonempty
  ⟨⟨b, D.subset_heckeInputs hb⟩, hD.eq_singleton_of_mem hb⟩

namespace IsInputPart

variable {f : ρ ⟶ ρ'} (h : IsInputPart f a)
include h

/-- A part of one input has one Hecke input. -/
theorem subsingleton_heckeInputs : (heckeInputs ρ').Subsingleton := by
  intro x hx y hy
  obtain ⟨b, hb, -, hbk, -⟩ := f.pre.exists_eq_label x hx.1 0
  obtain ⟨c, hc, -, hck, -⟩ := f.pre.exists_eq_label y hy.1 0
  obtain rfl : b = a := h.inputsBelow_eq.le ⟨hbk, x, trivial, hb, hx.2⟩
  obtain rfl : c = b := h.inputsBelow_eq.le ⟨hck, y, trivial, hc, hy.2⟩
  exact Option.some_injective _ (hb.symm.trans hc)

/-- The run of the input lies over a run of the part. -/
theorem exists_isComap {D : RootSet ρ} (hD : D.carrier = {a}) :
    ∃ D' : RootSet ρ', RootSet.IsComap f D D' := by
  obtain ⟨hk, a', -, hf, hg⟩ := h.inputsBelow_eq.ge (rfl : a = a)
  refine ⟨⟨heckeInputs ρ', subset_rfl, ⟨a', mem_heckeInputs_pre hk hf hg⟩, fun _ _ _ h₂ => ?_⟩, ?_⟩
  · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 h₂
    exact (mem_heckeInputs_of_precedes hd).1
  · exact hD.trans (Set.Subset.antisymm
      (Set.singleton_subset_iff.2 ⟨hk, a', mem_heckeInputs_pre hk hf hg, hf, hg⟩)
      fun _ hb => h.inputsBelow_eq.le (mem_inputsBelow hb))

/-- A run over one of the part is the run of the input. -/
theorem carrier_eq_of_isComap {D : RootSet ρ} {D' : RootSet ρ'} (e : RootSet.IsComap f D D') :
    D.carrier = {a} := by
  obtain ⟨b, hb⟩ := D.nonempty
  have hsub : D.carrier ⊆ {a} := fun c hc => h.inputsBelow_eq.le (mem_inputsBelow (e.le hc))
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (hsub hb ▸ hb))

/-- A part of one input has one run. -/
theorem eq_of_rootSet (D D' : RootSet ρ') : D = D' := by
  have key : ∀ E : RootSet ρ', E.carrier = heckeInputs ρ' := fun E => by
    obtain ⟨b, hb⟩ := E.nonempty
    exact E.subset_heckeInputs.antisymm fun c hc =>
      h.subsingleton_heckeInputs (E.subset_heckeInputs hb) hc ▸ hb
  exact RootSet.ext ((key D).trans (key D').symm)

end IsInputPart

end SatakeTheory.Factorisation
