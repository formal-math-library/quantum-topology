import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# The nodes over an operation with one step

When one input of Hecke kind acts, every node is a restriction of the node before the step or of
the one after it, around all points, and a node that is one of both is one of the node with all
points punctured.

## Main results

* `SatakeTheory.LocalHecke.before_le_or_after_le`, `SatakeTheory.LocalHecke.offPoints_le`
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.FactorisationOperation

namespace SatakeTheory.LocalHecke

variable {ρ : FactorisationOperation.{w}} (hρ : (heckeInputs ρ).Subsingleton) (D : RootSet ρ)

include hρ

/-- The run of the only step holds every input of Hecke kind. -/
theorem carrier_eq_heckeInputs : D.carrier = heckeInputs ρ :=
  have ⟨_, ha⟩ := D.nonempty
  D.subset_heckeInputs.antisymm fun _ hb => hρ (D.subset_heckeInputs ha) hb ▸ ha

/-- There is one run. -/
theorem subsingleton_rootSet : Subsingleton (RootSet ρ) :=
  ⟨fun D D' => RootSet.ext
    ((carrier_eq_heckeInputs hρ D).trans (carrier_eq_heckeInputs hρ D').symm)⟩

/-- The only step reaches every label. -/
theorem reaches_of_mem {a : Fin ρ.src.index.card} (ha : a ∈ D.carrier) (j : Label ρ) :
    Reaches ρ a j := by
  obtain ⟨b, hb, i, hk, rfl⟩ := ρ.hom.exists_eq_label ρ.root D.isHecke j
  obtain rfl : b = a := hρ ⟨hk, hb⟩ (D.subset_heckeInputs ha)
  exact ⟨hb, i, rfl⟩

theorem labels_eq_univ : D.labels = Set.univ :=
  have ⟨a, ha⟩ := D.nonempty
  Set.eq_univ_of_forall fun j => ⟨a, ha, reaches_of_mem hρ D ha j⟩

/-- No step comes before the only one. -/
theorem inputs_before : D.before.inputs = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ha =>
    ha.1 ((carrier_eq_heckeInputs hρ D).ge (D.before.inputs_subset ha))

/-- A set of inputs of Hecke kind is empty or holds the only step. -/
theorem inputs_eq_or (n : ChainNode ρ) :
    n.inputs = D.before.inputs ∨ n.inputs = D.after.inputs := by
  have hb := inputs_before hρ D
  rcases n.inputs.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl (h.trans hb.symm)
  · refine Or.inr (Eq.trans ?_ ((congrArg (· ∪ D.carrier) hb).trans (Set.empty_union _)).symm)
    rw [carrier_eq_heckeInputs hρ D]
    exact n.inputs_subset.antisymm fun b hb => hρ (n.inputs_subset ha) hb ▸ ha

/-- **Every node restricts from the node before the step or from the one after it.** -/
theorem before_le_or_after_le (n : ChainNode ρ) : D.before ≤ n ∨ D.after ≤ n :=
  (inputs_eq_or hρ D n).imp
    (fun h => ⟨(labels_eq_univ hρ D).ge.trans' (Set.subset_univ _), fun _ hj _ => hj.elim,
      fun _ ha => absurd (by rw [h]) ha⟩)
    fun h => ⟨(labels_eq_univ hρ D).ge.trans' (Set.subset_univ _), fun _ hj _ => hj.elim,
      fun _ ha => absurd (by rw [h]) ha⟩

/-- **A node that restricts from both restricts from the one with all points punctured.** -/
theorem offPoints_le {n : ChainNode ρ} (h₀ : D.before ≤ n) (h₁ : D.after ≤ n) :
    D.after.offPoints D.labels ≤ n := by
  obtain ⟨a, ha⟩ := D.nonempty
  have ha₀ : a ∉ D.before.inputs := fun h => h.1 ha
  have ha₁ : a ∈ D.after.inputs := Or.inr ha
  have key : ∀ j, Near ρ n.support j → j ∈ n.punctured := fun j hj => by
    by_cases hn : a ∈ n.inputs
    · exact h₀.2.2 a (fun h => ha₀ (h.2 hn)) j (reaches_of_mem hρ D ha j) hj
    · exact h₁.2.2 a (fun h => hn (h.1 ha₁)) j (reaches_of_mem hρ D ha j) hj
  exact ⟨h₁.1, fun j _ => key j, fun _ _ j _ => key j⟩

end SatakeTheory.LocalHecke
