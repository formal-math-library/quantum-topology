import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension

/-!
# One Hecke colour that acts on the module

Let a map of operations with the module as output go to a part in which no Hecke colour acts, let
one Hecke colour act before the part, and let the labels match.  The nodes of the part are then
those of the whole after the modification.  So the map is a node extension, and its least node over
the start punctures the labels of the colour.

## Main definitions

* `SatakeTheory.Tori.colourNode f a`: the node of the part that punctures the labels of the colour.

## Main results

* `SatakeTheory.Tori.isNodeExtension_of_single`, `SatakeTheory.Tori.isLeastOverStart_colourNode`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsStatement.ModuleOperation LanglandsTheory.Hecke

namespace SatakeTheory.Tori

variable {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) {a : Fin ρ.src.points.index.card}

/-- The node of the part without modification that punctures the labels of a colour. -/
def colourNode (a : Fin ρ.src.points.index.card) : GlobalNode σ where
  inputs := ∅
  punctured := {j | Reaches ρ a (labelMap f j)}
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h.elim

variable {f} (hρ : actingInputs ρ = {a}) (ha : (f.pre.act a).isSome)

include hρ ha

/-- The colours that act over any colours of the part. -/
theorem inputsOver_eq_of_single (U : Set (Fin σ.src.points.index.card)) :
    inputsOver f U = {a} :=
  Set.ext fun _ => ⟨fun h => hρ ▸ h.1, fun h => ⟨hρ.symm ▸ h, Or.inl (h.symm ▸ ha)⟩⟩

variable (hσ : actingInputs σ = ∅) (hl : Function.Bijective (labelMap f))

include hσ hl

/-- **A map in which a single Hecke colour acts is a node extension.** -/
theorem isNodeExtension_of_single : IsNodeExtension f := by
  have hin : ∀ n : GlobalNode σ, n.inputs = ∅ := fun n =>
    Set.subset_empty_iff.1 (hσ ▸ n.inputs_subset)
  have key : ∀ n : GlobalNode ρ, n.inputs = {a} → ∃ m : GlobalNode σ, m.lift f = n := fun n hn =>
    ⟨⟨∅, labelMap f ⁻¹' n.punctured, Set.empty_subset _, fun _ _ _ hb => hb.elim⟩,
      GlobalNode.ext ((inputsOver_eq_of_single hρ ha _).trans hn.symm)
        (Set.image_preimage_eq _ hl.2)⟩
  exact
    { label_bijective := hl
      lift_injective := fun n m e => GlobalNode.ext ((hin n).trans (hin m).symm)
        (hl.1.image_injective (congrArg GlobalNode.punctured e))
      le_of_lift_le := fun {n m} h => ⟨(Set.image_subset_image_iff hl.1).1 h.1, fun x hx =>
        absurd (by rw [hin n, hin m]) hx⟩
      exists_lift_eq := fun n m h => key n (h.trans (inputsOver_eq_of_single hρ ha _))
      inputs_eq_empty := fun n h => by
        rcases Set.subset_singleton_iff_eq.1 (hρ ▸ n.inputs_subset) with h' | h'
        · exact h'
        · exact ((key n h').elim fun m hm => h m hm).elim }

/-- **The least node of the part over the start punctures the labels of the colour.** -/
theorem isLeastOverStart_colourNode : IsLeastOverStart f (colourNode f a) where
  inputs_eq_empty := rfl
  start_le := by
    refine ⟨Set.empty_subset _, fun x hx j hj => ?_⟩
    have hx' : x = a := by
      by_contra hne
      exact hx (iff_of_false (fun h => h.elim) fun h => hne
        ((inputsOver_eq_of_single hρ ha _).subset h))
    obtain ⟨i, rfl⟩ := hl.2 j
    exact ⟨i, hx' ▸ hj, rfl⟩
  le_of_start_le m h := by
    refine ⟨fun j hj => ?_, fun x hx => absurd ?_ hx⟩
    · obtain ⟨i, hi, e⟩ := h.2 a (fun e => e.2 ((inputsOver_eq_of_single hρ ha _).superset rfl)) _ hj
      exact hl.1 e ▸ hi
    · exact iff_of_false (fun h => h.elim) fun h => (hσ ▸ m.inputs_subset h : x ∈ (∅ : Set _))

end SatakeTheory.Tori

end
