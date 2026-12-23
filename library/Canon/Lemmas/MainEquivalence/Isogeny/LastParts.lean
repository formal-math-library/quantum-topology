import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension

/-!
# The last part of an action of colours on a module

An operation with the module as output has the identity of its target as a part, where all colours
have acted.  If at most one Hecke colour acts, the nodes of the whole are those of this part and the
nodes without modification.

## Main definitions

* `MainEquivalence.lastPart ρ`, with `MainEquivalence.toLastPart ρ`.
* `MainEquivalence.reachedNode ρ`: the node at the labels of the colours that act.

## Main results

* `MainEquivalence.isNodeExtension_toLastPart`, `MainEquivalence.isLeastOverStart_reachedNode`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
  LanglandsTheory.Hecke

namespace MainEquivalence

variable (ρ : ModuleOperation.{u + 1})

/-- The identity of the target, with the module as output. -/
abbrev lastPart : ModuleOperation.{u + 1} :=
  ⟨ρ.tgt, ρ.tgt, 𝟙 ρ.tgt⟩

/-- It is a part: all colours act before it. -/
abbrev toLastPart : ρ ⟶ lastPart ρ :=
  ⟨ρ.hom, 𝟙 ρ.tgt, (congrArg (ρ.hom ≫ ·) (Category.comp_id _)).trans (Category.comp_id _),
    HeckeActionOperad.positionsMap_id ρ.tgt _⟩

/-- The labels are kept. -/
theorem labelMap_toLastPart : labelMap (toLastPart ρ) = id :=
  rfl

/-- No colour acts in the last part. -/
theorem inputs_lastPart (n : GlobalNode (lastPart ρ)) : n.inputs = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => Bool.false_ne_true (n.inputs_subset h).1

/-- All colours that act do so before the last part. -/
theorem inputs_lift_toLastPart (n : GlobalNode (lastPart ρ)) :
    (n.lift (toLastPart ρ)).inputs = actingInputs ρ :=
  Set.Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, Or.inl h.1⟩

/-- The punctured labels are kept. -/
theorem punctured_lift_toLastPart (n : GlobalNode (lastPart ρ)) :
    (n.lift (toLastPart ρ)).punctured = n.punctured :=
  Set.image_id _

/-- **With at most one colour that acts** the other nodes have made no modification. -/
theorem isNodeExtension_toLastPart (h : (actingInputs ρ).Subsingleton) :
    IsNodeExtension (toLastPart ρ) where
  label_bijective := Function.bijective_id
  lift_injective n m e := GlobalNode.ext ((inputs_lastPart ρ n).trans (inputs_lastPart ρ m).symm)
    ((punctured_lift_toLastPart ρ n).symm.trans ((congrArg GlobalNode.punctured e).trans
      (punctured_lift_toLastPart ρ m)))
  le_of_lift_le {n m} hle := ⟨punctured_lift_toLastPart ρ n ▸ punctured_lift_toLastPart ρ m ▸ hle.1,
    fun a ha => absurd (by rw [inputs_lastPart ρ n, inputs_lastPart ρ m]) ha⟩
  exists_lift_eq n m e := ⟨⟨∅, n.punctured, Set.empty_subset _, fun _ _ _ h => h.elim⟩,
    GlobalNode.ext ((inputs_lift_toLastPart ρ _).trans
      ((inputs_lift_toLastPart ρ m).symm.trans e.symm)) (punctured_lift_toLastPart ρ _)⟩
  inputs_eq_empty n hn := by
    refine Set.not_nonempty_iff_eq_empty.1 fun ⟨a, ha⟩ => hn
      ⟨∅, n.punctured, Set.empty_subset _, fun _ _ _ h => h.elim⟩ ?_
    refine GlobalNode.ext ((inputs_lift_toLastPart ρ _).trans ?_) (punctured_lift_toLastPart ρ _)
    exact Set.Subset.antisymm (fun b hb => h hb (n.inputs_subset ha) ▸ ha) n.inputs_subset

/-- The node without modification that punctures the labels of the colours that act. -/
def reachedNode : GlobalNode (lastPart ρ) where
  inputs := ∅
  punctured := {j | ∃ a ∈ actingInputs ρ, Reaches ρ a j}
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h.elim

/-- **It is the least node of the last part over the start.** -/
theorem isLeastOverStart_reachedNode : IsLeastOverStart (toLastPart ρ) (reachedNode ρ) where
  inputs_eq_empty := rfl
  start_le := by
    refine ⟨Set.empty_subset _, fun a ha j hj => ?_⟩
    rw [inputs_lift_toLastPart] at ha
    rw [punctured_lift_toLastPart]
    exact ⟨a, by_contra fun h => ha (iff_of_false (fun h' => h'.elim) h), hj⟩
  le_of_start_le m hm := by
    refine ⟨fun j ⟨a, ha, hj⟩ => punctured_lift_toLastPart ρ m ▸ hm.2 a (fun e => ?_) j hj,
      fun a ha => absurd (by rw [inputs_lastPart ρ m]; rfl) ha⟩
    exact (e.2 ((inputs_lift_toLastPart ρ m).symm ▸ ha)).elim

end MainEquivalence

end
