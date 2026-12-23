import Canon.Lemmas.LanglandsTheory.Hecke.FirstColour
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# The part at the end when one colour acts

When one Hecke colour acts on the module, the part after it is that of the identity at the end.  The
map to this part is a node extension, and the least node of the part over the start punctures the
labels of the colour.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isNodeExtension_toEnd`
* `SatakeTheory.MainEquivalence.endNode`, `SatakeTheory.MainEquivalence.isLeastOverStart_endNode`
-/

universe u

open CategoryTheory LanglandsStatement LanglandsStatement.ModuleOperation LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}

/-- All acting colours come before the part at the end. -/
theorem inputsOver_toEnd (U : Set (Fin Z.points.index.card)) :
    inputsOver (toEnd h) U = actingInputs (mapOperation h) :=
  Set.ext fun _ => ⟨fun hx => hx.1, fun hx => ⟨hx, Or.inl hx.1⟩⟩

theorem inputs_eq_empty_of_identity (n : GlobalNode (identityOperation Z)) : n.inputs = ∅ :=
  Set.subset_empty_iff.1 ((isIdle_identityOperation Z).subset.trans' n.inputs_subset)

variable {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

include ha

/-- **The map to the part at the end is a node extension.** -/
theorem isNodeExtension_toEnd : IsNodeExtension (toEnd h) where
  label_bijective := Function.bijective_id
  lift_injective n m e := GlobalNode.ext
    ((inputs_eq_empty_of_identity n).trans (inputs_eq_empty_of_identity m).symm)
    ((Set.image_id _).symm.trans ((congrArg GlobalNode.punctured e).trans (Set.image_id _)))
  le_of_lift_le {n m} hle := by
    refine ⟨(Set.image_id n.punctured).symm ▸ (Set.image_id m.punctured) ▸ hle.1, fun x hx => ?_⟩
    rw [inputs_eq_empty_of_identity, inputs_eq_empty_of_identity] at hx
    exact absurd Iff.rfl hx
  exists_lift_eq n m e := ⟨⟨∅, n.punctured, Set.empty_subset _, fun _ _ _ hb => hb.elim⟩,
    GlobalNode.ext ((inputsOver_toEnd _).trans ((inputsOver_toEnd _).symm.trans e.symm))
      (Set.image_id _)⟩
  inputs_eq_empty n hn := by
    refine (Set.subset_singleton_iff_eq.1 (n.inputs_subset.trans ha.le)).resolve_right fun e => ?_
    exact hn ⟨∅, n.punctured, Set.empty_subset _, fun _ _ _ hb => hb.elim⟩
      (GlobalNode.ext ((inputsOver_toEnd _).trans (ha.trans e.symm)) (Set.image_id _))

omit ha in
variable (h a) in
/-- The node of the part at the end that punctures the labels of the colour. -/
def endNode : GlobalNode (identityOperation Z) where
  inputs := ∅
  punctured := {j | Reaches (mapOperation h) a j}
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ hb := hb.elim

/-- **It is the least node of the part over the start.** -/
theorem isLeastOverStart_endNode : IsLeastOverStart (toEnd h) (endNode h a) where
  inputs_eq_empty := rfl
  start_le := by
    refine ⟨Set.empty_subset _, fun x hx j hj => ⟨j, ?_, rfl⟩⟩
    obtain rfl : x = a := by
      by_contra hne
      refine hx (iff_of_false (fun h => h.elim) fun hx' => hne ?_)
      exact ha.subset hx'.1
    exact hj
  le_of_start_le m hm := by
    refine ⟨fun j hj => (Set.image_id m.punctured).le (hm.2 a (fun e => ?_) j hj), fun x hx => ?_⟩
    · exact e.2 ((inputsOver_toEnd _).symm.subset (ha.symm.subset rfl))
    · exact absurd (inputs_eq_empty_of_identity m ▸ Iff.rfl) hx

end SatakeTheory.MainEquivalence

end
