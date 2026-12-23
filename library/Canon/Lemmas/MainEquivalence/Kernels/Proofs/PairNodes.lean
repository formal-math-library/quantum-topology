import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairOperations

/-!
# The nodes of two colours that act in turn

When two colours act in turn the action of the second one has the nodes at which the first one has
acted, and the first step is at the labels of the first colour.

## Main results

* `MainEquivalence.isNodeExtension_secondOfPair`: the nodes of the second action.
* `MainEquivalence.isLeastOverStart_secondOfPair`: the labels of the first step.
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke ModuleOperation
  SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace MainEquivalence

variable {n r t s : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {e : Fin (t + 1) → Fin s}

/-- The first of two colours that act in turn acts at its labels. -/
theorem act_jointAction_zero : (jointAction (pairJoin.{u} q hq) e).hom.act (0 : Fin 2) =
    some (e ∘ q ∘ leftLabel n r) :=
  (congrArg (fun f => Hom.act f (0 : Fin 2)) (actBeside_comp q hq e)).symm.trans
    (compAct_of_none (actBeside r (e ∘ q ∘ leftLabel n r)) _ (a := (0 : Fin 2)) rfl)

/-- So does the second one. -/
theorem act_jointAction_one : (jointAction (pairJoin.{u} q hq) e).hom.act (1 : Fin 2) =
    some (e ∘ q ∘ rightLabel n r) :=
  (congrArg (fun f => Hom.act f (1 : Fin 2)) (actBeside_comp q hq e)).symm.trans
    ((compAct_of_index (actBeside r (e ∘ q ∘ leftLabel n r)) (colourAction r _) (a := (1 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl)

/-- Both colours act. -/
theorem mem_actingInputs_jointAction (a : Fin 2) :
    a ∈ actingInputs (jointAction (pairJoin.{u} q hq) e) := by
  match a with
  | 0 => exact ⟨(congrArg Option.isSome act_jointAction_zero).trans rfl, rfl⟩
  | 1 => exact ⟨(congrArg Option.isSome act_jointAction_one).trans rfl, rfl⟩

/-- The first colour comes before the second one. -/
theorem before_jointAction :
    (jointAction (pairJoin.{u} q hq) e).hom.before (0 : Fin 2) (1 : Fin 2) := by
  let M := SatakeTheory.ModuleFibre.withModule (pairObject.{u + 1} n r).points s ⟶ moduleObject s
  have h (a : Fin 2) := (congrArg (fun f : M => IsActingHecke f.act a) (actBeside_comp q hq e)).mpr
    (mem_actingInputs_jointAction a)
  exact (congrArg (fun f : M => f.before (0 : Fin 2) (1 : Fin 2)) (actBeside_comp q hq e)).mp
    ⟨h 0, h 1, Or.inr (Or.inl ⟨rfl, nofun⟩)⟩

/-- The first colour reaches its labels. -/
theorem reaches_jointAction_zero_iff {j : Fin s} :
    Reaches (jointAction (pairJoin.{u} q hq) e) (0 : Fin 2) j ↔
      j ∈ Set.range fun i : ULift.{u} (Fin (n + 1)) => e (q (leftLabel n r i.down)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, i, rfl⟩
    obtain rfl := Option.some_injective _ (act_jointAction_zero.symm.trans hl)
    exact ⟨ULift.up i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, act_jointAction_zero, i.down, rfl⟩

/-- The second colour reaches the same labels when it acts alone. -/
theorem reaches_jointAction_one_iff {j : Fin s} :
    Reaches (jointAction (pairJoin.{u} q hq) e) (1 : Fin 2) j ↔
      Reaches (mapOperation (colourAction.{u + 1} r (e ∘ q ∘ rightLabel n r))) (0 : Fin 1) j :=
  exists_congr fun _ => and_congr_left fun _ => by
    rw [act_jointAction_one]
    rfl

/-- The colours over a set of colours of the second action. -/
theorem mem_inputsOver_secondOfPair (a : Fin 2) (U : Set (Fin 1)) :
    a ∈ inputsOver (secondOfPair.{u} q hq e) U ↔ a = 0 ∨ (0 : Fin 1) ∈ U := by
  refine (and_iff_right (mem_actingInputs_jointAction a)).trans ?_
  match a with
  | 0 => exact iff_of_true (Or.inl rfl) (Or.inl rfl)
  | 1 =>
    refine ⟨?_, fun h => Or.inr ⟨(0 : Fin 1), rfl, h.resolve_left one_ne_zero⟩⟩
    rintro (h | ⟨x, -, h⟩)
    · exact nomatch (h : false = true)
    · exact Or.inr (Subsingleton.elim (α := Fin 1) x 0 ▸ h)

/-- The second colour is over that of the second action. -/
theorem one_mem_inputsOver_secondOfPair {U : Set (Fin 1)} :
    (1 : Fin 2) ∈ inputsOver (secondOfPair.{u} q hq e) U ↔ (0 : Fin 1) ∈ U :=
  (mem_inputsOver_secondOfPair 1 U).trans (or_iff_right one_ne_zero)

variable (q hq e)

/-- **The second of two colours** acts after one step. -/
theorem isNodeExtension_secondOfPair : IsNodeExtension (secondOfPair.{u} q hq e) where
  label_bijective := Function.bijective_id
  lift_injective a b h := by
    refine GlobalNode.ext (Set.ext fun (x : Fin 1) => ?_)
      ((Set.image_id _).symm.trans ((congrArg GlobalNode.punctured h).trans (Set.image_id _)))
    obtain rfl := Subsingleton.elim x 0
    exact one_mem_inputsOver_secondOfPair.symm.trans ((Set.ext_iff.1 (congrArg GlobalNode.inputs h)
      (1 : Fin 2)).trans one_mem_inputsOver_secondOfPair)
  le_of_lift_le {a b} h := by
    refine ⟨(Set.image_id a.punctured).symm ▸ (Set.image_id b.punctured) ▸ h.1,
      fun (x : Fin 1) hx j hj => ?_⟩
    obtain rfl := Subsingleton.elim x 0
    exact (Set.image_id b.punctured).le (h.2 (1 : Fin 2) (fun h' => hx
      (one_mem_inputsOver_secondOfPair.symm.trans (h'.trans one_mem_inputsOver_secondOfPair))) j
        (reaches_jointAction_one_iff.2 hj))
  exists_lift_eq a b h := ⟨⟨b.inputs, a.punctured, b.inputs_subset, b.mem_of_before⟩,
    GlobalNode.ext h.symm (Set.image_id _)⟩
  inputs_eq_empty a h := by
    by_contra hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hn
    have h₀ : (0 : Fin 2) ∈ a.inputs := match x, hx with
      | (0 : Fin 2), hx => hx
      | (1 : Fin 2), hx => a.mem_of_before _ _ before_jointAction hx
    refine h ⟨{_x | (1 : Fin 2) ∈ a.inputs}, a.punctured, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ h => h.elim⟩ (GlobalNode.ext (Set.ext fun (x : Fin 2) => ?_) (Set.image_id _))
    refine (mem_inputsOver_secondOfPair x _).trans ?_
    match x with
    | 0 => exact iff_of_true (Or.inl rfl) h₀
    | 1 => exact or_iff_right one_ne_zero

/-- The first step is at the labels of the first colour. -/
theorem isLeastOverStart_secondOfPair : IsLeastOverStart (secondOfPair.{u} q hq e)
    (offNode fun i : ULift.{u} (Fin (n + 1)) => e (q (leftLabel n r i.down))) where
  inputs_eq_empty := rfl
  start_le := by
    refine ⟨Set.empty_subset _, fun (x : Fin 2) hx j hj => ?_⟩
    match x with
    | 0 => exact ⟨j, reaches_jointAction_zero_iff.1 hj, rfl⟩
    | 1 => exact absurd (iff_of_false (fun h => h.elim) fun h =>
        Set.notMem_empty _ (one_mem_inputsOver_secondOfPair.1 h)) hx
  le_of_start_le m h := by
    have key (x : Fin 2) {j : Fin s} (hx : x ∈ inputsOver (secondOfPair.{u} q hq e) m.inputs)
        (hj : Reaches (jointAction (pairJoin.{u} q hq) e) x j) : j ∈ m.punctured :=
      (Set.image_id m.punctured).le (h.2 x (fun e => e.2 hx) j hj)
    refine ⟨fun j hj => key 0 ((mem_inputsOver_secondOfPair 0 _).2 (Or.inl rfl))
      (reaches_jointAction_zero_iff.2 hj), fun (x : Fin 1) hx j hj => ?_⟩
    obtain rfl := Subsingleton.elim x 0
    exact key 1 (one_mem_inputsOver_secondOfPair.2 (by_contra fun h' => hx (iff_of_false
      (fun h => h.elim) h'))) (reaches_jointAction_one_iff.2 hj)

end MainEquivalence

end
