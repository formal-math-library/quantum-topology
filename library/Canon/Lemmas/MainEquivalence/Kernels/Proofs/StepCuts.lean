import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TwoSteps

/-!
# The bundles of a chain of two steps

A chain of two steps has three bundles.  The first two and the last two, each with the first and the
last one, are all of them, and have one in common.

## Main results

* `SatakeTheory.MainEquivalence.exists_lift_firstStep_or`,
  `SatakeTheory.MainEquivalence.eq_start_of_lift_eq`: the first two bundles.
* `SatakeTheory.MainEquivalence.exists_lift_secondStep_or`,
  `SatakeTheory.MainEquivalence.eq_finish_of_lift_eq`: the last two.
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.LabelledOperator

namespace SatakeTheory.MainEquivalence

variable {m : ℕ} (e : Fin 1 → Fin (m + 1))

/-- Both colours act. -/
theorem mem_actingInputs_twoSteps (a : Fin 2) :
    a ∈ ModuleOperation.actingInputs (twoSteps.{u} e) :=
  ⟨(congrArg Option.isSome ((act_actUpTo.{u + 1} (e 0) 2 a).trans
    (if_pos (Fin.castSucc_lt_last a)))).trans rfl, rfl⟩

/-- A cut below the second colour is below the first. -/
theorem zero_mem_of_one_mem (D : GlobalCut (twoSteps.{u} e)) (h : (1 : Fin 2) ∈ D.1.inputs) :
    (0 : Fin 2) ∈ D.1.inputs := by
  have h₀ : (1 : Fin 2).castSucc < place (2 : Fin 3) 0 := by decide
  refine D.1.mem_of_before (0 : Fin 2) (1 : Fin 2) ⟨mem_actingInputs_twoSteps e 0,
    mem_actingInputs_twoSteps e 1, Or.inl ⟨(isSome_act_stepOperation (e 0) (place (2 : Fin 3))
      (0 : Fin 2)).2 (by decide), (isSome_act_stepOperation (e 0) (place (2 : Fin 3))
      (1 : Fin 2)).2 (by decide), ?_⟩⟩ h
  exact ⟨h₀, by decide⟩

/-- The colours before a cut of the first step. -/
theorem mem_lift_firstStep (d : GlobalCut (keptStep.{u} e)) (a : Fin 2) :
    a ∈ (d.lift (firstStep e)).1.inputs ↔ a ∈ d.1.inputs := by
  refine (and_iff_right (mem_actingInputs_twoSteps e a)).trans ⟨?_, fun h => Or.inr ⟨a, rfl, h⟩⟩
  rintro (h | ⟨b, hb, h⟩)
  · exact nomatch h
  · exact Option.some_injective _ hb ▸ h

/-- The place of a colour between the remaining ones. -/
theorem index_dropPlace {i : Fin 3} {a : Fin 2}
    (h : i.succAbove 0 ≤ a.castSucc ∧ a.castSucc < i.succAbove 1) :
    (dropPlace.{u} e i).points.index a = some (0 : Fin 1) :=
  interval_eq_some.2 h

/-- The colours before a cut of the joined step. -/
theorem mem_lift_joinedStep (d : GlobalCut (mapOperation.{u + 1} (colourAction 0 e))) (a : Fin 2) :
    a ∈ (d.lift (joinedStep e)).1.inputs ↔ (0 : Fin 1) ∈ d.1.inputs := by
  have hi : (dropPlace.{u + 1} e 1).points.index a = some (0 : Fin 1) :=
    index_dropPlace e (by fin_cases a <;> decide)
  refine (and_iff_right (mem_actingInputs_twoSteps e a)).trans ⟨?_, fun h => Or.inr ⟨_, hi, h⟩⟩
  rintro (h | ⟨b, hb, h⟩)
  · exact absurd h (not_isSome_act _ hi)
  · exact Option.some_injective _ (hb.symm.trans hi) ▸ h

/-- The colours before a cut of the second step. -/
theorem mem_lift_secondStep (d : GlobalCut (mapOperation.{u + 1} (colourAction 0 e))) (a : Fin 2) :
    a ∈ (d.lift (secondStep e)).1.inputs ↔ a = 0 ∨ (0 : Fin 1) ∈ d.1.inputs := by
  refine (and_iff_right (mem_actingInputs_twoSteps e a)).trans ?_
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · exact iff_of_true (Or.inl ((isSome_act_stepOperation _ _ (0 : Fin 2)).2 (by decide)))
      (Or.inl rfl)
  · have hi : (dropPlace.{u + 1} e 0).points.index (1 : Fin 2) = some (0 : Fin 1) :=
      index_dropPlace e (by decide)
    refine ⟨?_, fun h => Or.inr ⟨_, hi, h.resolve_left (by decide)⟩⟩
    rintro (h | ⟨b, hb, h⟩)
    · exact absurd h (not_isSome_act _ hi)
    · exact Or.inr (Option.some_injective _ (hb.symm.trans hi) ▸ h)

/-- Cuts of the action of one colour with the same colours agree. -/
theorem cut_ext_colourAction {d d' : GlobalCut (mapOperation.{u + 1} (colourAction 0 e))}
    (h : (0 : Fin 1) ∈ d.1.inputs ↔ (0 : Fin 1) ∈ d'.1.inputs) : d = d' :=
  Subtype.ext (GlobalNode.ext (Set.ext fun (a : Fin 1) => by
    obtain rfl := Subsingleton.elim 0 a
    exact h) (d.2.trans d'.2.symm))

/-- Cuts of two steps with the same colours agree. -/
theorem cut_ext_twoSteps {D D' : GlobalCut (twoSteps.{u} e)}
    (h₀ : (0 : Fin 2) ∈ D.1.inputs ↔ (0 : Fin 2) ∈ D'.1.inputs)
    (h₁ : (1 : Fin 2) ∈ D.1.inputs ↔ (1 : Fin 2) ∈ D'.1.inputs) : D = D' :=
  Subtype.ext (GlobalNode.ext (Set.ext fun (a : Fin 2) => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    exacts [h₀, h₁]) (D.2.trans D'.2.symm))

/-- Different cuts of the first step are different in the two steps. -/
theorem lift_firstStep_injective : Function.Injective (GlobalCut.lift (firstStep.{u} e)) :=
  fun d d' h => Subtype.ext (GlobalNode.ext (Set.ext fun (a : Fin 2) =>
    (mem_lift_firstStep e d a).symm.trans ((Set.ext_iff.1 (congrArg (fun D : GlobalCut _ =>
      D.1.inputs) h) a).trans (mem_lift_firstStep e d' a))) (d.2.trans d'.2.symm))

/-- Different cuts of the joined step are different in the two steps. -/
theorem lift_joinedStep_injective : Function.Injective (GlobalCut.lift (joinedStep.{u} e)) :=
  fun d d' h => cut_ext_colourAction e ((mem_lift_joinedStep e d 0).symm.trans
    ((Set.ext_iff.1 (congrArg (fun D : GlobalCut _ => D.1.inputs) h) _).trans
      (mem_lift_joinedStep e d' 0)))

/-- Different cuts of the second step are different in the two steps. -/
theorem lift_secondStep_injective : Function.Injective (GlobalCut.lift (secondStep.{u} e)) :=
  fun d d' h => cut_ext_colourAction e (by
    have h' := (mem_lift_secondStep e d 1).symm.trans ((Set.ext_iff.1 (congrArg
      (fun D : GlobalCut _ => D.1.inputs) h) _).trans (mem_lift_secondStep e d' 1))
    simpa using h')

/-- The first colour acts in the kept step, the second one does not. -/
theorem mem_actingInputs_keptStep (a : Fin 2) :
    a ∈ ModuleOperation.actingInputs (keptStep.{u} e) ↔ a = 0 := by
  refine (and_iff_left rfl).trans
    ((isSome_act_stepOperation (e 0) (Fin.succAboveOrderEmb 0) a).trans ?_)
  fin_cases a <;> decide

/-- The one colour acts. -/
theorem mem_actingInputs_colourAction :
    (0 : Fin 1) ∈ ModuleOperation.actingInputs (mapOperation.{u + 1} (colourAction 0 e)) := by
  obtain ⟨a, ha, -⟩ := (isStep_colourAction.{u} e).exists_actingInputs
  exact ha ▸ Subsingleton.elim (α := Fin 1) 0 a

/-- The first two bundles and the first and the last one are all bundles. -/
theorem exists_lift_firstStep_or (D : GlobalCut (twoSteps.{u} e)) :
    (∃ d, D = GlobalCut.lift (firstStep e) d) ∨ ∃ d, D = GlobalCut.lift (joinedStep e) d := by
  by_cases h₁ : (1 : Fin 2) ∈ D.1.inputs
  · refine Or.inr ⟨finish _, cut_ext_twoSteps e ?_ ?_⟩
    · exact iff_of_true (zero_mem_of_one_mem e D h₁)
        ((mem_lift_joinedStep e _ 0).2 (mem_actingInputs_colourAction e))
    · exact iff_of_true h₁ ((mem_lift_joinedStep e _ 1).2 (mem_actingInputs_colourAction e))
  · have h (d : GlobalCut (keptStep.{u} e)) : (1 : Fin 2) ∉ d.1.inputs := fun h =>
      absurd ((mem_actingInputs_keptStep e 1).1 (d.1.inputs_subset h)) (by decide)
    by_cases h₀ : (0 : Fin 2) ∈ D.1.inputs
    · refine Or.inl ⟨finish _, cut_ext_twoSteps e (iff_of_true h₀ ((mem_lift_firstStep e _ 0).2
        ((mem_actingInputs_keptStep e 0).2 rfl))) (iff_of_false h₁ fun h' => h _
          ((mem_lift_firstStep e _ 1).1 h'))⟩
    · exact Or.inl ⟨GlobalCut.start _, cut_ext_twoSteps e (iff_of_false h₀ fun h' =>
        ((mem_lift_firstStep e _ 0).1 h').elim) (iff_of_false h₁ fun h' => h _
          ((mem_lift_firstStep e _ 1).1 h'))⟩

/-- The last two bundles and the first and the last one are all bundles. -/
theorem exists_lift_secondStep_or (D : GlobalCut (twoSteps.{u} e)) :
    (∃ d, D = GlobalCut.lift (secondStep e) d) ∨ ∃ d, D = GlobalCut.lift (joinedStep e) d := by
  by_cases h₀ : (0 : Fin 2) ∈ D.1.inputs
  · refine Or.inl ?_
    have h' (d) : (0 : Fin 2) ∈ (GlobalCut.lift (secondStep.{u} e) d).1.inputs :=
      (mem_lift_secondStep e d 0).2 (Or.inl rfl)
    by_cases h₁ : (1 : Fin 2) ∈ D.1.inputs
    · exact ⟨finish _, cut_ext_twoSteps e (iff_of_true h₀ (h' _)) (iff_of_true h₁
        ((mem_lift_secondStep e _ 1).2 (Or.inr (mem_actingInputs_colourAction e))))⟩
    · exact ⟨GlobalCut.start _, cut_ext_twoSteps e (iff_of_true h₀ (h' _)) (iff_of_false h₁
        fun h => ((mem_lift_secondStep e _ 1).1 h).elim (by decide) fun h => h.elim)⟩
  · exact Or.inr ⟨GlobalCut.start _, cut_ext_twoSteps e (iff_of_false h₀ fun h =>
      ((mem_lift_joinedStep e _ 0).1 h).elim) (iff_of_false
        (fun h => h₀ (zero_mem_of_one_mem e D h))
          fun h => ((mem_lift_joinedStep e _ 1).1 h).elim)⟩

/-- The first two bundles and the first and the last one have the first one in common. -/
theorem eq_start_of_lift_eq {d : GlobalCut (keptStep.{u} e)}
    {d' : GlobalCut (mapOperation.{u + 1} (colourAction 0 e))}
    (h : d.lift (firstStep e) = d'.lift (joinedStep e)) : d = GlobalCut.start _ := by
  have h' (a : Fin 2) : a ∈ d.1.inputs ↔ (0 : Fin 1) ∈ d'.1.inputs :=
    (mem_lift_firstStep e d a).symm.trans ((Set.ext_iff.1 (congrArg (fun D : GlobalCut _ =>
      D.1.inputs) h) a).trans (mem_lift_joinedStep e d' a))
  refine eq_start_of_inputs_eq_empty d (Set.eq_empty_of_forall_notMem fun (a : Fin 2) ha => ?_)
  exact absurd ((mem_actingInputs_keptStep e 1).1 (d.1.inputs_subset ((h' 1).2 ((h' a).1 ha))))
    (by decide)

/-- The last two bundles and the first and the last one have the last one in common. -/
theorem eq_finish_of_lift_eq {d d' : GlobalCut (mapOperation.{u + 1} (colourAction 0 e))}
    (h : d.lift (secondStep e) = d'.lift (joinedStep e)) : d = finish _ := by
  have h' (a : Fin 2) : a = 0 ∨ (0 : Fin 1) ∈ d.1.inputs ↔ (0 : Fin 1) ∈ d'.1.inputs :=
    (mem_lift_secondStep e d a).symm.trans ((Set.ext_iff.1 (congrArg (fun D : GlobalCut _ =>
      D.1.inputs) h) a).trans (mem_lift_joinedStep e d' a))
  exact cut_ext_colourAction e (iff_of_true (((h' 1).2 ((h' 0).1 (Or.inl rfl))).resolve_left
    (by decide)) (mem_actingInputs_colourAction e))

end SatakeTheory.MainEquivalence

end
