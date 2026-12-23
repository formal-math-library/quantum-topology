import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# One Hecke colour acts and the module gets further labels

Let a Hecke colour act on the module without labels, and let the module get further labels then.
This is the Hecke map followed by a change of labels, and also a change of labels followed by the
action of the colour at some labels of the module.

## Main definitions

* `SatakeTheory.CoarseFunctor.actedModule`: the operation.
* `SatakeTheory.CoarseFunctor.toColourAction`, `SatakeTheory.CoarseFunctor.toHeckeMap`: its two parts.
-/

noncomputable section

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.CoarseFunctor

section Lifts

variable {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- When no colour acts before a part, the start of the part lifts to that of the whole. -/
theorem start_eq_lift (h : ∀ a, o.pre.act a = none) :
    GlobalCut.start ρ = (GlobalCut.start σ).lift o := by
  refine Subtype.ext (GlobalNode.ext (Set.eq_empty_of_forall_notMem fun a ha => ?_).symm
    (Set.image_empty _).symm)
  obtain ⟨-, h' | ⟨x, -, h'⟩⟩ := ha
  · rw [h a] at h'
    exact nomatch h'
  · exact h'

/-- When no colour acts after a part, the end of the part lifts to that of the whole. -/
theorem finish_eq_lift (h : ∀ a, o.post.act a = none) : finish ρ = (finish σ).lift o := by
  refine Subtype.ext (GlobalNode.ext (Set.ext fun a => ⟨fun ha => ⟨ha, ?_⟩, fun ha => ha.1⟩)
    (Set.image_empty _).symm)
  have h₁ : (compAct o.pre (σ.hom.comp o.post) a).isSome :=
    (congrArg (fun f : ρ.src ⟶ ρ.tgt => (f.act a).isSome) (ModuleOperation.fac_hom o)).symm.trans
      ha.1
  refine ((isSome_compAct _ _ a).1 h₁).imp_right fun ⟨b, hb, hb'⟩ =>
    ⟨b, hb, ((isSome_compAct _ _ b).1 hb').resolve_right ?_, o.pre.points.hecke_of_meets hb ha.2⟩
  rintro ⟨c, -, hc⟩
  rw [h c] at hc
  exact nomatch hc

/-- No colour acts before the lift of a cut exactly when none does before the cut. -/
theorem lift_inputs_eq_empty (h : ∀ a, o.pre.act a = none)
    (hs : ∀ x ∈ ModuleOperation.actingInputs σ, ∃ a ∈ ModuleOperation.actingInputs ρ,
      o.pre.points.index a = some x) (c : GlobalCut σ) :
    (c.lift o).1.inputs = ∅ ↔ c.1.inputs = ∅ := by
  refine ⟨fun e => Set.eq_empty_of_forall_notMem fun x hx => ?_,
    fun e => Set.eq_empty_of_forall_notMem ?_⟩
  · obtain ⟨a, ha, hax⟩ := hs x (c.1.inputs_subset hx)
    exact Set.notMem_empty a (e ▸ (⟨ha, Or.inr ⟨x, hax, hx⟩⟩ : a ∈ (c.lift o).1.inputs))
  · rintro a ⟨-, h' | ⟨x, -, h'⟩⟩
    · rw [h a] at h'
      exact nomatch h'
    · exact Set.notMem_empty x (e ▸ h')

end Lifts

/-- A factor of a map of tuples is a part of its operation. -/
def partOfFac {Y Y' Z Z' : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} (p : Y ⟶ Y') (h : Y' ⟶ Z')
    (q : Z' ⟶ Z) (e : p ≫ h ≫ q = f) : mapOperation f ⟶ mapOperation h where
  pre := p
  post := q
  fac := e
  map_root := ModuleOperation.positionsMap_modulePosition q

section Step

variable {n : ℕ}

/-- The one colour that acts, does so at its labels. -/
theorem isStep_of_act {r : ℕ} {Z : HeckeActionOperad.{u + 1}}
    (f : withModule (heckeObject n).points r ⟶ Z) {l : Fin (n + 1) → Fin Z.size}
    (hl : f.act (0 : Fin 1) = some l) :
    IsStep (ρ := mapOperation f) fun i : ULift.{u} (Fin (n + 1)) => l i.down where
  exists_actingInputs := by
    refine ⟨(0 : Fin 1), Set.ext fun a => ⟨fun _ => Subsingleton.elim (α := Fin 1) a 0, ?_⟩,
      fun j => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨(congrArg Option.isSome hl).trans rfl, rfl⟩
    · rintro ⟨l', hl', i, rfl⟩
      obtain rfl := Option.some_injective _ (hl.symm.trans hl')
      exact ⟨ULift.up i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨l, hl, i.down, rfl⟩

variable (n) {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- **One Hecke colour acts on the module without labels**, and the module gets further labels. -/
abbrev actedModule : ModuleOperation.{u + 1} := mapOperation (heckeMap n ≫ relabelModule _ e)

/-- The action of the colour at some labels of the module is a part of it. -/
def toColourAction : actedModule.{u} n e ⟶ mapOperation (colourAction n e) :=
  partOfFac (relabelModule _ Fin.elim0) (colourAction n e) (𝟙 _)
    ((congrArg (relabelModule _ Fin.elim0 ≫ ·) (Category.comp_id _)).trans
      (heckeMap_comp_relabelModule n e).symm)

/-- The Hecke map is a part of it. -/
def toHeckeMap : actedModule.{u} n e ⟶ mapOperation (heckeMap n) :=
  partOfFac (𝟙 _) (heckeMap n) (relabelModule _ e) (Category.id_comp _)

/-- The colour acts in the Hecke map. -/
theorem isStep_heckeMap :
    IsStep (ρ := mapOperation.{u + 1} (heckeMap n)) fun i : ULift.{u} (Fin (n + 1)) => i.down :=
  isStep_of_act (r := 0) (heckeMap n) rfl

/-- The colour acts when the module gets further labels. -/
theorem isStep_actedModule :
    IsStep (ρ := actedModule.{u} n e) fun i : ULift.{u} (Fin (n + 1)) => e i.down :=
  isStep_of_act (r := 0) (heckeMap n ≫ relabelModule _ e)
    (compAct_of_none (heckeMap n) (relabelModule _ e) (a := (0 : Fin 1)) rfl)

/-- The colour acts. -/
theorem mem_actingInputs_actedModule (a) :
    a ∈ ModuleOperation.actingInputs (actedModule.{u} n e) := by
  obtain ⟨b, hb, -⟩ := (isStep_actedModule n e).exists_actingInputs
  exact hb ▸ Subsingleton.elim (α := Fin 1) a b

/-- The lifts of cuts along the map to the Hecke map. -/
theorem lift_toHeckeMap (c : GlobalCut (mapOperation.{u + 1} (heckeMap n))) :
    (c.lift (toHeckeMap n e)).1.inputs = ∅ ↔ c.1.inputs = ∅ :=
  lift_inputs_eq_empty (toHeckeMap n e) (fun _ => rfl)
    (fun x _ => ⟨x, mem_actingInputs_actedModule n e x, rfl⟩) c

/-- The lifts of cuts along the map to the action of the colour. -/
theorem lift_toColourAction (c : GlobalCut (mapOperation.{u + 1} (colourAction n e))) :
    (c.lift (toColourAction n e)).1.inputs = ∅ ↔ c.1.inputs = ∅ :=
  lift_inputs_eq_empty (toColourAction n e) (fun _ => rfl)
    (fun x _ => ⟨x, mem_actingInputs_actedModule n e x, rfl⟩) c

end Step

end SatakeTheory.CoarseFunctor

end
