import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour

/-!
# Steps that act at a label of a module

Steps with one label act in turn on a module at one of its labels.  An increasing sequence of places
between them divides them: those before the first place act, those between two places are convolved
and those after the last place are forgotten.  Such operations compose as the sequences do.

## Main definitions and results

* `SatakeTheory.LabelledOperator.stepMap j α`: the operation of a sequence `α` of places.
* `SatakeTheory.LabelledOperator.stepMap_comp`: composition.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.LabelledOperator

variable {k l m n : ℕ}

section Interval

variable (α : Fin (k + 1) ↪o Fin (n + 1)) (β : Fin (l + 1) ↪o Fin (k + 1))

open Classical in
/-- The interval between two places in which a step lies. -/
def interval (a : Fin n) : Option (Fin k) :=
  if h : ∃ b : Fin k, α b.castSucc ≤ a.castSucc ∧ a.castSucc < α b.succ then some h.choose else none

variable {α β} {a : Fin n} {b : Fin k}

theorem interval_eq_some :
    interval α a = some b ↔ α b.castSucc ≤ a.castSucc ∧ a.castSucc < α b.succ := by
  have key {b b' : Fin k} (h : α b.castSucc ≤ a.castSucc) (h' : a.castSucc < α b'.succ) :
      b ≤ b' := by
    have := α.lt_iff_lt.1 (h.trans_lt h')
    simpa [Fin.castSucc_lt_succ_iff] using this
  rw [interval]
  split_ifs with h
  · refine ⟨fun e => Option.some_injective _ e ▸ h.choose_spec, fun e => congrArg some ?_⟩
    exact (key h.choose_spec.1 e.2).antisymm (key e.1 h.choose_spec.2)
  · exact iff_of_false (fun e => nomatch e) fun e => h ⟨b, e⟩

/-- Steps in different intervals are in the order of these. -/
theorem lt_of_interval_lt {a' : Fin n} {b' : Fin k} (h : interval α a = some b)
    (h' : interval α a' = some b') (hlt : b < b') : a < a' := by
  rw [interval_eq_some] at h h'
  exact Fin.castSucc_lt_castSucc_iff.1
    (h.2.trans_le ((α.monotone (Fin.succ_le_castSucc_iff.2 hlt)).trans h'.1))

/-- A step between the first and the last place lies in an interval. -/
theorem exists_interval (h : α 0 ≤ a.castSucc) (h' : a.castSucc < α (Fin.last k)) :
    ∃ b, interval α a = some b := by
  simp only [interval_eq_some]
  by_contra hn
  push Not at hn
  have (b : Fin (k + 1)) : α b ≤ a.castSucc := b.induction h fun b hb => hn b hb
  exact (this _).not_gt h'

/-- Intervals between places among places. -/
theorem interval_trans (a : Fin n) :
    interval (β.trans α) a = (interval α a).bind (interval β) := by
  refine Option.ext fun c => ?_
  simp only [Option.bind_eq_some_iff, interval_eq_some]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨b, ⟨h, h'⟩, g, g'⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := exists_interval (α := α) (a := a)
      ((α.monotone (Fin.zero_le _)).trans h) (h'.trans_le (α.monotone (Fin.le_last _)))
    rw [interval_eq_some] at hb
    refine ⟨b, hb, ?_, ?_⟩
    · exact Fin.castSucc_lt_succ_iff.1 (α.lt_iff_lt.1 (h.trans_lt hb.2))
    · exact α.lt_iff_lt.1 (hb.1.trans_lt h')
  · exact ⟨(α.monotone g).trans h, h'.trans_le (α.monotone (Fin.castSucc_lt_iff_succ_le.1 g'))⟩

end Interval

/-- Each interval between places has a step. -/
theorem exists_interval_eq (α : Fin (k + 1) ↪o Fin (n + 1)) (b : Fin k) :
    ∃ a, interval α a = some b := by
  have h : α b.castSucc < α b.succ := α.lt_iff_lt.2 b.castSucc_lt_succ
  exact ⟨(α b.castSucc).castPred (h.trans_le (Fin.le_last _)).ne, by simp [interval_eq_some]⟩

open FactorisationOperad in
/-- The colours beside the module: those between two places are convolved. -/
def stepColours (α : Fin (k + 1) ↪o Fin (n + 1)) : steps.{w} n ⟶ steps k where
  index := (interval α : Fin n → Option (Fin k))
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨(exists_interval_eq α b).choose, (exists_interval_eq α b).choose_spec, j, rfl, rfl⟩
  before (b : Fin k) _ (a a' : Fin n) := interval α a = some b ∧ interval α a' = some b ∧ a < a'
  before_congr _ _ _ _ := rfl
  meets_of_before _ j _ _ h := ⟨⟨rfl, h.1, j, trivial⟩, rfl, h.2.1, j, trivial⟩
  acyclic (a : Fin n) h := by
    suffices ∀ x y : Fin n, Relation.TransGen (fun a a' : Fin n => ∃ (b : Fin k) (_ : Fin 1),
        interval α a = some b ∧ interval α a' = some b ∧ a < a') x y → x < y from
      lt_irrefl a (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, -, -, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, -, -, h⟩ := h; exact ih.trans h
  before_trans _ _ (_ _ _ : Fin n) h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total (b : Fin k) _ (a a' : Fin n) h h' hne :=
    (lt_or_gt_of_ne hne).imp (fun hlt => ⟨h.2.choose, h'.2.choose, hlt⟩)
      fun hlt => ⟨h'.2.choose, h.2.choose, hlt⟩

/-- Steps alone between two places that follow each other are selected. -/
theorem stepColours_eq_selectSteps {α : Fin (k + 1) ↪o Fin (n + 1)} (g : Fin k ↪ Fin n)
    (h : ∀ b, α b.castSucc = (g b).castSucc) (h' : ∀ b, α b.succ = (g b).succ) :
    stepColours.{w} α = selectSteps g := by
  have hi (a : Fin n) : interval α a = (selectSteps.{w} g).index a := Option.ext fun b => by
    refine interval_eq_some.trans (Iff.trans ?_ (index_selectSteps g).symm)
    rw [h, h', Fin.castSucc_le_castSucc_iff, Fin.castSucc_lt_succ_iff]
    exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.ge⟩⟩
  refine factorisation_hom_ext (funext hi) (fun _ _ _ _ _ => rfl) fun b _ a a' _ _ hlt => ?_
  obtain ⟨ha, ha', hlt⟩ := hlt
  have := (index_selectSteps g).1 ((hi a).symm.trans ha)
  have := (index_selectSteps g).1 ((hi a').symm.trans ha')
  simp_all

/-- Steps all of which lie between places are convolved. -/
theorem stepColours_eq_stepsMap {α : Fin (k + 1) ↪o Fin (n + 1)} {f : Fin n →o Fin k}
    (hf : Function.Surjective f)
    (h : ∀ a, α (f a).castSucc ≤ a.castSucc ∧ a.castSucc < α (f a).succ) :
    stepColours.{w} α = UnitAssociative.stepsMap f hf := by
  have hi (a : Fin n) : interval α a = some (f a) := interval_eq_some.2 (h a)
  refine factorisation_hom_ext (funext hi) (fun _ _ _ _ _ => rfl) fun b _ a a' _ _ hlt => ?_
  obtain ⟨ha, ha', hlt⟩ := hlt
  exact ⟨Option.some_injective _ ((hi a).symm.trans ha),
    Option.some_injective _ ((hi a').symm.trans ha'), hlt⟩

/-- Without its first place the first step is forgotten. -/
theorem stepColours_zero (n : ℕ) :
    stepColours.{w} (Fin.succAboveOrderEmb (0 : Fin (n + 1 + 1))) = lastSteps n :=
  stepColours_eq_selectSteps _ (fun b => by simp) fun b => by simp

/-- Without its last place the last step is forgotten. -/
theorem stepColours_last (n : ℕ) :
    stepColours.{w} (Fin.succAboveOrderEmb (Fin.last (n + 1))) = firstSteps n :=
  stepColours_eq_selectSteps _ (fun b => by simp) fun b => by simp

/-- Without the place between them two steps are convolved. -/
theorem stepColours_convolve :
    stepColours.{w} (Fin.succAboveOrderEmb (1 : Fin 3)) = convolveSteps 1 :=
  stepColours_eq_stepsMap _ (by decide)

/-- Without their second place the first two of three steps are convolved. -/
theorem stepColours_joinFirst : stepColours.{w} (Fin.succAboveOrderEmb (1 : Fin 4)) =
    UnitAssociative.stepsMap UnitAssociative.joinFirst UnitAssociative.surjective_joinFirst :=
  stepColours_eq_stepsMap _ (by decide)

/-- Without their third place the last two of three steps are convolved. -/
theorem stepColours_joinLast : stepColours.{w} (Fin.succAboveOrderEmb (2 : Fin 4)) =
    UnitAssociative.stepsMap UnitAssociative.joinLast UnitAssociative.surjective_joinLast :=
  stepColours_eq_stepsMap _ (by decide)

/-- The colours compose as the places do. -/
theorem stepColours_comp (α : Fin (k + 1) ↪o Fin (n + 1)) (β : Fin (l + 1) ↪o Fin (k + 1)) :
    stepColours.{w} α ≫ stepColours β = stepColours (β.trans α) := by
  refine factorisation_hom_ext (funext fun a => (interval_trans a).symm)
    (fun a c h h' i => Subsingleton.elim (α := Fin 1) _ _) fun c j a a' ha ha' hlt => ?_
  change Fin n at a a'
  refine ⟨ha.2.choose, ha'.2.choose, ?_⟩
  obtain ⟨-, -, ⟨b, -, i, -, -, -, h⟩ | ⟨b, b', hb, hb', h⟩⟩ := hlt
  · exact h.2.2
  · exact lt_of_interval_lt hb hb' h.2.2

section Action

variable (j : Fin (m + 1))

/-- The steps before the first place act at the label `j` of the module. -/
def stepOperation (α : Fin (k + 1) ↪o Fin (n + 1)) :
    (⟨steps n, MarkedFin.of 0, m + 1⟩ : HeckeActionOperad.{w}) ⟶
      ⟨steps k, MarkedFin.of 0, m + 1⟩ where
  points := stepColours α
  scalars := fun i => Fin.elim0 i
  act (a : Fin n) := if a.castSucc < α 0 then some fun _ => j else none
  index_of_act (a : Fin n) h := by
    refine Option.eq_none_iff_forall_ne_some.2 fun b hb => ?_
    have hb : interval α a = some b := hb
    have h : a.castSucc < α 0 := by simpa using h
    exact ((α.monotone (Fin.zero_le _)).trans (interval_eq_some.1 hb).1).not_gt h
  cluster_of_act _ _ _ _ := trivial
  label := id
  before (a a' : Fin n) := a'.castSucc < α 0 ∧ a < a'
  acting_of_before (a a' : Fin n) h := by
    have := (Fin.castSucc_lt_castSucc_iff.2 h.2).trans h.1
    simp [HeckeActionOperad.IsActingHecke, h.1, this, FactorisationColour.whole]
  before_irrefl (_ : Fin n) h := lt_irrefl _ h.2
  before_trans (_ _ _ : Fin n) h h' := ⟨h'.1, h.2.trans h'.2⟩
  before_total (a a' : Fin n) h h' hne := by
    have h : a.castSucc < α 0 := by simpa using h.1
    have h' : a'.castSucc < α 0 := by simpa using h'.1
    exact (lt_or_gt_of_ne hne).imp (fun hlt => ⟨h', hlt⟩) fun hlt => ⟨h, hlt⟩

/-- The steps before the first place act. -/
theorem isSome_act_stepOperation (α : Fin (k + 1) ↪o Fin (n + 1)) (a : Fin n) :
    (HeckeActionOperad.Hom.act (stepOperation.{w} j α) a).isSome ↔ a.castSucc < α 0 := by
  simp [stepOperation]

/-- What acts composes as the places do. -/
theorem stepOperation_comp (α : Fin (k + 1) ↪o Fin (n + 1)) (β : Fin (l + 1) ↪o Fin (k + 1)) :
    stepOperation.{w} j α ≫ stepOperation j β = stepOperation j (β.trans α) := by
  refine action_hom_ext (stepColours_comp α β) (funext fun i => Fin.elim0 i) (fun a => ?_) rfl
    fun a a' ha ha' hlt => ?_
  · change Fin n at a
    change HeckeActionOperad.compAct (stepOperation.{w} j α) (stepOperation j β) a =
      if a.castSucc < α (β 0) then some fun _ => j else none
    rcases h : interval α a with _ | b
    · have e : a.castSucc < α 0 ↔ a.castSucc < α (β 0) := by
        refine ⟨fun h => h.trans_le (α.monotone (Fin.zero_le _)), fun h' => ?_⟩
        by_contra hn
        obtain ⟨b, hb⟩ := exists_interval (le_of_not_gt hn)
          (h'.trans_le (α.monotone (Fin.le_last _)))
        exact nomatch h.symm.trans hb
      rw [HeckeActionOperad.compAct_of_none _ _ h, ← if_congr e rfl rfl]
      exact apply_ite (Option.map _) _ _ _
    · have e : b.castSucc < β 0 ↔ a.castSucc < α (β 0) := by
        rw [interval_eq_some] at h
        exact ⟨fun h' => h.2.trans_le (α.monotone (Fin.castSucc_lt_iff_succ_le.1 h')),
          fun h' => α.lt_iff_lt.1 (h.1.trans_lt h')⟩
      rw [HeckeActionOperad.compAct_of_index _ _ h, ← if_congr e rfl rfl]
      exact apply_ite (Option.map _) _ _ _
  · change Fin n at a a'
    refine ⟨(isSome_act_stepOperation j (β.trans α) a').1 ha'.1, ?_⟩
    obtain ⟨-, -, ⟨-, -, h⟩ | ⟨h, h'⟩ | ⟨b, b', hb, hb', h | ⟨-, _, h⟩⟩⟩ := hlt
    · exact h.2
    · rw [isSome_act_stepOperation] at h h'
      exact Fin.castSucc_lt_castSucc_iff.1 (h.trans_le (le_of_not_gt h'))
    · exact lt_of_interval_lt hb hb' h.2
    · exact h.2.2

/-- **Steps act at the label `j`** of a module: those before the first place act, those between two
places are convolved and those after the last place are forgotten. -/
def stepMap (α : Fin (k + 1) ↪o Fin (n + 1)) : labelled.{w} (steps n) m ⟶ labelled (steps k) m :=
  { operator := stepOperation j α
    label := id
    surjective := Function.surjective_id
    comm := fun _ => rfl : Hom (labelled (steps n) m) (labelled (steps k) m) }

/-- **Composition** of the actions of steps. -/
@[reassoc (attr := simp)]
theorem stepMap_comp (α : Fin (k + 1) ↪o Fin (n + 1)) (β : Fin (l + 1) ↪o Fin (k + 1)) :
    stepMap.{w} j α ≫ stepMap j β = stepMap j (β.trans α) :=
  Hom.ext (X := labelled (steps n) m) (Y := labelled (steps l) m) (stepOperation_comp j α β) rfl

/-- A place. -/
abbrev place (i : Fin (n + 1)) : Fin (0 + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => i) (Subsingleton.strictMono (α := Fin 1) _)

/-- The steps before a place act, the others are forgotten. -/
def actUpTo (i : Fin (n + 1)) :
    labelled.{w} (steps n) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m :=
  stepMap j (place i) ≫ toModuleAlone (labelled (steps 0) m)

/-- What acts after an action of steps. -/
@[reassoc (attr := simp)]
theorem stepMap_comp_actUpTo (α : Fin (k + 1) ↪o Fin (n + 1)) (i : Fin (k + 1)) :
    stepMap.{w} j α ≫ actUpTo j i = actUpTo j (α i) :=
  stepMap_comp_assoc j α (place i) _

/-- The steps before the place act at the label. -/
theorem act_actUpTo (i : Fin (n + 1)) (a : Fin n) :
    HeckeActionOperad.Hom.act (operation (actUpTo.{w} j i)) a =
      if a.castSucc < i then some fun _ => j else none := by
  have h : interval (place i) a = none := by
    rcases h : interval (place i) a with _ | b
    · rfl
    · exact b.elim0
  exact (HeckeActionOperad.compAct_of_none (stepOperation.{w} j (place i)) _ h).trans
    (apply_ite (Option.map _) _ _ _)

/-- At the first place nothing acts. -/
theorem actUpTo_zero : actUpTo.{w} j (0 : Fin (n + 1)) = toModuleAlone (labelled (steps n) m) :=
  have h (a : Fin n) : HeckeActionOperad.Hom.act (operation (actUpTo.{w} j (0 : Fin (n + 1)))) a =
      none := (act_actUpTo j 0 a).trans (if_neg (Fin.not_lt_zero _))
  Hom.ext (X := labelled (steps n) m) (Y := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
    (hom_moduleObject_ext rfl h rfl fun a _ ha => nomatch (h a ▸ ha : (none : Option _).isSome)) rfl

end Action

end SatakeTheory.LabelledOperator
