import Canon.LanglandsStatement.SatakeFunctor.ChainNode
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PlacedSteps
import Canon.Lemmas.SatakeTheory.Existence.StepTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Nodes of placed steps as nodes of all steps

A node over an operation between placed steps has made some of its inputs.  Together with all steps
before the place of the operation these make a node over the join of all steps.  The nodes of a part
of an operation give the same nodes as their lifts to the whole.

## Main definitions and results

* `SatakeTheory.StepReading`: a reading of the nodes over an operation between steps.
* `SatakeTheory.PlacedSteps.reading`: the reading of the nodes over an operation of placed steps.
* `SatakeTheory.PlacedSteps.node_lift`: lifts to the whole operation give the same nodes.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad FactorisationOperation
open LanglandsTheory.UnitAssociative (steps stepsMap)

namespace SatakeTheory

/-- An operation between tuples of steps. -/
abbrev stepsOperation {p q : ℕ} (f : steps.{w} p ⟶ steps q) (r : Fin q) :
    FactorisationOperation.{w} :=
  ⟨steps p, steps q, f, r⟩

/-- The join of all steps. -/
abbrev joinedSteps (n : ℕ) : FactorisationOperation.{w} :=
  stepsOperation (convolveSteps n) 0

/-- A reading of the nodes over an operation between steps as nodes over the join of steps. -/
structure StepReading (n : ℕ) {p q : ℕ} (f : steps.{w} p ⟶ steps q) (r : Fin q) where
  /-- The inputs of the node read. -/
  inputs : ChainNode (stepsOperation f r) → Set (Fin (n + 1))
  mem_of_lt : ∀ m a b, a < b → b ∈ inputs m → a ∈ inputs m
  mem_punctured : ∀ m m', m ≤ m' → ∀ a, ¬ (a ∈ inputs m ↔ a ∈ inputs m') →
    ∀ j, Near (stepsOperation f r) m'.support j → j ∈ m'.punctured

namespace StepReading

variable {n p q : ℕ} {f : steps.{w} p ⟶ steps q} {r : Fin q} (R : StepReading n f r)

/-- The node read. -/
def node (m : ChainNode (stepsOperation f r)) : ChainNode (joinedSteps.{w} n) where
  support := m.support
  punctured := m.punctured
  inputs := R.inputs m
  isHecke := rfl
  punctured_subset := m.punctured_subset
  inputs_subset _ _ := ⟨rfl, rfl⟩
  mem_of_precedes a b h := R.mem_of_lt m a b (by
    obtain ⟨j, hj⟩ := h
    exact hj.2.2)

theorem node_mono {m m' : ChainNode (stepsOperation f r)} (h : m ≤ m') : R.node m ≤ R.node m' :=
  ⟨h.1, h.2.1, fun a ha j _ => R.mem_punctured m m' h a ha j⟩

end StepReading

namespace PlacedSteps

variable {n : ℕ}

/-- Operations between placed steps. -/
abbrev PlacedOperation (n : ℕ) : Type w :=
  Operation (toOperad.{w} n ⋙ FactorisationOperad.toFinPtd)

/-- The operation between steps. -/
abbrev toSteps (n : ℕ) : PlacedOperation.{w} n ⥤ FactorisationOperation.{w} :=
  Operation.along (toOperad n) FactorisationOperad.toFinPtd

/-- **The nodes over an operation between placed steps** have made all steps before their place. -/
def reading (o : PlacedOperation.{w} (n + 1)) : StepReading.{w} n o.hom.1 o.root where
  inputs m := {b | b.castSucc < o.tgt.place (Fin.castSucc o.root) ∨
    ∃ a ∈ m.inputs, b.castSucc < o.src.place (Fin.succ a)}
  mem_of_lt m a b h := Or.imp (Fin.castSucc_lt_castSucc_iff.2 h).trans
    fun ⟨c, hc, hb⟩ => ⟨c, hc, (Fin.castSucc_lt_castSucc_iff.2 h).trans hb⟩
  mem_punctured m m' h b hb j hj := by
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ m.inputs ↔ a ∈ m'.inputs) := by
      by_contra hne
      push Not at hne
      exact hb (or_congr_right (exists_congr fun a => and_congr_left' (hne a)))
    refine h.2.2 a ha j ?_ hj
    have ha' : a ∈ heckeInputs (stepsOperation o.hom.1 o.root) := by
      by_cases h₁ : a ∈ m.inputs
      · exact m.inputs_subset h₁
      · exact m'.inputs_subset (by tauto)
    exact ⟨ha'.2, 0, Subsingleton.elim (α := Fin 1) _ _⟩

/-- **Lifts of nodes** of a part to the whole operation give the same nodes. -/
theorem node_lift {o o' : PlacedOperation.{w} (n + 1)} (g : o ⟶ o')
    (m : ChainNode ((toSteps (n + 1)).obj o')) :
    (reading o).node (m.lift ((toSteps (n + 1)).map g)) = (reading o').node m := by
  have h₁ (s : Set (Fin 1)) (f : Fin 1 → Fin 1) : f '' s = s := by
    obtain rfl : f = id := funext fun _ => Subsingleton.elim _ _
    exact Set.image_id s
  refine ChainNode.ext (h₁ _ _) (h₁ _ _) (Set.ext fun (b : Fin (n + 1)) => ?_)
  let F := (toSteps (n + 1)).map g
  let r : Fin o.tgt.size := o.root
  let r' : Fin o'.tgt.size := o'.root
  have hr : o.tgt.place r.castSucc ≤ o'.tgt.place r'.castSucc ∧
      o'.tgt.place r'.succ ≤ o.tgt.place r.succ := (g.post.2.index_iff _ _).1 g.map_root
  have hb (a : Fin o.src.size) : a ∈ inputsBelow F ↔
      o'.tgt.place r'.castSucc ≤ o.src.place a.castSucc ∧
        o.src.place a.succ ≤ o'.tgt.place r'.succ := by
    rw [← (g.pre ≫ o'.hom).2.index_iff a r']
    constructor
    · rintro ⟨-, a', -, h, h'⟩
      exact comp_eq_some (f := g.pre.1.index) (g := o'.hom.1.index) h h'
    · intro h
      obtain ⟨a', h, h'⟩ := exists_of_comp_eq_some (f := g.pre.1.index) (g := o'.hom.1.index) h
      exact ⟨rfl, a', trivial, h, h'⟩
  have hp (a a' : Fin o.src.size) :
      FactorisationOperation.Precedes ((toSteps (n + 1)).obj o) a a' ↔
        o.hom.1.index a = some r ∧ o.hom.1.index a' = some r ∧ a < a' :=
    ⟨fun ⟨j, h⟩ => (o.hom.2.before_iff r j a a').1 h,
      fun h => ⟨0, (o.hom.2.before_iff r 0 a a').2 h⟩⟩
  have : IsTrans _ (FactorisationOperation.Precedes ((toSteps (n + 1)).obj o)) :=
    ⟨fun a a' a'' h h' => (hp _ _).2 ⟨((hp _ _).1 h).1, ((hp _ _).1 h').2.1,
      ((hp _ _).1 h).2.2.trans ((hp _ _).1 h').2.2⟩⟩
  have hT {a a' : Fin o.src.size} (h : Relation.TransGen
      (FactorisationOperation.Precedes ((toSteps (n + 1)).obj o)) a a') :
      o.hom.1.index a = some r ∧ o.hom.1.index a' = some r ∧ a < a' :=
    (hp a a').1 (Relation.transGen_eq_self
      (r := FactorisationOperation.Precedes ((toSteps (n + 1)).obj o)) ▸ h)
  obtain ⟨i, hi⟩ := (g.pre ≫ o'.hom).2.mem_range r'.castSucc
  constructor
  · rintro (h | ⟨a, ⟨-, a', ha', hf, -⟩ | ⟨ha, a', ha', haa⟩, h⟩)
    · exact Or.inl (h.trans_le hr.1)
    · exact Or.inr ⟨a', ha', h.trans_le ((g.pre.2.index_iff a a').1 hf).2⟩
    · have h₂ := (hb a').1 ha'
      have h₃ := (hT haa).2.2
      refine Or.inl (h.trans_le (not_lt.1 fun h₄ => ha ((hb a).2 ⟨?_, ?_⟩)))
      · rw [← hi] at h₄ ⊢
        exact o.src.place.monotone (Fin.le_castSucc_iff.2 (o.src.place.lt_iff_lt.1 h₄))
      · exact (o.src.place.monotone (Fin.succ_le_castSucc_iff.2 h₃)).trans
          ((o.src.place.monotone (Fin.castSucc_lt_succ (i := a')).le).trans h₂.2)
  · rintro (h | ⟨a', ha', h⟩)
    · by_cases h₀ : b.castSucc < o.tgt.place r.castSucc
      · exact Or.inl h₀
      · obtain ⟨i₀, hi₀⟩ := o.hom.2.mem_range r.castSucc
        obtain ⟨i₁, hi₁⟩ := (g.pre ≫ o'.hom).2.mem_range r'.succ
        have h₁ : i₀ < i := o.src.place.lt_iff_lt.1 (by
          rw [hi, hi₀]
          exact (not_lt.1 h₀).trans_lt h)
        have h₂ : i < i₁ := o.src.place.lt_iff_lt.1 (by
          rw [hi, hi₁]
          exact o'.tgt.place.lt_iff_lt.2 r'.castSucc_lt_succ)
        obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le i₀).trans_lt h₁).ne'
        obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 (h₂.trans_le (Fin.le_last i₁)).ne
        have h₃ : o.src.place c.succ ≤ o'.tgt.place r'.succ := by
          rw [← hi₁, o.src.place.le_iff_le, ← Fin.castSucc_lt_iff_succ_le, hc]
          exact h₂
        have h₄ : a < c := Fin.succ_le_castSucc_iff.1 hc.ge
        refine Or.inr ⟨a, Or.inr ⟨fun h' => ?_, c, (hb c).2 ⟨(congrArg _ hc).trans hi |>.ge, h₃⟩,
          .single ((hp a c).2 ⟨(o.hom.2.index_iff a r).2 ⟨?_, ?_⟩,
            (o.hom.2.index_iff c r).2 ⟨?_, h₃.trans hr.2⟩, h₄⟩)⟩, h.trans_eq hi.symm⟩
        · exact (((hb a).1 h').1.trans_lt (o.src.place.lt_iff_lt.2 a.castSucc_lt_succ)).ne hi.symm
        · rw [← hi₀]
          exact o.src.place.monotone (Fin.le_castSucc_iff.2 h₁)
        · exact hi.trans_le ((o'.tgt.place.monotone r'.castSucc_lt_succ.le).trans hr.2)
        · exact hr.1.trans_eq (hi.symm.trans (congrArg _ hc.symm))
    · obtain ⟨i₀, hi₀⟩ := g.pre.2.mem_range (Fin.castSucc a')
      obtain ⟨i₁, hi₁⟩ := g.pre.2.mem_range (Fin.succ a')
      have h₁ : i₀ < i₁ := o.src.place.lt_iff_lt.1 (by
        rw [hi₀, hi₁]
        exact o'.src.place.lt_iff_lt.2 (Fin.castSucc_lt_succ (i := a')))
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le i₀).trans_lt h₁).ne'
      refine Or.inr ⟨a, Or.inl ⟨rfl, a', ha', (g.pre.2.index_iff a a').2 ⟨?_, hi₁.le⟩,
        (m.inputs_subset ha').2⟩, h.trans_eq hi₁.symm⟩
      rw [← hi₀]
      exact o.src.place.monotone (Fin.le_castSucc_iff.2 h₁)

end PlacedSteps

end SatakeTheory

end
