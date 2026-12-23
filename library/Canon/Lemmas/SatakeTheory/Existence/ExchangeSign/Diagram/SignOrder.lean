import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSteps

/-!
# The order of the steps in joins

In the joins of two steps the steps are ordered, in the convolution too, but not in the joins with
labels apart.  So the lifts of a node of a step to the convolution hold the same steps, while the
lifts to the joins with labels apart differ by the first step of the join.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.isExact_convolveToJoin`: the steps of the convolution.
* `SatakeTheory.isExact_apartToJoin`: the first step of a join with labels apart.
* `SatakeTheory.lift_lift_apart`: the second step.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- The order of two steps in a join. -/
def orderOf (i : Fin 2) : Equiv.Perm (Fin 2) :=
  if i = 0 then Equiv.refl _ else Equiv.swap 0 1

/-- For inputs in one order the predecessors of a set are the inputs before one of its members. -/
theorem mem_predecessors_iff {ρ : FactorisationOperation.{w}} {o : Fin ρ.src.index.card → ℕ}
    (h : ∀ a b, Precedes ρ a b ↔ o a < o b) {D : Set (Fin ρ.src.index.card)}
    {a : Fin ρ.src.index.card} : a ∈ predecessors ρ D ↔ a ∉ D ∧ ∃ b ∈ D, o a < o b := by
  have key : ∀ {a b}, Relation.TransGen (Precedes ρ) a b ↔ o a < o b := fun {a b} => by
    refine ⟨fun hab => ?_, fun hab => .single ((h a b).2 hab)⟩
    induction hab with
    | single hab => exact (h _ _).1 hab
    | tail _ hbc ih => exact ih.trans ((h _ _).1 hbc)
  exact and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => key

theorem mem_predecessors_join_iff (i : Fin 2) {D : Set (Fin 2)} {a : Fin 2} :
    a ∈ predecessors (partAt (join.{w} i) (0 : Fin 1)) D ↔
      a ∉ D ∧ ∃ b ∈ D, (orderOf i a).val < (orderOf i b).val :=
  mem_predecessors_iff (ρ := partAt (join.{w} i) (0 : Fin 1))
    (o := fun b : Fin 2 => (orderOf i b).val) fun a b => by
      match i with
      | 0 => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 2), h⟩⟩
      | 1 => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 2), h⟩⟩

theorem mem_predecessors_convolve_iff {D : Set (Fin 2)} {a : Fin 2} :
    a ∈ predecessors (partAt (convolveSteps.{w} 1) (0 : Fin 1)) D ↔
      a ∉ D ∧ ∃ b ∈ D, a.val < b.val :=
  mem_predecessors_iff (ρ := partAt (convolveSteps.{w} 1) (0 : Fin 1))
    (o := fun b : Fin 2 => b.val) fun _ _ => ⟨fun ⟨_, h⟩ => h.2.2, fun h => ⟨(0 : Fin 1),
      Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _, h⟩⟩

theorem predecessors_apart (D : Set (Fin 2)) :
    predecessors (partAt joinApart.{w} (0 : Fin 1)) D = ∅ := by
  have key : ∀ {a b : Fin 2}, ¬ Precedes (partAt joinApart.{w} (0 : Fin 1)) a b := by
    rintro a b ⟨j, ha, hb, h⟩
    obtain ⟨-, _, _, _, i, hi⟩ := (meets_comp_iff _ _).1 ha
    obtain ⟨-, _, _, _, i', hi'⟩ := (meets_comp_iff _ _).1 hb
    obtain rfl : a = b := hi.trans hi'.symm
    obtain ⟨_, _, _, _, _, _, h⟩ | h := h
    · exact lt_irrefl _ h
    · exact h.choose_spec.choose_spec.2.2
  refine Set.eq_empty_iff_forall_notMem.2 fun a ⟨_, b, _, h⟩ => ?_
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
  exact key hc

theorem mem_inputsOver_joinToStep_iff (i a : Fin 2) {U : Set (Fin 2)} {b : Fin 2} :
    b ∈ inputsOver (joinToStep.{w} i a) U ↔ b = a ∧ b ∈ U :=
  ⟨fun ⟨_, _, hx, hb, hr⟩ => ⟨(Option.some_injective _ hb).trans (Option.some_injective _ hr),
    Option.some_injective _ hb ▸ hx⟩, fun h => ⟨rfl, b, h.2, rfl, congrArg some h.1⟩⟩

theorem mem_inputsOver_convolveToJoin_iff (i : Fin 2) {U : Set (Fin 2)} {b : Fin 2} :
    b ∈ inputsOver (convolveToJoin.{w} i) U ↔ orderOf i b ∈ U := by
  match i with
  | 0 =>
    exact ⟨fun ⟨_, _, hx, hb, _⟩ => Option.some_injective _ hb ▸ hx,
      fun h => ⟨rfl, b, h, rfl, rfl⟩⟩
  | 1 =>
    exact ⟨fun ⟨_, _, hx, hb, _⟩ => Option.some_injective _ hb ▸ hx,
      fun h => ⟨rfl, Equiv.swap 0 1 b, h, rfl, rfl⟩⟩

theorem mem_inputsOver_apartToJoin_iff (i : Fin 2) {U : Set (Fin 2)} {b : Fin 2} :
    b ∈ inputsOver (apartToJoin.{w} i) U ↔ b ∈ U :=
  ⟨fun ⟨_, _, hx, hb, _⟩ => Option.some_injective _ hb ▸ hx,
    fun h => ⟨rfl, b, h, rfl, index_join i b⟩⟩

theorem mem_inputsBelow_joinToStep_iff (i a : Fin 2) {b : Fin 2} :
    b ∈ inputsBelow (joinToStep.{w} i a) ↔ b = a :=
  (mem_inputsOver_joinToStep_iff i a).trans (and_iff_left trivial)

/-- **The steps of the joins are steps of the convolution**, with the same steps before them. -/
theorem isExact_convolveToJoin (i a : Fin 2) :
    IsExact (convolveToJoin.{w} i) (joinToStep i a) := fun n => by
  have h₁ : predecessors (partAt (convolveSteps.{w} 1) (0 : Fin 1))
      (inputsBelow (convolveToJoin i)) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun b hb =>
    hb.1 ((mem_inputsOver_convolveToJoin_iff i).2 trivial)
  have h₂ : ∀ b : Fin 2, b ∈ inputsBelow (convolveToJoin.{w} i ≫ joinToStep i a) ↔
      orderOf i b = a := fun b => mem_inputsOver_comp.trans
    ((mem_inputsOver_convolveToJoin_iff i).trans (mem_inputsBelow_joinToStep_iff i a))
  change inputsOver (convolveToJoin i ≫ joinToStep i a) n.inputs ∪
      predecessors _ (inputsBelow (convolveToJoin i ≫ joinToStep i a)) =
    inputsOver (convolveToJoin i) (inputsOver (joinToStep i a) n.inputs ∪
      predecessors _ (inputsBelow (joinToStep i a))) ∪
      predecessors _ (inputsBelow (convolveToJoin i))
  rw [h₁, Set.union_empty, inputsOver_comp]
  refine Set.ext fun (b : Fin 2) => ?_
  refine (or_congr (mem_inputsOver_convolveToJoin_iff i) ?_).trans
    (mem_inputsOver_convolveToJoin_iff i (U := _ ∪ _)).symm
  refine mem_predecessors_convolve_iff.trans (Iff.trans ?_ (mem_predecessors_join_iff i).symm)
  have h₃ : ∀ b : Fin 2, b ∈ inputsBelow (joinToStep.{w} i a) ↔ b = a :=
    fun _ => mem_inputsBelow_joinToStep_iff i a
  simp only [h₂, h₃]
  have key : ∀ i a b : Fin 2, (¬ orderOf i b = a ∧ ∃ d, orderOf i d = a ∧ b.val < d.val) ↔
      ¬ orderOf i b = a ∧ ∃ d, d = a ∧ (orderOf i (orderOf i b)).val < (orderOf i d).val := by
    decide
  exact key i a b

/-- **The lifts of a node of a step to the joins with labels apart** differ by the first step of the
join, unless it is this step. -/
theorem lift_lift_apart (i a : Fin 2) (n : ChainNode (partAt (𝟙 (steps.{w} 2)) a)) :
    ((n.lift (joinToStep i a)).lift (apartToJoin i)).inputs =
      (n.lift (apartToJoin i ≫ joinToStep i a)).inputs ∪ {b : Fin 2 | b = i ∧ b ≠ a} := by
  change inputsOver (apartToJoin i) (inputsOver (joinToStep i a) n.inputs ∪
      predecessors _ (inputsBelow (joinToStep i a))) ∪
        predecessors (partAt joinApart (0 : Fin 1)) (inputsBelow (apartToJoin i)) =
    (inputsOver (apartToJoin i ≫ joinToStep i a) n.inputs ∪
      predecessors (partAt joinApart (0 : Fin 1))
        (inputsBelow (apartToJoin i ≫ joinToStep i a))) ∪ _
  rw [predecessors_apart, predecessors_apart, Set.union_empty, Set.union_empty, inputsOver_comp]
  refine Set.ext fun (b : Fin 2) => ?_
  refine (mem_inputsOver_apartToJoin_iff i (U := _ ∪ _)).trans
    (or_congr (mem_inputsOver_apartToJoin_iff i).symm ((mem_predecessors_join_iff i).trans ?_))
  have h : ∀ b : Fin 2, b ∈ inputsBelow (joinToStep.{w} i a) ↔ b = a :=
    fun _ => mem_inputsBelow_joinToStep_iff i a
  simp only [h]
  have key : ∀ i a b : Fin 2, (¬ b = a ∧ ∃ d, d = a ∧ (orderOf i b).val < (orderOf i d).val) ↔
      b = i ∧ b ≠ a := by decide
  exact key i a b

end SatakeTheory
