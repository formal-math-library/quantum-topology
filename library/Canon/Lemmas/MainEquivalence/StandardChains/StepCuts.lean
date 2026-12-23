import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms

/-!
# Cuts of a chain and of its parts

The part of an operation at one input sees the cuts before and after this step: near the labels of
the input the steps made before it are those that precede it.  A part with all inputs and labels has
the same cuts.

## Main results

* `MainEquivalence.aroundAll_le_lift_of_inputs_eq_empty`: the cut before the step.
* `MainEquivalence.aroundAll_le_lift_of_inputs_eq`: the cut after it.
* `MainEquivalence.lift_eq_aroundAll`, `MainEquivalence.lift_topNode`: parts with all inputs.
-/

universe w

open CategoryTheory LanglandsStatement FactorisationOperation
open LanglandsTheory (aroundAll changedLabels)
open LanglandsTheory.Hecke (topNode)

namespace MainEquivalence

section Step

variable {ρ σ : FactorisationOperation.{w}} {f : ρ ⟶ σ} {a : Fin ρ.src.index.card}
  (hf : inputsBelow f = {a})

include hf in
/-- The input reaches every label of its part. -/
theorem reaches_labelMap (hσ : (colour σ).isHecke = true) (l : Label σ) :
    Reaches ρ a (labelMap f l) := by
  obtain ⟨b, h, i, hb, rfl⟩ := σ.hom.exists_eq_label σ.root hσ l
  obtain ⟨c, h', j, hc, rfl⟩ := f.pre.exists_eq_label b hb i
  have hm : c ∈ inputsBelow f := ⟨hc, b, trivial, h', h⟩
  obtain rfl : c = a := (hf ▸ hm : c ∈ ({a} : Set _))
  exact ⟨(inputsBelow_subset hm).2, j, label_eq h' h (inputsBelow_subset hm).2 j⟩

include hf in
/-- The labels that the input reaches are those of its part. -/
theorem mem_range_labelMap {j : Label ρ} (hj : Reaches ρ a j) : j ∈ Set.range (labelMap f) := by
  obtain ⟨-, b, -, h, h'⟩ : a ∈ inputsBelow f := hf ▸ rfl
  exact (exists_reaches h h' hj).imp fun _ h => h.2

variable {c c' : ChainNode ρ} (ha : a ∉ c'.inputs) (hc : c.inputs = insert a c'.inputs)

include hf ha hc in
/-- Near the labels of an input the steps made before it are those that precede it. -/
theorem mem_inputs_iff_of_near {b : Fin ρ.src.index.card} {j : Label ρ} (hb : Reaches ρ b j)
    (hσ : (colour σ).isHecke = true) (hj : Near ρ (Set.range (labelMap f)) j) :
    b ∈ c'.inputs ↔ b ∈ predecessors ρ {a} := by
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hj
  obtain ⟨hi, i, hi'⟩ := reaches_labelMap hf hσ l
  obtain ⟨hk, k, rfl⟩ := hb
  have hak : (ρ.src.colour a).isHecke = true := (hf ▸ rfl : a ∈ inputsBelow f).1
  constructor
  · intro h
    have hne : b ≠ a := fun e => ha (e ▸ h)
    refine ⟨hne, a, rfl, .single ?_⟩
    rcases ρ.hom.before_total ρ.root (labelMap f l) b a ⟨(c'.inputs_subset h).1, hk, k, hl⟩
      ⟨hak, hi, i, hi' ▸ (colour ρ).cluster.refl _⟩ hne with h' | h'
    · exact ⟨_, h'⟩
    · exact absurd (c'.mem_of_precedes a b ⟨_, h'⟩ h) ha
  · rintro ⟨hne, d, hd, h⟩
    have key : ∀ {b d}, Relation.TransGen (Precedes ρ) b d → d ∈ c.inputs → b ∈ c.inputs := by
      intro b d h
      induction h using Relation.TransGen.head_induction_on with
      | single h => exact c.mem_of_precedes _ _ h
      | head h _ ih => exact fun hd => c.mem_of_precedes _ _ h (ih hd)
    have hd' : d ∈ c.inputs := hc ▸ Set.mem_insert_iff.2 (.inl hd)
    exact (Set.mem_insert_iff.1 (hc ▸ key h hd' : b ∈ insert a c'.inputs)).resolve_left hne

include hf ha hc in
/-- **The cut before the step** restricts to the first one of its part. -/
theorem aroundAll_le_lift_of_inputs_eq_empty {n : ChainNode σ} (hn : n.inputs = ∅)
    {J : Set (Label ρ)} (hJ : J ⊆ labelMap f '' n.punctured) : aroundAll c' J ≤ n.lift f := by
  refine ⟨Set.subset_univ _, fun j hj _ => hJ hj, fun b hb j hj hj' => (hb ?_).elim⟩
  have h : (n.lift f).inputs = predecessors ρ {a} := by
    show inputsOver f n.inputs ∪ predecessors ρ (inputsBelow f) = _
    have h₀ : inputsOver f ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h
    rw [hn, hf, h₀, Set.empty_union]
  rw [h]
  exact mem_inputs_iff_of_near hf ha hc hj n.isHecke
    (hj'.imp fun _ h => ⟨Set.image_subset_range _ _ h.1, h.2⟩)

include hf ha hc in
/-- **The cut after the step** restricts to the last one of its part. -/
theorem aroundAll_le_lift_of_inputs_eq {n : ChainNode σ} (hn : n.inputs = heckeInputs σ)
    {J : Set (Label ρ)} (hJ : J ⊆ labelMap f '' n.punctured) : aroundAll c J ≤ n.lift f := by
  refine ⟨Set.subset_univ _, fun j hj _ => hJ hj, fun b hb j hj hj' => (hb ?_).elim⟩
  have h : (n.lift f).inputs = {a} ∪ predecessors ρ {a} := by
    show inputsOver f n.inputs ∪ predecessors ρ (inputsBelow f) = _
    rw [hn, hf, ← hf]
    refine congrArg (· ∪ _) (Set.Subset.antisymm (fun _ => mem_inputsBelow) ?_)
    exact fun b ⟨hb, d, _, h, h'⟩ => ⟨hb, d, mem_heckeInputs_pre hb h h', h, h'⟩
  show b ∈ c.inputs ↔ b ∈ (n.lift f).inputs
  rw [h, hc]
  refine or_congr Iff.rfl ?_
  exact mem_inputs_iff_of_near hf ha hc hj n.isHecke
    (hj'.imp fun _ h => ⟨Set.image_subset_range _ _ h.1, h.2⟩)

end Step

section Whole

variable {ρ σ : FactorisationOperation.{w}} {f : ρ ⟶ σ} (hf : inputsBelow f = heckeInputs ρ)
  (hf' : Function.Surjective (labelMap f))

include hf in
/-- The inputs of the lift of a node of a part with all inputs are those over its inputs. -/
theorem inputs_lift_of_inputsBelow_eq (n : ChainNode σ) :
    (n.lift f).inputs = inputsOver f n.inputs := by
  have h : predecessors ρ (inputsBelow f) = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ⟨ha, b, hb, h⟩ => by
      obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
      exact ha (hf ▸ (mem_heckeInputs_of_precedes hc).1)
  show inputsOver f n.inputs ∪ _ = _
  rw [h, Set.union_empty]

include hf hf' in
/-- The first node lifts to the first cut. -/
theorem lift_eq_aroundAll {n : ChainNode σ} {c : ChainNode ρ} (hn : n.support = Set.univ)
    (hn' : n.punctured = ∅) (h : inputsOver f n.inputs = c.inputs) : n.lift f = aroundAll c ∅ := by
  refine ChainNode.ext ?_ ?_ ((inputs_lift_of_inputsBelow_eq hf n).trans h)
  · show labelMap f '' n.support = _
    rw [hn, Set.image_univ, hf'.range_eq]
  · show labelMap f '' n.punctured = _
    rw [hn', Set.image_empty]

include hf hf' in
/-- The top node lifts to the top node. -/
theorem lift_topNode (hσ : (colour σ).isHecke = true) (hρ : (colour ρ).isHecke = true) :
    (topNode hσ).lift f = topNode hρ := by
  refine ChainNode.ext ?_ ?_ ((inputs_lift_of_inputsBelow_eq hf _).trans ?_)
  · exact Set.image_univ.trans hf'.range_eq
  · exact Set.image_univ.trans hf'.range_eq
  · exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h

end Whole

end MainEquivalence
