import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# Parts of an operation that single out one Hecke input

When no Hecke input of an operation precedes another, every cluster of the output meets exactly
one of them.  A part that singles out an input has the labels that the input reaches as labels
of its output, so a node of the operation leaves a node in each of these parts, and it restricts
to the lift of each of them.

## Main results

* `SatakeTheory.Factorisation.IsInputPart.le_lift_partNode`
* `SatakeTheory.Factorisation.IsInputPart.eq_of_cluster_range`: different parts have their labels
  in different clusters.
* `SatakeTheory.Factorisation.exists_mem_range`: the parts exhaust the labels.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace SatakeTheory.Factorisation

variable {ρ ρ' : FactorisationOperation.{w}} {a b : Fin ρ.src.index.card}

/-- The part has the one Hecke input `a` over its Hecke inputs, and its labels and clusters are
those that `a` reaches. -/
structure IsInputPart (f : ρ ⟶ ρ') (a : Fin ρ.src.index.card) : Prop where
  /-- Only the input goes to a Hecke input of the part. -/
  inputsBelow_eq : inputsBelow f = {a}
  /-- The labels of the part are labels of the whole. -/
  injective : Function.Injective (labelMap f)
  /-- A cluster of the part lies in one of the whole. -/
  cluster_map : ∀ {i i' : Label ρ'}, (colour ρ').cluster i i' →
    (colour ρ).cluster (labelMap f i) (labelMap f i')

variable (hρ : ∀ a b : Fin ρ.src.index.card, ¬ Precedes ρ a b)

include hρ in
/-- Inputs none of which precedes another have no predecessors. -/
theorem predecessors_eq_empty (D : Set (Fin ρ.src.index.card)) : predecessors ρ D = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, h⟩ =>
    have ⟨_, h', _⟩ := Relation.TransGen.head'_iff.1 h
    hρ _ _ h'

include hρ in
/-- Inputs that reach one cluster are equal. -/
theorem eq_of_reaches_cluster (ha : a ∈ heckeInputs ρ) (hb : b ∈ heckeInputs ρ) {j j' : Label ρ}
    (hj : Reaches ρ a j) (hj' : Reaches ρ b j') (h : (colour ρ).cluster j j') : a = b := by
  by_contra hab
  obtain ⟨hρa, i, rfl⟩ := hj
  obtain ⟨hρb, i', rfl⟩ := hj'
  rcases ρ.hom.before_total ρ.root (ρ.hom.label a ρ.root hρa i) a b
      ⟨ha.1, hρa, i, (colour ρ).cluster.refl _⟩
      ⟨hb.1, hρb, i', (colour ρ).cluster.symm h⟩ hab with h' | h'
  · exact hρ a b ⟨_, h'⟩
  · exact hρ b a ⟨_, h'⟩

namespace IsInputPart

variable {f : ρ ⟶ ρ'} (h : IsInputPart f a)
include h

/-- The input is a Hecke input. -/
theorem mem_heckeInputs : a ∈ heckeInputs ρ :=
  inputsBelow_subset (h.inputsBelow_eq.ge rfl)

/-- The output of the part is of Hecke kind. -/
theorem isHecke : (colour ρ').isHecke = true := by
  obtain ⟨hk, a', -, hf, hg⟩ := h.inputsBelow_eq.ge (rfl : a = a)
  exact ρ'.hom.hecke_of_meets hg (f.pre.hecke_of_meets hf hk)

/-- The labels of the part are those that the input reaches. -/
theorem mem_range_iff {j : Label ρ} : j ∈ Set.range (labelMap f) ↔ Reaches ρ a j := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨b, _, hb, -, -, hj⟩ := exists_mem_inputsBelow_reaches (f := f) h.isHecke i
    obtain rfl : b = a := h.inputsBelow_eq.le hb
    exact hj
  · intro hj
    obtain ⟨-, a', -, hf, hg⟩ := h.inputsBelow_eq.ge (rfl : a = a)
    exact (exists_reaches hf hg hj).imp fun _ hi => hi.2

/-- A set of Hecke inputs of the part has the input over it when it is not empty. -/
theorem inputsOver_eq (U : Set (Fin ρ.src.index.card)) :
    inputsOver f {a' | a' ∈ heckeInputs ρ' ∧ a ∈ U} = U ∩ {a} := by
  ext b
  constructor
  · intro hb
    obtain rfl : b = a := h.inputsBelow_eq.le (mem_inputsBelow hb)
    obtain ⟨-, _, ⟨-, hU⟩, -⟩ := hb
    exact ⟨hU, rfl⟩
  · rintro ⟨hU, rfl : b = a⟩
    obtain ⟨hk, a', -, hf, hg⟩ := h.inputsBelow_eq.ge (rfl : b = b)
    exact ⟨hk, a', ⟨mem_heckeInputs_pre hk hf hg, hU⟩, hf, hg⟩

/-- A node of the operation in the part. -/
def partNode (n : ChainNode ρ) : ChainNode ρ' where
  support := labelMap f ⁻¹' n.support
  punctured := labelMap f ⁻¹' n.punctured
  inputs := {a' | a' ∈ heckeInputs ρ' ∧ a ∈ n.inputs}
  isHecke := h.isHecke
  punctured_subset := Set.preimage_mono n.punctured_subset
  inputs_subset _ ha' := ha'.1
  mem_of_precedes _ _ hab hb := ⟨(mem_heckeInputs_of_precedes hab).1, hb.2⟩

include hρ in
/-- The node over the node in a part keeps the labels and the input of the part. -/
theorem lift_partNode_inputs (n : ChainNode ρ) :
    ((h.partNode n).lift f).inputs = n.inputs ∩ {a} := by
  show inputsOver f _ ∪ predecessors ρ _ = _
  rw [predecessors_eq_empty hρ, Set.union_empty]
  exact h.inputsOver_eq n.inputs

include hρ in
/-- The labels near those of the part are those of the part. -/
theorem mem_range_of_near {s : Set (Label ρ)} {j : Label ρ}
    (hn : Near ρ (labelMap f '' (labelMap f ⁻¹' s)) j) : j ∈ Set.range (labelMap f) := by
  obtain ⟨_, ⟨i, -, rfl⟩, hj⟩ := hn
  obtain ⟨b, hρb, l, hk, rfl⟩ := ρ.hom.exists_eq_label ρ.root
    (f.post.hecke_of_meets f.map_root h.isHecke) j
  refine h.mem_range_iff.2 ?_
  obtain rfl : b = a := eq_of_reaches_cluster hρ ⟨hk, hρb⟩ h.mem_heckeInputs ⟨hρb, l, rfl⟩
    (h.mem_range_iff.1 ⟨i, rfl⟩) hj
  exact ⟨hρb, l, rfl⟩

include hρ in
/-- A node restricts to the node over its node in a part. -/
theorem le_lift_partNode (n : ChainNode ρ) : n ≤ (h.partNode n).lift f := by
  refine ⟨Set.image_preimage_subset _ _, fun j hj hn => ?_, fun b hb j hj hn => ?_⟩
  · obtain ⟨i, rfl⟩ := h.mem_range_of_near hρ hn
    exact ⟨i, hj, rfl⟩
  · rw [h.lift_partNode_inputs hρ] at hb
    have hbU : b ∈ n.inputs := by
      by_contra hbU
      exact hb (iff_of_false hbU fun h' => hbU h'.1)
    obtain rfl : b = a := eq_of_reaches_cluster hρ (n.inputs_subset hbU) h.mem_heckeInputs hj
      (h.mem_range_iff.1 (h.mem_range_of_near hρ hn)) ((colour ρ).cluster.refl j)
    exact absurd (iff_of_true hbU ⟨hbU, rfl⟩) hb

/-- Restriction of nodes restricts the nodes in a part. -/
theorem partNode_mono {n n' : ChainNode ρ} (hn : n ≤ n') : h.partNode n ≤ h.partNode n' := by
  have hnear : ∀ {i}, Near ρ' (labelMap f ⁻¹' n'.support) i → Near ρ n'.support (labelMap f i) :=
    fun ⟨l, hl, hc⟩ => ⟨_, hl, h.cluster_map hc⟩
  refine ⟨Set.preimage_mono hn.1, fun i hi hi' => hn.2.1 _ hi (hnear hi'),
    fun a' ha' i hi hi' => hn.2.2 a (fun e => ha' (and_congr_right fun _ => e)) _
      (h.mem_range_iff.1 ⟨i, rfl⟩) (hnear hi')⟩

include hρ in
/-- The node in the part of the node over a node of the part is that node. -/
theorem partNode_lift (m : ChainNode ρ') : h.partNode (m.lift f) = m := by
  refine ChainNode.ext (Set.preimage_image_eq _ h.injective) (Set.preimage_image_eq _ h.injective)
    (Set.ext fun a' => ⟨?_, fun ha' => ⟨m.inputs_subset ha', ?_⟩⟩)
  · rintro ⟨ha', ha | ha⟩
    · obtain ⟨-, x, hx, hxf, -⟩ := ha
      obtain ⟨b, hb, -, hbk, -⟩ := f.pre.exists_eq_label a' ha'.1 0
      obtain rfl : b = a := h.inputsBelow_eq.le ⟨hbk, a', trivial, hb, ha'.2⟩
      exact Option.some_injective _ (hb.symm.trans hxf) ▸ hx
    · rw [predecessors_eq_empty hρ] at ha
      exact ha.elim
  · obtain ⟨b, hb, -, hbk, -⟩ := f.pre.exists_eq_label a' (m.inputs_subset ha').1 0
    obtain rfl : b = a :=
      h.inputsBelow_eq.le ⟨hbk, a', trivial, hb, (m.inputs_subset ha').2⟩
    exact Or.inl ⟨hbk, a', ha', hb, (m.inputs_subset ha').2⟩

include hρ in
/-- Parts of different inputs have their labels in different clusters. -/
theorem eq_of_cluster_range {ρ'' : FactorisationOperation.{w}} {g : ρ ⟶ ρ''}
    (h' : IsInputPart g b) {i : Label ρ'} {i' : Label ρ''}
    (hc : (colour ρ).cluster (labelMap f i) (labelMap g i')) : a = b :=
  eq_of_reaches_cluster hρ h.mem_heckeInputs h'.mem_heckeInputs
    (h.mem_range_iff.1 ⟨i, rfl⟩) (h'.mem_range_iff.1 ⟨i', rfl⟩) hc

end IsInputPart

/-- Parts of all Hecke inputs exhaust the labels. -/
theorem exists_mem_range {P : heckeInputs ρ → FactorisationOperation.{w}} {f : ∀ a, ρ ⟶ P a}
    (h : ∀ a, IsInputPart (f a) a.1) (hk : (colour ρ).isHecke = true) (j : Label ρ) :
    ∃ a, j ∈ Set.range (labelMap (f a)) := by
  obtain ⟨b, hb, l, hbk, rfl⟩ := ρ.hom.exists_eq_label ρ.root hk j
  exact ⟨⟨b, hbk, hb⟩, (h _).mem_range_iff.2 ⟨hb, l, rfl⟩⟩

end SatakeTheory.Factorisation
