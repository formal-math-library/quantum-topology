import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadChains
import Canon.Lemmas.SatakeTheory.Existence.TwoStepRoots
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# A chain of one step read with an idle step more

A chain of one step is read over an operation with more steps, which are idle.  For a step that is
joined to a colour of Hecke kind at one of its labels, before or after it, the union of the two
steps and the step of the colour are read from images of the chain.

## Main definitions and results

* `SatakeTheory.stepReading`, `SatakeTheory.exists_stepReading_node`, `SatakeTheory.follows_stepReading`
* `SatakeTheory.stepBack`, `SatakeTheory.node_stepBack`: the nodes read back.
* `SatakeTheory.isStepSpan_of_two`: the union of two steps and one of them.
* `SatakeTheory.attachReading`, with `SatakeTheory.attachBack`, `SatakeTheory.isStepSpan_attachStep`,
  `SatakeTheory.follows_attachStep_output` and `SatakeTheory.follows_attachStep_input`
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
  FactorisationOperad LanglandsTheory SatakeTheory.LocalHecke

namespace SatakeTheory

section Runs

variable {ρ : FactorisationOperation.{w}} {a b : Fin ρ.src.index.card}

/-- Runs of an operation with one Hecke input are equal. -/
theorem eq_of_one_input (h : (heckeInputs ρ).Subsingleton) (D D' : RootSet ρ) : D = D' := by
  obtain ⟨x, hx⟩ := D.nonempty
  obtain ⟨x', hx'⟩ := D'.nonempty
  obtain rfl := h (D.subset_heckeInputs hx) (D'.subset_heckeInputs hx')
  exact RootSet.ext (((h.anti D.subset_heckeInputs).eq_singleton_of_mem hx).trans
    ((h.anti D'.subset_heckeInputs).eq_singleton_of_mem hx').symm)

/-- **The runs of two steps** are these and their union. -/
theorem exists_isStepPair (hab : Precedes ρ a b) (h : ∀ x ∈ heckeInputs ρ, x = a ∨ x = b) :
    ∃ D, IsStepPair (inputRun (mem_heckeInputs_of_precedes hab).1)
      (inputRun (mem_heckeInputs_of_precedes hab).2) D ∧ D.carrier = heckeInputs ρ := by
  obtain ⟨ha, hb⟩ := mem_heckeInputs_of_precedes hab
  have hacyclic : ¬ Relation.TransGen (Precedes ρ) a a := fun h =>
    absurd (Relation.TransGen.mono (fun _ _ ⟨j, hj⟩ => ⟨ρ.root, j, hj⟩) _ _ h) (ρ.hom.acyclic a)
  have hne : a ≠ b := by
    rintro rfl
    exact hacyclic (.single hab)
  have hD : ({a} : Set (Fin ρ.src.index.card)) ∪ {b} = heckeInputs ρ :=
    Set.ext fun x => ⟨fun hx => hx.elim (fun e => e ▸ ha) fun e => e ▸ hb, h x⟩
  refine ⟨⟨heckeInputs ρ, subset_rfl, ⟨a, ha⟩, fun _ _ _ h => ?_⟩, ⟨⟨hD,
    Set.disjoint_singleton.2 hne, fun {x y} hx hy h => ?_⟩, fun E => ?_, fun {A B E} hE => ?_⟩, rfl⟩
  · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 h
    exact (mem_heckeInputs_of_precedes hd).1
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy] at h
    exact hacyclic (.tail (.single hab) h)
  · have hE : ∀ x ∈ E.carrier, x = a ∨ x = b := fun x hx => h x (E.subset_heckeInputs hx)
    by_cases hEa : a ∈ E.carrier
    · by_cases hEb : b ∈ E.carrier
      · exact Or.inr (Or.inr (RootSet.ext (E.subset_heckeInputs.antisymm fun x hx =>
          (h x hx).elim (fun e => e ▸ hEa) fun e => e ▸ hEb)))
      · exact Or.inl (RootSet.ext (Set.eq_singleton_iff_unique_mem.2 ⟨hEa, fun x hx =>
          (hE x hx).resolve_right fun e => hEb (e ▸ hx)⟩))
    · have key : ∀ x ∈ E.carrier, x = b := fun x hx => (hE x hx).resolve_left fun e => hEa (e ▸ hx)
      exact Or.inr (Or.inl (RootSet.ext (Set.eq_singleton_iff_unique_mem.2
        ⟨key _ E.nonempty.some_mem ▸ E.nonempty.some_mem, key⟩)))
  · have haB : a ∉ B.carrier := fun haB => by
      obtain ⟨x, hx⟩ := A.nonempty
      obtain rfl | rfl := h x (A.subset_heckeInputs hx)
      · exact Set.disjoint_left.1 hE.disjoint hx haB
      · exact hE.not_precedes hx haB hab
    have hB : ∀ x ∈ B.carrier, x = b := fun x hx =>
      (h x (B.subset_heckeInputs hx)).resolve_left fun e => haB (e ▸ hx)
    have hbB : b ∈ B.carrier := hB _ B.nonempty.some_mem ▸ B.nonempty.some_mem
    have hA : ∀ x ∈ A.carrier, x = a := fun x hx =>
      (h x (A.subset_heckeInputs hx)).resolve_right fun e =>
        Set.disjoint_left.1 hE.disjoint hx (e ▸ hbB)
    have hA' := Set.eq_singleton_iff_unique_mem.2
      ⟨hA _ A.nonempty.some_mem ▸ A.nonempty.some_mem, hA⟩
    have hB' := Set.eq_singleton_iff_unique_mem.2 ⟨hbB, hB⟩
    exact ⟨RootSet.ext hA', RootSet.ext hB', RootSet.ext (hE.union_eq.symm.trans
      ((congrArg₂ (· ∪ ·) hA' hB').trans hD))⟩

/-- An input of a part is in the lift of a node when its image is in the node. -/
theorem mem_lift_inputs_iff {ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'} {n : ChainNode ρ'}
    {a' : Fin ρ'.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
    (hf : f.pre.index a = some a') (ha' : ρ'.hom.index a' = some ρ'.root) :
    a ∈ (n.lift f).inputs ↔ a' ∈ n.inputs :=
  ⟨fun h => h.elim (fun ⟨_, _, hy, hyf, _⟩ => Option.some_injective _ (hf.symm.trans hyf) ▸ hy)
    fun h => absurd ⟨ha, a', trivial, hf, ha'⟩ h.1, fun h => Or.inl ⟨ha, a', h, hf, ha'⟩⟩

end Runs

section Steps

variable {Y Z : FactorisationOperad.{u + 1}} {g h : Y ⟶ Z} {s : Fin Z.index.card}
  {a b : Fin Y.index.card}

/-- The identity of a colour has one input. -/
theorem subsingleton_heckeInputs_colourIdentity :
    (heckeInputs (colourIdentity Y a)).Subsingleton := fun _ hx _ hy =>
  (Option.some_injective _ hx.2).trans (Option.some_injective _ hy.2).symm

/-- **The maps to the union of two steps and to one of them.** -/
theorem isStepSpan_of_two (hab : Precedes ⟨Y, Z, h, s⟩ a b ∨ Precedes ⟨Y, Z, h, s⟩ b a)
    (hh : ∀ x ∈ heckeInputs ⟨Y, Z, h, s⟩, x = a ∨ x = b)
    (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd h a = some s) :
    IsStepSpan (toOutputIdentity s h) (toInputIdentity ha) := by
  have ha' : a ∈ heckeInputs ⟨Y, Z, h, s⟩ :=
    hab.elim (fun h => (mem_heckeInputs_of_precedes h).1) fun h => (mem_heckeInputs_of_precedes h).2
  obtain ⟨D₁, D₂, D₃, S, hD, hS, h₃, hS'⟩ : ∃ D₁ D₂ D₃ S : RootSet ⟨Y, Z, h, s⟩,
      IsStepPair D₁ D₂ D₃ ∧ (S = D₁ ∨ S = D₂) ∧ D₃.carrier = heckeInputs ⟨Y, Z, h, s⟩ ∧
        S.carrier = {a} := by
    rcases hab with hab | hab
    · obtain ⟨D, hD, h'⟩ := exists_isStepPair hab hh
      exact ⟨_, _, D, _, hD, Or.inl rfl, h', rfl⟩
    · obtain ⟨D, hD, h'⟩ := exists_isStepPair hab fun x hx => (hh x hx).symm
      exact ⟨_, _, D, _, hD, Or.inr rfl, h', rfl⟩
  refine ⟨D₁, D₂, D₃, S, inputRun (x := s) ⟨h.hecke_of_meets ha'.2 ha'.1, rfl⟩,
    inputRun (x := a) ⟨ha'.1, rfl⟩, hD, hS,
    fun E => eq_of_one_input subsingleton_heckeInputs_colourIdentity _ _,
    fun F => eq_of_one_input subsingleton_heckeInputs_colourIdentity _ _, h₃.trans ?_,
    hS'.trans ?_⟩
  · exact Set.ext fun x => ⟨fun hx => ⟨hx.1, s, rfl, hx.2, rfl⟩,
      fun ⟨hk, x', (hx' : x' = s), hxh, _⟩ => ⟨hk, hx' ▸ hxh⟩⟩
  · exact Set.ext fun x => ⟨fun hx => ⟨(show x = a from hx) ▸ ha'.1, x, hx, rfl, hx ▸ rfl⟩,
      fun ⟨_, x', (hx' : x' = a), hxh, _⟩ => (Option.some_injective _ hxh).trans hx'⟩

/-- **A chain of one step read over an operation with more steps**, which are idle. -/
def stepReading (hg : ∀ x ∈ heckeInputs ⟨Y, Z, g, s⟩, x = a)
    (hl : ∀ j, Reaches ⟨Y, Z, g, s⟩ a j → Reaches ⟨Y, Z, h, s⟩ a j) :
    NodeReading ⟨Y, Z, g, s⟩ h where
  inputs n := n.inputs ∩ heckeInputs ⟨Y, Z, g, s⟩
  inputs_subset _ := Set.inter_subset_right
  mem_of_precedes n x y hxy hy := by
    obtain ⟨hx, hy'⟩ := mem_heckeInputs_of_precedes hxy
    exact (hg x hx).trans (hg y hy').symm ▸ hy
  mem_punctured n n' hn x hx j hj := by
    by_cases hxg : x ∈ heckeInputs ⟨Y, Z, g, s⟩
    · refine hn.2.2 x (fun e => hx (and_congr_left' e)) j ?_
      obtain rfl := hg x hxg
      exact hl j hj
    · exact absurd (iff_of_false (fun h => hxg h.2) fun h => hxg h.2) hx

variable {hg : ∀ x ∈ heckeInputs ⟨Y, Z, g, s⟩, x = a}
  {hl : ∀ j, Reaches ⟨Y, Z, g, s⟩ a j → Reaches ⟨Y, Z, h, s⟩ a j}

/-- The step reaches every label. -/
theorem reaches_of_one_input {σ : FactorisationOperation.{w}} {a : Fin σ.src.index.card}
    (ha : ∀ x ∈ heckeInputs σ, x = a) (hσ : (colour σ).isHecke = true) (j : Label σ) :
    Reaches σ a j := by
  obtain ⟨x, h, l, hx, e⟩ := σ.hom.exists_eq_label σ.root hσ j
  obtain rfl := ha x ⟨hx, h⟩
  exact ⟨h, l, e⟩

variable (hg) in
/-- **The nodes of the step read back**: all other steps are made with it. -/
def stepBack : NodeReading (otherOperation ⟨Y, Z, g, s⟩ h) g where
  inputs n := {x ∈ heckeInputs ⟨Y, Z, h, s⟩ | a ∈ n.inputs}
  inputs_subset _ := Set.sep_subset _ _
  mem_of_precedes _ _ _ hxy hy := ⟨(mem_heckeInputs_of_precedes hxy).1, hy.2⟩
  mem_punctured n _ hn _ hx j _ := hn.2.2 a (fun e => hx (and_congr_right' e)) j
    (reaches_of_one_input hg n.isHecke j)

/-- The node read back is read as the node. -/
theorem node_stepBack (m : ChainNode ⟨Y, Z, g, s⟩) :
    (stepReading hg hl).node ((stepBack hg).node m) = m := by
  refine ChainNode.ext rfl rfl (Set.ext fun x =>
    ⟨fun hx => (hg x hx.2).symm ▸ hx.1.2, fun hx => ?_⟩)
  have hx' := m.inputs_subset hx
  obtain rfl := hg x hx'
  obtain ⟨hh, -⟩ := hl _ ⟨hx'.2, 0, rfl⟩
  exact ⟨⟨⟨hx'.1, hh⟩, hx⟩, hx'⟩

/-- Every node of the step is read. -/
theorem exists_stepReading_node (m : ChainNode ⟨Y, Z, g, s⟩) :
    ∃ n, (stepReading hg hl).node n = m :=
  ⟨_, node_stepBack m⟩

/-- Maps of the operations go together when they move the labels and the step equally. -/
theorem follows_stepReading {σ : FactorisationOperation.{u + 1}}
    {f : (⟨Y, Z, h, s⟩ : FactorisationOperation.{u + 1}) ⟶ σ}
    {o : (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}) ⟶ σ}
    (hfo : ∀ j, labelMap f j = labelMap o j) {a' : Fin σ.src.index.card}
    (hf : f.pre.index a = some a') (ho : o.pre.index a = some a')
    (ha' : σ.hom.index a' = some σ.root) :
    (stepReading hg hl).Follows (.self σ) f o where
  labelMap_eq := hfo
  node_lift_le n := by
    have e : labelMap f = labelMap o := funext hfo
    refine ⟨(congrArg (· '' n.support) e).ge, fun j hj _ => (congrArg (· '' n.punctured) e).le hj,
      fun x hx => absurd ?_ hx⟩
    by_cases hxg : x ∈ heckeInputs ⟨Y, Z, g, s⟩
    · obtain rfl := hg x hxg
      exact ((and_iff_left hxg).trans (mem_lift_inputs_iff (f := f) hxg.1 hf ha')).trans
        (mem_lift_inputs_iff (f := o) hxg.1 ho ha').symm
    · exact iff_of_false (fun h => hxg h.2) fun h => hxg ((n.lift o).inputs_subset h)

end Steps

variable {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)
  (p : Equiv.Perm (Fin 2))

/-- The operation that forgets an added step. -/
abbrev forgetOperation (c : FactorisationColour.{u + 1}) : FactorisationOperation.{u + 1} :=
  ⟨addStep (single c), single c, forgetStep (single c), (0 : Fin 1)⟩

/-- **A chain of one step read with an idle step more**, joined at a label before or after it. -/
def attachReading : NodeReading (forgetOperation c) (attachStep hc j p) :=
  stepReading (a := keptStep (single c) (0 : Fin 1)) (fun _ hx => eq_keptStep hx.2) fun i _ =>
    ⟨rfl, i, rfl⟩

/-- The nodes of the step read back over the two steps. -/
def attachBack : NodeReading (otherOperation (forgetOperation c) (attachStep hc j p))
    (forgetOperation c).hom :=
  stepBack fun _ hx => eq_keptStep hx.2

/-- They are read as they were. -/
theorem node_attachBack (m : ChainNode (forgetOperation c)) :
    (attachReading hc j p).node ((attachBack hc j p).node m) = m :=
  node_stepBack m

/-- The union of the steps and the step that is not idle. -/
theorem isStepSpan_attachStep :
    IsStepSpan (toOutputIdentity (0 : Fin 1) (attachStep hc j p))
      (toInputIdentity (f := attachStep hc j p) (r := keptStep (single c) (0 : Fin 1)) rfl) := by
  refine isStepSpan_of_two (b := newStep (single c)) ?_ (Fin.cases (fun _ => Or.inr rfl) fun x _ =>
    Or.inl (congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ _))) rfl
  rcases lt_or_gt_of_ne (p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) with h | h
  · exact Or.inr ⟨j, ⟨rfl, rfl, (0 : Fin 1), c.cluster.refl _⟩, ⟨hc, rfl, j, c.cluster.refl _⟩, h⟩
  · exact Or.inl ⟨j, ⟨hc, rfl, j, c.cluster.refl _⟩, ⟨rfl, rfl, (0 : Fin 1), c.cluster.refl _⟩, h⟩

/-- **The union of the steps** is read from the image of the chain at the output. -/
theorem follows_attachStep_output : (attachReading hc j p).Follows (.self _)
    (toOutputIdentity (0 : Fin 1) (attachStep hc j p))
      (toOutputIdentity (0 : Fin 1) (forgetStep (single c))) :=
  follows_stepReading (fun _ => rfl) (a' := (0 : Fin 1)) rfl
    (sends_forgetStep (X := single c) (0 : Fin 1) j).choose rfl

/-- **The step that is not idle** is read from the image of the chain at its input. -/
theorem follows_attachStep_input : (attachReading hc j p).Follows (.self _)
    (toInputIdentity (f := attachStep hc j p) (r := keptStep (single c) (0 : Fin 1)) rfl)
      (toInputIdentity (f := forgetStep (single c)) (r := keptStep (single c) (0 : Fin 1))
        (sends_forgetStep (X := single c) (0 : Fin 1) j).choose) :=
  follows_stepReading (fun i => (sends_forgetStep (X := single c) (0 : Fin 1) i).choose_spec.symm)
    (a' := keptStep (single c) (0 : Fin 1)) rfl rfl rfl

end SatakeTheory

end
