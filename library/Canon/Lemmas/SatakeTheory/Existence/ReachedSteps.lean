import Canon.Lemmas.LanglandsTheory.SegalLocal.GluingSquare

/-!
# Parts whose labels reach those of the whole

Let the labels of a part of an operation go onto those of the whole, and let the Hecke inputs be
those of the part: the map restricts along a diagonal and forgets that some labels lie in different
clusters.  The part then covers the cuts of the whole, so the chains over the whole are those over
the part at points that agree on the diagonal and are disjoint for the clusters of the whole.

## Main definitions and results

* `SatakeTheory.ReachesSteps`: the labels go onto, and the Hecke inputs are those of the part.
* `SatakeTheory.ReachesSteps.isGluingSquare`: chains glue along the square of the part taken twice.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory

namespace SatakeTheory

variable {ρ ρ' : FactorisationOperation.{w}}

/-- The labels of the operation are reached by those of the part, and its Hecke inputs are those of
the part. -/
structure ReachesSteps (f : ρ ⟶ ρ') : Prop where
  /-- All labels are reached. -/
  surjective : Function.Surjective (labelMap f)
  /-- Every Hecke input goes to a Hecke input of the part. -/
  subset_inputsBelow : heckeInputs ρ ⊆ inputsBelow f
  /-- Different Hecke inputs go to different ones. -/
  eq_of_index : ∀ {a b a'}, a ∈ heckeInputs ρ → b ∈ heckeInputs ρ → f.pre.index a = some a' →
    f.pre.index b = some a' → a = b

namespace ReachesSteps

variable {f : ρ ⟶ ρ'} (h : ReachesSteps f)
include h

/-- The part has the kind of the whole. -/
theorem isHecke_eq : (colour ρ').isHecke = (colour ρ).isHecke := by
  rcases hk : (colour ρ).isHecke with _ | _
  · rcases hk' : (colour ρ').isHecke with _ | _
    · rfl
    · exact absurd (f.post.hecke_of_meets f.map_root hk') (by rw [hk]; exact Bool.false_ne_true)
  · obtain ⟨a, ha, -, hak, -⟩ := ρ.hom.exists_eq_label ρ.root hk 0
    obtain ⟨-, a', -, haf, hag⟩ := h.subset_inputsBelow ⟨hak, ha⟩
    exact ρ'.hom.hecke_of_meets hag (f.pre.hecke_of_meets haf hak)

/-- A Hecke input lies over a node of the part when its image lies in it. -/
theorem mem_lift_iff {y : ChainNode ρ'} {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (ha : a ∈ heckeInputs ρ) (haf : f.pre.index a = some a') :
    a ∈ (y.lift f).inputs ↔ a' ∈ y.inputs := by
  obtain ⟨-, b, -, hbf, hbg⟩ := h.subset_inputsBelow ha
  obtain rfl : a' = b := Option.some_injective _ (haf.symm.trans hbf)
  refine ⟨?_, fun hy => Or.inl ⟨ha.1, a', hy, haf, hbg⟩⟩
  rintro (⟨-, c, hc, hcf, -⟩ | ⟨hn, -⟩)
  · rwa [Option.some_injective _ (haf.symm.trans hcf)]
  · exact absurd (h.subset_inputsBelow ha) hn

/-- **The part covers the cuts of the whole**: near a cluster every cut is one of the part. -/
theorem isCoveredByParts : IsCoveredByParts f f (𝟙 ρ') (𝟙 ρ') := by
  intro n i J
  refine Or.inl ?_
  let W : Set (Fin ρ'.src.index.card) := {b | ∃ a ∈ n.inputs, f.pre.index a = some b ∧
    FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a}
  have hW : W ⊆ heckeInputs ρ' := by
    rintro b ⟨a, han, hab, -⟩
    obtain ⟨hk, b', -, hbf, hbg⟩ := h.subset_inputsBelow (n.inputs_subset han)
    obtain rfl : b = b' := Option.some_injective _ (hab.symm.trans hbf)
    exact ⟨f.pre.hecke_of_meets hab hk, hbg⟩
  let y := closureNode (h.isHecke_eq.trans n.isHecke) (labelMap f ⁻¹' J) W hW
  have key : ∀ a j, Reaches ρ a j → j ∉ J → (a ∈ n.inputs ↔ a ∈ (y.lift f).inputs) := by
    intro a j hj hjJ
    by_cases hk : (ρ.src.colour a).isHecke = true
    swap
    · exact iff_of_false (fun ha => hk (n.inputs_subset ha).1)
        fun ha => hk (ChainNode.inputs_subset _ ha).1
    have hm : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a :=
      meets_of_reaches hk hj ((colour ρ).cluster.symm (Classical.not_not.1 hjJ))
    have ha : a ∈ heckeInputs ρ := ⟨hk, hj.1⟩
    obtain ⟨-, a', -, haf, hag⟩ := h.subset_inputsBelow ha
    rw [h.mem_lift_iff ha haf]
    refine ⟨fun han => ⟨a', ⟨a, han, haf, hm⟩, .refl⟩, ?_⟩
    rintro ⟨b', ⟨b, hbn, hbf, hbm⟩, hab⟩
    by_cases hne : a = b
    · exact hne ▸ hbn
    rcases ρ.hom.before_total ρ.root i a b hm hbm hne with hlt | hlt
    · exact n.mem_of_precedes a b ⟨i, hlt⟩ hbn
    obtain ⟨-, b'', -, hbf', hbg⟩ := h.subset_inputsBelow (n.inputs_subset hbn)
    obtain rfl : b' = b'' := Option.some_injective _ (hbf.symm.trans hbf')
    have hba : Precedes ρ' b' a' := precedes_of_below hbf hbg haf hag
      (fun e => hne (h.eq_of_index ha (n.inputs_subset hbn) haf (e ▸ hbf))) ⟨i, hlt⟩
    have up : ∀ {x z}, Precedes ρ' x z → ρ'.hom.Precedes x z := fun ⟨j, hj⟩ => ⟨ρ'.root, j, hj⟩
    exact absurd (Relation.TransGen.head' (up hba)
      (Relation.ReflTransGen.mono (fun _ _ => up) _ _ hab)) (ρ'.hom.acyclic b')
  refine ⟨y, rfl, ⟨Set.subset_univ _, fun j hj _ => ?_, fun a ha j hj _ => ?_⟩,
    ⟨fun j _ => ?_, ?_, fun a ha j hj _ => ?_⟩⟩
  · obtain ⟨l, rfl⟩ := h.surjective j
    exact ⟨l, hj, rfl⟩
  · by_cases hjJ : j ∈ J
    · obtain ⟨l, rfl⟩ := h.surjective j
      exact ⟨l, hjJ, rfl⟩
    · exact absurd (key a j hj hjJ) ha
  · obtain ⟨l, rfl⟩ := h.surjective j
    exact ⟨l, trivial, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩ -
    exact hl
  · exact Classical.byContradiction fun hjJ => ha (key a j hj hjJ).symm

/-- **Chains glue along the square of the part taken twice.** -/
theorem isGluingSquare : IsGluingSquare f f (𝟙 ρ') (𝟙 ρ') where
  cover := h.isCoveredByParts
  surjective_after := h.surjective
  surjective_over i := ⟨i, labelMap_id i⟩
  isHecke_after := h.isHecke_eq
  isHecke_over := rfl
  isHecke_of_over hk := h.isHecke_eq.symm.trans hk
  exists_run D hD := by
    obtain ⟨a, ha⟩ := D.nonempty
    obtain ⟨hk, a', -, haf, hag⟩ := h.subset_inputsBelow (D.subset_heckeInputs ha)
    refine Or.inl ⟨inputRun (x := a') ⟨f.pre.hecke_of_meets haf hk, hag⟩, ?_⟩
    refine (hD.eq_singleton_of_mem ha).trans (Set.ext fun b => ⟨?_, ?_⟩)
    · rintro rfl
      exact ⟨hk, a', rfl, haf, hag⟩
    · rintro ⟨hbk, b', hb, hbf, hbg⟩
      exact h.eq_of_index (inputsBelow_subset ⟨hbk, b', trivial, hbf, hbg⟩)
        (D.subset_heckeInputs ha) ((show b' = a' from hb) ▸ hbf) haf
  overRun E hE := by
    rintro a ha b hb
    have ha' := inputsBelow_subset (mem_inputsBelow ha)
    have hb' := inputsBelow_subset (mem_inputsBelow hb)
    obtain ⟨-, a', haE, haf, -⟩ := ha
    obtain ⟨-, b', hbE, hbf, -⟩ := hb
    exact h.eq_of_index ha' hb' haf ((hE haE hbE).symm ▸ hbf)
  afterRun F _ := Or.inr ⟨F, RootSet.isComap_id_iff.2 rfl⟩

end ReachesSteps

end SatakeTheory
