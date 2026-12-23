import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourChain
import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourCover
import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueMorphisms

/-!
# Joining steps in different clusters

Let a map from an operation to a part reach all labels and all Hecke inputs, and let inputs that
become one lie in different clusters.  Near a cluster the steps are then those of the part.  So
chains over the operation are those over the part at points that agree and are disjoint as those of
the operation, and morphisms between them are morphisms over the part.

## Main definitions and results

* `SatakeTheory.JoinsApart`: inputs that become one lie in different clusters.
* `SatakeTheory.joinsApart_toOutputPart`: merging steps that never lie in one cluster.
* `SatakeTheory.JoinsApart.isCoveredByParts`: the part covers the cuts of the whole.
* `SatakeTheory.JoinsApart.existsUnique_chainHom`: morphisms of chains.
* `SatakeTheory.JoinsApart.exists_chain`: the chain over the whole.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsTheory

namespace SatakeTheory

section Operations

variable {ρ ρ' : FactorisationOperation.{w}}

/-- A map to a part that reaches all labels and all Hecke inputs and makes inputs one only when they
lie in different clusters. -/
structure JoinsApart (f : ρ ⟶ ρ') : Prop where
  /-- All labels are reached. -/
  surjective : Function.Surjective (labelMap f)
  /-- Every Hecke input goes to a Hecke input of the part. -/
  subset_inputsBelow : heckeInputs ρ ⊆ inputsBelow f
  /-- Inputs that become one have no cluster in common. -/
  eq_of_meets : ∀ {a b a' i}, FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a →
    FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b → f.pre.index a = some a' →
      f.pre.index b = some a' → a = b

/-- Steps that never lie in one cluster are joined apart when all of them become one. -/
theorem joinsApart_toOutputPart {ρ : FactorisationOperation.{u + 1}}
    (h : ∀ {i a b}, FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a →
      FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b → a = b) :
    JoinsApart (Hecke.toOutputPart ρ) where
  surjective i := ⟨i, Hecke.labelMap_toOutputPart ρ i⟩
  subset_inputsBelow := (Hecke.inputsBelow_toOutputPart ρ).ge
  eq_of_meets ha hb _ _ := h ha hb

namespace JoinsApart

variable {f : ρ ⟶ ρ'} (h : JoinsApart f)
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

/-- The map between operations with other names. -/
theorem of_eq {σ σ' : FactorisationOperation.{w}} (e : σ = ρ) (e' : ρ' = σ') {g : σ ⟶ σ'}
    (hg : g = eqToHom e ≫ f ≫ eqToHom e') : JoinsApart g := by
  subst e e'
  obtain rfl : g = f := hg.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact h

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
      (fun e => hne (h.eq_of_meets hm hbm haf (e ▸ hbf))) ⟨i, hlt⟩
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

end JoinsApart

end Operations

namespace JoinsApart

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Morphisms of chains over the part** come from unique ones over the whole. -/
theorem existsUnique_chainHom {A B U : ChainPoint.{u, w} X (hopfGroup k H)} {p : B ⟶ U}
    [IsIso (ChainPoint.Hom.map p)] (h : JoinsApart (ChainPoint.Hom.operation p))
    (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra) {g : A ⟶ U}
    (ho : o ≫ ChainPoint.Hom.operation p = ChainPoint.Hom.operation g)
    (hφ : φ ≫ ChainPoint.Hom.map p = ChainPoint.Hom.map g) :
    ∃! χ : A ⟶ B, ChainPoint.Hom.operation χ = o ∧ ChainPoint.Hom.map χ = φ ∧ χ ≫ p = g := by
  have hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i) := by
    intro i
    obtain ⟨j, rfl⟩ := h.surjective i
    refine (cancel_epi (testHom (ChainPoint.Hom.map p))).1 ?_
    rw [← ChainPoint.Hom.points_eq p j, ChainPoint.Hom.points_eq g j, ← hφ, ← ho, labelMap_comp,
      PuncturedDiscData.testHom_comp, Category.assoc]
  by_cases hB : (colour B.operation).isHecke = true
  · have hid : IsIso (ChainPoint.Hom.map (𝟙 U)) := inferInstanceAs (IsIso (𝟙 U.algebra))
    obtain ⟨χ, h₁, h₂, h₃, -⟩ := exists_chainHom_of_parts (u := p) (v := p) (pu := 𝟙 U)
      (py := 𝟙 U) rfl hB (h.isHecke_eq.trans hB) id h.surjective (fun i => ⟨i, labelMap_id i⟩)
      h.isCoveredByParts o φ hp ho ho hφ hφ rfl
    exact ⟨χ, ⟨h₁, h₂, h₃⟩, fun χ' h' => chainHom_eq_of_comp_eq p hB (h.isHecke_eq.trans hB)
      h.surjective (h'.1.trans h₁.symm) (h'.2.1.trans h₂.symm) (h'.2.2.trans h₃.symm)⟩
  · exact ⟨⟨o, φ, hp, fun N => absurd N.isHecke hB, fun {N _} _ => absurd N.isHecke hB⟩,
      ⟨rfl, rfl, ChainPoint.Hom.ext' ho hφ fun N => absurd N.isHecke fun h' =>
        hB (h.isHecke_eq.symm.trans h')⟩, fun χ' h' => ChainPoint.Hom.ext' h'.1 h'.2.1 fun N =>
          absurd N.isHecke hB⟩

variable [Algebra.FinitePresentation k H]

/-- **Chains over the part at points that agree and are disjoint as those of the whole** come from
chains over the whole. -/
theorem exists_chain {ρ : FactorisationOperation.{w}} {Y : ChainPoint.{u, w} X (hopfGroup k H)}
    {f : ρ ⟶ Y.operation} (h : JoinsApart f)
    (hf : ∀ i j, labelMap f i = labelMap f j → Y.points i = Y.points j)
    (hY : ∀ i j, ¬ (colour ρ).cluster (labelMap f i) (labelMap f j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (Y.points i).left) (𝟙 _) (Y.points j).left) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H)) (eP : P.operation = ρ)
      (eA : P.algebra = Y.algebra) (c : P ⟶ Y), ChainPoint.Hom.operation c = eqToHom eP ≫ f ∧
        ChainPoint.Hom.map c = eqToHom eA := by
  let e := Function.surjInv h.surjective
  have he : ∀ l, labelMap f (e l) = l := Function.surjInv_eq h.surjective
  let x : Label ρ → (testScheme Y.algebra ⟶ X) := fun j => Y.points (e j)
  have hx : IsClusterDisjoint X (colour ρ) x := fun i j hij =>
    hY (e i) (e j) (by rwa [he, he])
  have hp : ∀ i, Y.points i = testHom (𝟙 Y.algebra) ≫ x (labelMap f i) := fun i => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact hf _ _ (he _).symm
  by_cases hc : (colour ρ).isHecke = true
  · obtain ⟨P, eP, eA, c, hc, hm⟩ := exists_chain_after f (𝟙 _) hp hx hc (h.isHecke_eq.trans hc)
      h.surjective fun n i => (exists_cut_of_isCoveredByParts h.isCoveredByParts n i).elim id id
    exact ⟨P, eP, eA, c, hc, hm.trans (Category.comp_id _)⟩
  · obtain ⟨t⟩ : Nonempty (∀ n : ChainNode ρ, SchemeTorsor (hopfGroup k H)
        (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))) :=
      ⟨fun n => absurd n.isHecke hc⟩
    have hc' : ¬ (colour Y.operation).isHecke = true := fun h' => hc (h.isHecke_eq.symm.trans h')
    exact ⟨⟨ρ, Y.algebra, x, hx, t, fun {n _} _ => absurd n.isHecke hc,
        fun n => absurd n.isHecke hc, fun {n _ _} _ _ => absurd n.isHecke hc⟩, rfl, rfl,
      ⟨f, 𝟙 _, hp, fun n => absurd n.isHecke hc', fun {n} _ => absurd n.isHecke hc'⟩,
      (Category.id_comp f).symm, rfl⟩

end JoinsApart

end SatakeTheory

end
