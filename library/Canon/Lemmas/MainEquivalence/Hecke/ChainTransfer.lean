import Canon.Lemmas.MainEquivalence.Hecke.ChainClasses
import Canon.Lemmas.SatakeTheory.Factorisation.InputParts

/-!
# Maps of chains keep the classes at a point

A map of chains on discs goes to a part of the operation.  Near a point of the part the two chains
have the same first and last bundles, so that they have the same classes there.

## Main results

* `SatakeTheory.MainEquivalence.hasDiscClass_iff_of_hom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation
open SatakeTheory.PointFibre (puncture allPunctured)

namespace SatakeTheory.MainEquivalence

section Nodes

variable {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) (hρ : (colour ρ).isHecke = true)
  (hσ : (colour σ).isHecke = true)

/-- The start restricts to the lift of the start of a part. -/
private theorem startNode_le_lift (hp : ∀ a b, ¬ Precedes ρ a b) :
    aroundAll (ChainPoint.startNode hρ) ∅ ≤ (aroundAll (ChainPoint.startNode hσ) ∅).lift f := by
  refine ⟨Set.subset_univ _, fun _ hj => hj.elim, fun a ha => absurd (iff_of_false id ?_) ha⟩
  rintro (⟨-, _, hx, -⟩ | ha)
  · exact hx
  · exact (predecessors_eq_empty hp _).subset ha

variable (hn : ∀ j, Near ρ (Set.range (labelMap f)) j → j ∈ Set.range (labelMap f))
include hn

/-- The node where all labels are punctured restricts to the lift of the one of a part that consists
of whole clusters. -/
private theorem topNode_le_lift : topNode hρ ≤ (topNode hσ).lift f := by
  have h {j : Label ρ} (hj : Near ρ (labelMap f '' Set.univ) j) : j ∈ labelMap f '' Set.univ :=
    Set.image_univ ▸ hn j (Set.image_univ ▸ hj)
  exact ⟨Set.subset_univ _, fun _ _ => h, fun _ _ _ _ => h⟩

/-- The end restricts to the lift of the end of a part with all inputs that reach it. -/
private theorem endNode_le_lift
    (hi : ∀ a ∈ heckeInputs ρ, ∀ i, Reaches ρ a (labelMap f i) → a ∈ inputsBelow f) :
    aroundAll (ChainPoint.endNode hρ) ∅ ≤ (aroundAll (ChainPoint.endNode hσ) ∅).lift f := by
  refine ⟨Set.subset_univ _, fun _ hj => hj.elim, fun a ha j hj h => absurd ⟨fun h' => ?_,
    fun h' => ((aroundAll (ChainPoint.endNode hσ) ∅).lift f).inputs_subset h'⟩ ha⟩
  obtain ⟨i, rfl⟩ := hn j (Set.image_univ ▸ h)
  obtain ⟨hk, b, -, hb, hb'⟩ := hi a h' i hj
  exact Or.inl ⟨hk, b, mem_heckeInputs_pre hk hb hb', hb, hb'⟩

end Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **Maps of chains keep the classes** at a point of the part, if it consists of whole clusters and
has all inputs that reach it. -/
theorem hasDiscClass_iff_of_hom {A B : ChainPoint.{u, u + 1} X G} (f : A ⟶ B)
    (hA : (colour A.operation).isHecke = true) (hB : (colour B.operation).isHecke = true)
    (hp : ∀ a b, ¬ Precedes A.operation a b)
    (hn : ∀ j, Near A.operation (Set.range (labelMap (ChainPoint.Hom.operation f))) j →
      j ∈ Set.range (labelMap (ChainPoint.Hom.operation f)))
    (hi : ∀ a ∈ heckeInputs A.operation, ∀ i,
      Reaches A.operation a (labelMap (ChainPoint.Hom.operation f) i) →
        a ∈ inputsBelow (ChainPoint.Hom.operation f))
    {R : CommAlgCat.{u} k} {φ : B.algebra ⟶ R} {ψ : A.algebra ⟶ R}
    (hφ : ChainPoint.Hom.map f ≫ φ = ψ) {x : testScheme R ⟶ X}
    (hx : ∃ i, testHom φ ≫ B.points i = x) {c : PointClass G x} :
    HasDiscClass A hA ψ c ↔ HasDiscClass B hB φ c := by
  have h₀ := startNode_le_lift (ChainPoint.Hom.operation f) hA hB hp
  have h' := topNode_le_lift (ChainPoint.Hom.operation f) hA hB hn
  have h₁ := endNode_le_lift (ChainPoint.Hom.operation f) hA hB hn hi
  have key {d₀ d' d₁ e₀ e' e₁} := hasRelativeClass_restrict_iff f
    (le_topNode hA (ChainPoint.startNode hA) ∅) (le_topNode hA (ChainPoint.endNode hA) ∅)
    (le_topNode hB (ChainPoint.startNode hB) ∅) (le_topNode hB (ChainPoint.endNode hB) ∅) h₀ h' h₁
    (i := puncture (pointDisc x)) (d₀ := d₀) (d' := d') (d₁ := d₁) (e₀ := e₀)
    (e' := e') (e₁ := e₁) (c := c)
  constructor
  · rintro ⟨e₀, e', e₁, ⟨he₀, he', he₁⟩, h⟩
    have hq (q : testScheme R ⟶ X) (hq : q ∈ ({x} : Finset (testScheme R ⟶ X))) :
        ∃ p ∈ ChainNode.pointsAt B.points Set.univ, testHom φ ≫ p = q :=
      have ⟨i, hi⟩ := hx
      ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩, hi.trans (Finset.mem_singleton.1 hq).symm⟩
    let d (n : ChainNode B.operation) : (aroundAll n ∅).disc B.points ⟶ pointDisc x :=
      { map := φ
        exists_eq := hq
        mem_punctured := fun _ h =>
          have ⟨_, h, _⟩ := (ChainNode.mem_pointsAt _).1 h
          h.elim }
    let d' : (topNode hB).disc B.points ⟶ allPunctured (pointDisc x) :=
      { map := φ
        exists_eq := hq
        mem_punctured := fun _ h => by
          obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 h
          have := e'.mem_punctured _ ((ChainNode.mem_pointsAt _).2
            ⟨labelMap (ChainPoint.Hom.operation f) i, trivial, rfl⟩)
          rwa [he', ← hφ, PuncturedDiscData.testHom_comp, Category.assoc, ← f.points_eq i] at this }
    exact ⟨d _, d', d _, ⟨rfl, rfl, rfl⟩, (key (Category.comp_id _) (Category.comp_id _)
      (hφ.trans he₀.symm) (hφ.trans he'.symm) (hφ.trans he₁.symm)).1 h⟩
  · rintro ⟨d₀, d', d₁, ⟨hd₀, hd', hd₁⟩, h⟩
    have e {m : ChainNode A.operation} {n : ChainNode B.operation}
        (h : m ≤ n.lift (ChainPoint.Hom.operation f)) {D : PuncturedDiscData X}
        (d : n.disc B.points ⟶ D) :
        ∃ e : m.disc A.points ⟶ D, ChainPoint.Hom.map f ≫ d.map = e.map :=
      ⟨ChainNode.discHom A.disjoint h ≫ ChainPoint.liftDiscHom _ _ f.points_eq n ≫ d,
        (Category.id_comp _).symm⟩
    obtain ⟨e₀, he₀⟩ := e h₀ d₀
    obtain ⟨e', he'⟩ := e h' d'
    obtain ⟨e₁, he₁⟩ := e h₁ d₁
    exact ⟨e₀, e', e₁, ⟨he₀.symm.trans (hd₀ ▸ hφ), he'.symm.trans (hd' ▸ hφ),
      he₁.symm.trans (hd₁ ▸ hφ)⟩, (key ((Category.comp_id _).trans (hd₀.trans hd'.symm))
        ((Category.comp_id _).trans (hd₁.trans hd'.symm)) he₀ he' he₁).2 h⟩

end SatakeTheory.MainEquivalence

end
