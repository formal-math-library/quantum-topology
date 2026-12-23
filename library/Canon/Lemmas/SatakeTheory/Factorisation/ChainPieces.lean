import Canon.Lemmas.SatakeTheory.Factorisation.DiscCover
import Canon.Lemmas.SatakeTheory.Factorisation.InputParts
import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts

/-!
# The punctured disc of a node in pieces

Over an operation in which no Hecke input precedes another, at points disjoint for different
clusters, the punctured disc of a node is covered without overlaps by those of the nodes that it
leaves in the parts of the inputs.

## Main results

* `SatakeTheory.Factorisation.isPieces_partDiscs`
* `SatakeTheory.Factorisation.isPieces_chainDiscs`: the same for morphisms of chains to parts.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

/-- Pieces moved along isomorphisms are pieces. -/
theorem IsPieces.comp_iso {B : Scheme.{u}} {Y : Over B} {α : Type} {V V' : α → Over B}
    {j : ∀ a, V a ⟶ Y} (hj : IsPieces j) (e : ∀ a, V' a ⟶ V a) [∀ a, IsIso (e a)] :
    IsPieces fun a => e a ≫ j a where
  isOpenImmersion a := by
    have := hj.isOpenImmersion a
    have : IsIso (e a).left := inferInstanceAs (IsIso ((Over.forget B).map (e a)))
    exact inferInstanceAs (IsOpenImmersion ((e a).left ≫ (j a).left))
  covers y := by
    obtain ⟨a, z, rfl⟩ := hj.covers y
    refine ⟨a, (inv (e a)).left z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsIso.inv_hom_id_assoc]
  eq_of_apply_eq {a b z z'} h := hj.eq_of_apply_eq (z := (e a).left z) (z' := (e b).left z')
    (by simpa [Over.comp_left, Scheme.Hom.comp_apply] using h)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Discs

variable {ρ : FactorisationOperation.{w}} (hρ : ∀ a b, ¬ Precedes ρ a b)
  {P : heckeInputs ρ → FactorisationOperation.{w}} {f : ∀ a, ρ ⟶ P a}
  (h : ∀ a, IsInputPart (f a) a.1) {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  (hx : IsClusterDisjoint X (colour ρ) x)

include hρ hx in
/-- **The punctured disc of a node is in pieces the discs of the nodes over its nodes in the
parts.** -/
theorem isPieces_partDiscs (n : ChainNode ρ) :
    IsPieces fun a => functionsTestHom X
      (ChainNode.discHom hx ((h a).le_lift_partNode hρ n)) := by
  classical
  have hs : ∀ q, q ∈ ChainNode.pointsAt x n.support ↔
      ∃ a, q ∈ ChainNode.pointsAt x (((h a).partNode n).lift (f a)).support := fun q => by
    refine ⟨fun hq => ?_, fun ⟨a, hq⟩ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt x).1 hq
      obtain ⟨a, l, rfl⟩ := exists_mem_range h n.isHecke i
      exact ⟨a, (ChainNode.mem_pointsAt x).2 ⟨_, ⟨l, hi, rfl⟩, rfl⟩⟩
    · obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt x).1 hq
      exact (ChainNode.mem_pointsAt x).2 ⟨_, hl, rfl⟩
  have hoff : ∀ a b, a ≠ b →
      ∀ q ∈ ChainNode.pointsAt x (((h a).partNode n).lift (f a)).support,
      ∀ q' ∈ ChainNode.pointsAt x (((h b).partNode n).lift (f b)).support,
        LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) q'.left := fun a b hab q hq q' hq' => by
    obtain ⟨_, ⟨l, -, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt x).1 hq
    obtain ⟨_, ⟨l', -, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt x).1 hq'
    exact hx _ _ fun hc => hab (Subtype.ext ((h a).eq_of_cluster_range hρ (h b) hc))
  have hsub : ∀ a, ChainNode.pointsAt x (((h a).partNode n).lift (f a)).punctured ⊆
      ChainNode.pointsAt x n.punctured := fun a q hq => by
    obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt x).1 hq
    exact (ChainNode.mem_pointsAt x).2 ⟨_, hl, rfl⟩
  refine ⟨fun a => ?_, fun z => ?_, fun {a b z z'} e => ?_⟩
  · exact isOpenImmersion_puncturedPiece hs hoff
      (fun a => ChainNode.discHom hx ((h a).le_lift_partNode hρ n)) (fun _ => rfl) a
  · exact exists_mem_puncturedPiece hs hoff hsub
      (fun a => ChainNode.discHom hx ((h a).le_lift_partNode hρ n)) (fun _ => rfl) z
  · exact eq_of_puncturedPiece_eq hs hoff
      (fun a => ChainNode.discHom hx ((h a).le_lift_partNode hρ n)) (fun _ => rfl) e

end Discs

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A : ChainPoint.{u, w} X G}
  (hρ : ∀ a b, ¬ Precedes A.operation a b)
  {A' : heckeInputs A.operation → ChainPoint.{u, w} X G} (π : ∀ a, A ⟶ A' a)
  (hπ : ∀ a, IsInputPart (ChainPoint.Hom.operation (π a)) a.1)

/-- The disc of the node in a part maps to that of the node. -/
abbrev partDiscMap (n : ChainNode A.operation) (a : heckeInputs A.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj
        (((hπ a).partNode n).disc (A' a).points)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)) :=
  functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation (π a))
      (ChainPoint.Hom.map (π a)) (ChainPoint.Hom.points_eq (π a)) ((hπ a).partNode n)) ≫
    functionsTestHom X (ChainNode.discHom A.disjoint ((hπ a).le_lift_partNode hρ n))

/-- **For morphisms to parts over isomorphisms of algebras the discs of the parts are pieces.** -/
theorem isPieces_chainDiscs [∀ a, IsIso (ChainPoint.Hom.map (π a))] (n : ChainNode A.operation) :
    IsPieces (partDiscMap hρ π hπ n) := by
  have : ∀ a, IsIso (functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation (π a))
      (ChainPoint.Hom.map (π a)) (ChainPoint.Hom.points_eq (π a)) ((hπ a).partNode n))) :=
    fun a =>
      have := LanglandsSpectral.isIso_liftDiscHom (ChainPoint.Hom.operation (π a))
        (ChainPoint.Hom.map (π a)) (ChainPoint.Hom.points_eq (π a)) ((hπ a).partNode n)
      inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
        ((PuncturedDiscData.functionsFunctor.map _).op)))
  exact (isPieces_partDiscs hρ hπ A.disjoint n).comp_iso fun a => functionsTestHom X
    (ChainPoint.liftDiscHom (ChainPoint.Hom.operation (π a)) (ChainPoint.Hom.map (π a))
      (ChainPoint.Hom.points_eq (π a)) ((hπ a).partNode n))

end SatakeTheory.Factorisation
