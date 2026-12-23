import Canon.Lemmas.MainEquivalence.ChainPoles.TorsorMoves
import Canon.Lemmas.SatakeTheory.PointFibre.Functions
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# Moves of a chain near some of its points

The last bundle of a chain is a modification of the first one.  On a disc that lies in that of the
chain, frames of the two bundles differ by a point of the group off the points.  These moves are
those of any part of the chain with all the steps near the disc.

## Main definitions and results

* `MainEquivalence.IsChainMove`: the moves from the last bundle of a chain to the first.
* `MainEquivalence.HasNearSteps`: parts of an operation with all the steps near their labels.
* `MainEquivalence.isChainMove_iff`: moves of parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.ChainPoint
open LanglandsStatement.FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace MainEquivalence

section Operations

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- A part of an operation **has all the steps near its labels**: the labels of the whole in the
clusters of its labels are labels of the part, and their steps are steps of the part. -/
structure HasNearSteps (o : ρ ⟶ σ) : Prop where
  mem_range {i j} : (colour ρ).cluster j (labelMap o i) → j ∈ Set.range (labelMap o)
  mem_inputsBelow {a i} : a ∈ heckeInputs ρ → Reaches ρ a (labelMap o i) → a ∈ inputsBelow o

variable {o : ρ ⟶ σ} (ho : HasNearSteps o) (h : (colour ρ).isHecke = true)
  (h' : (colour σ).isHecke = true)

include ho

/-- The last node restricts to the lift of the last node. -/
theorem HasNearSteps.end_le_lift :
    (endNode h).around Set.univ ≤ ((endNode h').around Set.univ).lift o := by
  refine ⟨Set.subset_univ _, fun _ hj _ => hj.elim, fun a ha j hj hn => (ha ?_).elim⟩
  obtain ⟨_, ⟨i, -, rfl⟩, hi⟩ := hn
  obtain ⟨l, rfl⟩ := ho.mem_range hi
  refine ⟨fun h => ?_, fun h => ChainNode.inputs_subset _ h⟩
  obtain ⟨ha', a', -, haf, hag⟩ := ho.mem_inputsBelow h hj
  exact Or.inl ⟨ha', a', mem_heckeInputs_pre ha' haf hag, haf, hag⟩

/-- The punctured node restricts to the lift of the punctured node. -/
theorem HasNearSteps.off_le_lift :
    (endNode h).offPoints Set.univ ≤ ((endNode h').offPoints Set.univ).lift o := by
  have key : ∀ j, Near ρ (labelMap o '' Set.univ) j → j ∈ labelMap o '' Set.univ := by
    rintro j ⟨_, ⟨i, -, rfl⟩, hi⟩
    exact Set.image_univ ▸ ho.mem_range hi
  exact ⟨Set.subset_univ _, fun j _ hj => key j hj, fun _ _ j _ hj => key j hj⟩

end Operations

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The first node restricts to the punctured one. -/
theorem start_le_off {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true) :
    (startNode h).around Set.univ ≤ (endNode h).offPoints Set.univ :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- The point `b` of the group is **a move from the last bundle of a chain to the first** on the
disc `D`, off its points. -/
def IsChainMove (C : ChainPoint.{u, u + 1} X G) {D : PuncturedDiscData X}
    (ψ : C.algebra ⟶ D.algebra) (b : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ G) :
    Prop :=
  ∃ (h : (colour C.operation).isHecke = true)
    (f : ((startNode h).around Set.univ).disc C.points ⟶ D)
    (f' : ((endNode h).offPoints Set.univ).disc C.points ⟶ allPunctured D),
    f.map = ψ ∧ f'.map = ψ ∧ IsTorsorMove (C.restrict (start_le_off h))
      (C.restrict ((endNode h).around_le_offPoints Set.univ)) (functionsTestHom X (puncture D))
      (functionsTestHom X f) (functionsTestHom X f) (functionsTestHom X f') b

variable {A B : ChainPoint.{u, u + 1} X G}

/-- The bundles of a part map to those of the whole. -/
def partTorsor (m : ChainPoint.Hom A B) {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n ≤ n'.lift m.operation) {f : n.disc A.points ⟶ n'.disc B.points} (hf : f.map = m.map) :
    MapOver (functionsTestHom X f) (B.torsor n') (A.torsor n) :=
  (m.torsor n').compOver (A.restrict h) (functionsTestHom_comp _ _ _
    ((Category.id_comp _).trans hf.symm))

theorem partTorsor_natural (m : ChainPoint.Hom A B) {n N : ChainNode A.operation}
    {n' N' : ChainNode B.operation} (h : n ≤ n'.lift m.operation) (h' : N ≤ N'.lift m.operation)
    {f : n.disc A.points ⟶ n'.disc B.points} (hf : f.map = m.map)
    {f' : N.disc A.points ⟶ N'.disc B.points} (hf' : f'.map = m.map) (hn : n ≤ N) (hn' : n' ≤ N') :
    (B.restrict hn').hom ≫ (partTorsor m h hf).hom =
      (partTorsor m h' hf').hom ≫ (A.restrict hn).hom := by
  change (B.restrict hn').hom ≫ (m.torsor n').hom ≫ (A.restrict h).hom =
    ((m.torsor N').hom ≫ (A.restrict h').hom) ≫ (A.restrict hn).hom
  rw [← Category.assoc, m.naturality, Category.assoc, Category.assoc, A.restrict_trans,
    A.restrict_trans]

/-- Two ways to restrict agree if the maps of algebras do. -/
theorem functionsTestHom_comp_eq {D D₁ D₂ D' : PuncturedDiscData X} (f₁ : D ⟶ D₁)
    (g₁ : D₁ ⟶ D') (f₂ : D ⟶ D₂) (g₂ : D₂ ⟶ D') (h : f₁.map ≫ g₁.map = f₂.map ≫ g₂.map) :
    functionsTestHom X g₁ ≫ functionsTestHom X f₁ =
      functionsTestHom X g₂ ≫ functionsTestHom X f₂ :=
  (functionsTestHom_comp f₁ g₁ (f₁ ≫ g₁) rfl).trans
    (functionsTestHom_comp f₂ g₂ (f₁ ≫ g₁) h.symm).symm

/-- **The moves of a chain near some points are those of a part** with all the steps near these
points. -/
theorem isChainMove_iff (m : ChainPoint.Hom A B) (hm : HasNearSteps m.operation)
    (hA : ∀ a b, ¬ Precedes A.operation a b) {D : PuncturedDiscData X} {ψ : B.algebra ⟶ D.algebra}
    (hB : (colour B.operation).isHecke = true)
    {f : ((startNode hB).around Set.univ).disc B.points ⟶ D} (hf : f.map = ψ)
    {f' : ((endNode hB).offPoints Set.univ).disc B.points ⟶ allPunctured D} (hf' : f'.map = ψ)
    {b : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ G} :
    IsChainMove A (m.map ≫ ψ) b ↔ IsChainMove B ψ b := by
  have hA' : (colour A.operation).isHecke = true := m.operation.post.hecke_of_meets
    m.operation.map_root hB
  let g : ((startNode hA').around Set.univ).disc A.points ⟶
      ((startNode hB).around Set.univ).disc B.points :=
    ChainNode.discHom A.disjoint (start_le_lift hA' hB hA m.operation) ≫
      liftDiscHom m.operation m.map m.points_eq _
  let g' : ((endNode hA').offPoints Set.univ).disc A.points ⟶
      ((endNode hB).offPoints Set.univ).disc B.points :=
    ChainNode.discHom A.disjoint (hm.off_le_lift hA' hB) ≫
      liftDiscHom m.operation m.map m.points_eq _
  let g₁ : ((endNode hA').around Set.univ).disc A.points ⟶
      ((endNode hB).around Set.univ).disc B.points := g
  have hg : g.map = m.map := Category.id_comp _
  have hg₁ : g₁.map = m.map := Category.id_comp _
  have hg' : g'.map = m.map := Category.id_comp _
  have h₀ := start_le_lift hA' hB hA m.operation
  have h₁ := hm.end_le_lift hA' hB
  have h' := hm.off_le_lift hA' hB
  have n₀ := partTorsor_natural m h₀ h' hg hg' (start_le_off hA') (start_le_off hB)
  have n₁ := partTorsor_natural m h₁ h' hg₁ hg' ((endNode hA').around_le_offPoints Set.univ)
    ((endNode hB).around_le_offPoints Set.univ)
  have key := isTorsorMove_iff (b := b) (d := functionsTestHom X (puncture D))
    (z₀ := functionsTestHom X f) (z₁ := functionsTestHom X f) (z := functionsTestHom X f')
    (partTorsor m h₀ hg) (partTorsor m h₁ hg₁) (partTorsor m h' hg') n₀ n₁
    (functionsTestHom_comp_eq _ _ _ _ ((Category.id_comp _).trans
      (hf'.trans (hf.symm.trans (Category.comp_id _).symm))))
    (functionsTestHom_comp_eq _ _ _ _ ((Category.id_comp _).trans
      (hf'.trans (hf.symm.trans (Category.comp_id _).symm))))
  have e : functionsTestHom X f ≫ functionsTestHom X g = functionsTestHom X (g ≫ f) :=
    functionsTestHom_comp _ _ _ rfl
  have e' : functionsTestHom X f' ≫ functionsTestHom X g' = functionsTestHom X (g' ≫ f') :=
    functionsTestHom_comp _ _ _ rfl
  rw [e, e'] at key
  constructor
  · rintro ⟨_, fA, fA', hfA, hfA', h⟩
    obtain rfl : fA = g ≫ f := PuncturedDiscData.Hom.ext (hfA.trans (by rw [← hf, ← hg]; rfl))
    obtain rfl : fA' = g' ≫ f' := PuncturedDiscData.Hom.ext (hfA'.trans (by rw [← hf', ← hg']; rfl))
    exact ⟨hB, f, f', hf, hf', key.2 h⟩
  · rintro ⟨_, fB, fB', hfB, hfB', h⟩
    obtain rfl : fB = f := PuncturedDiscData.Hom.ext (hfB.trans hf.symm)
    obtain rfl : fB' = f' := PuncturedDiscData.Hom.ext (hfB'.trans hf'.symm)
    exact ⟨hA', g ≫ fB, g' ≫ fB', by rw [← hf, ← hg]; rfl, by rw [← hf', ← hg']; rfl, key.1 h⟩

end MainEquivalence
end
