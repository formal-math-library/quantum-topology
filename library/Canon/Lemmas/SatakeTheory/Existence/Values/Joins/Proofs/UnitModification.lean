import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts

/-!
# Trivial modification from the agreement of two bundles

A point of the Beilinson–Drinfeld Grassmannian has trivial modification as soon as its two bundles
agree.

## Main results

* `LanglandsTheory.UnitLocus.isTrivialModification_of_cutsExtend`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (le_topNode)

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {C : RootedGrassmannianPoint k H X n}

/-- **A point whose bundles agree has trivial modification.** -/
theorem isTrivialModification_of_nodesAgree
    {d : ((ChainPoint.endNode C.isHecke).around Set.univ).disc C.point.chain.points ⟶
      ((ChainPoint.startNode C.isHecke).around Set.univ).disc C.point.chain.points}
    (hd : d.map = 𝟙 _) (h : NodesAgree C.point.chain (startNode_le_offPoints C)
      ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) d) :
    IsTrivialModification C := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨d', hd'⟩ := exists_discHom C.point.chain.points
    (n₀ := (ChainPoint.endNode C.isHecke).around Set.univ)
    (n₁ := (ChainPoint.startNode C.isHecke).around Set.univ) rfl rfl
  let h₀ := startNode_le_offPoints C
  let h₁ := (ChainPoint.endNode C.isHecke).around_le_offPoints
    (Set.univ : Set (FactorisationOperation.Label C.point.chain.operation))
  have e₁ : functionsTestHom X d' ≫ functionsTestHom X d = 𝟙 _ :=
    (ChainPoint.functionsTestHom_comp d d' (𝟙 _) (by rw [hd, hd']; exact Category.comp_id _)).trans
      ((congrArg testHom (PuncturedDiscData.functionsFunctor.map_id _)).trans
        (PuncturedDiscData.testHom_id _))
  have e₂ : functionsTestHom X (ChainNode.discHom C.point.chain.disjoint h₁) ≫
      functionsTestHom X d' =
        functionsTestHom X (ChainNode.discHom C.point.chain.disjoint h₀) :=
    ChainPoint.functionsTestHom_comp d' (ChainNode.discHom C.point.chain.disjoint h₁) _ (by
      rw [hd']; exact Category.id_comp _)
  refine ⟨functionsTestHom X d' ≫ C.frame ≫ t.hom, ChainMoves.sectionAt h₀ C.frame C.frame_proj,
    ?_, ⟨ChainMoves.sectionAt_proj h₀ _ _, ChainMoves.sectionAt_restrict h₀ _ _⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, t.isPullback.w, ← Category.assoc C.frame, C.frame_proj]
    exact (congrArg (functionsTestHom X d' ≫ ·) (Category.id_comp _)).trans e₁
  · rw [← ht, ← Category.assoc, ChainMoves.sectionAt_restrict, ← Category.assoc _ _ (_ ≫ t.hom), e₂]
    exact Category.assoc _ _ _

/-- **A point whose bundles at the cuts agree has trivial modification.** -/
theorem isTrivialModification_of_cutsExtend [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : RootedGrassmannianPoint k H X n}
    (h : CutsExtend C.point.chain (ChainPoint.startNode C.isHecke)
      (ChainPoint.endNode C.isHecke)) : IsTrivialModification C := by
  let A := C.point.chain
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨T, hT⟩ := exists_finset_nodesAgree A
    (n₀ := (ChainPoint.startNode C.isHecke).around Set.univ)
    (n₁ := (ChainPoint.endNode C.isHecke).around Set.univ) (startNode_le_offPoints C)
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) rfl rfl rfl
  have hsub : Set.univ ⊆ labelMap (𝟙 A.operation) '' Set.univ :=
    fun j _ => ⟨j, trivial, labelMap_id j⟩
  have h0 := (hT A (𝟙 A) (le_topNode C.isHecke _ ∅) (le_topNode C.isHecke _ ∅) d hd
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    ((le_topNode C.isHecke (ChainPoint.endNode C.isHecke) Set.univ).trans
      (ChainNode.lift_id _).ge) rfl rfl rfl hsub).1 h
  exact isTrivialModification_of_nodesAgree hd ((hT A (𝟙 A) _ _ d hd (ChainNode.lift_id _).ge
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge rfl rfl rfl hsub).2 h0)

end LanglandsTheory.UnitLocus

end
