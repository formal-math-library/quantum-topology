import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Completeness

/-!
# The classifying diagram of a quasicategory is complete

The core of the maps out of a simplex consists of the maps whose values at the vertices lie in the
core, so the classifying diagram is the classification relative to the core.

## Main results

* `Canon.isCompleteNFoldSegalSpace_classifyingDiagram`
* `Canon.SymmetricMonoidalQuasicategory.isCompleteNFoldSegalSpace_classifyingGamma`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- The maps pinned to the core are the core of the maps. -/
theorem pinnedMaps_core_eq (K S : SSet.{u}) [SSet.Quasicategory S] :
    pinnedMaps S.core K = SSet.core ((ihom K).obj S) := by
  refine le_antisymm ?_ fun m s hs ↦ (mem_pinnedMaps_iff _ _ _).2 fun p ↦
    SSet.core_le_preimage (evalVertex p S) m hs
  suffices h : SSet.Subcomplex.range (curry (uncurry (pinnedMaps S.core K).ι)) ≤
      SSet.core ((ihom K).obj S) from fun m x hx ↦ h m ⟨⟨x, hx⟩, by rw [curry_uncurry]; rfl⟩
  refine SSet.range_le_core_ihom _ fun k c ↦ ?_
  have h := (mem_pinnedMaps_iff _ _ _).1 c.2 k
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (h (𝟙 _))
  rw [op_id, Functor.map_id_apply]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (comp_evalVertex (pinnedMaps S.core K).ι k) (op ⦋1⦌)) c
  refine e.trans (congrArg ((uncurry (pinnedMaps S.core K).ι).app _) (Prod.ext ?_ rfl))
  exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) k) (Subsingleton.elim _ _)

/-- The classifying diagram of a quasicategory is a complete Segal space. -/
theorem isCompleteNFoldSegalSpace_classifyingDiagram (S : SSet.{u}) [SSet.Quasicategory S] :
    (classifyingDiagram S).IsCompleteNFoldSegalSpace := by
  have hS := SSet.hasEquivalenceHornFillers (S := S)
  have := SSet.kanComplex_core hS
  have hK : ∀ k, SSet.KanComplex ((classifyingDiagram S).obj k) := fun k ↦ by
    have h := kanComplex_pinnedMaps hS le_rfl (SSet.stdSimplex.obj (k.unop 0))
    rw [pinnedMaps_core_eq] at h
    exact h
  have key : ∀ (i : Fin 1) (k : MultiSimplex 1),
      ((classifyingDiagram S).direction i k).IsCompleteSegalSpace := by
    intro i k
    obtain rfl : i = 0 := Subsingleton.elim _ _
    let F : pinnedDiagram S.core ⟶ (classifyingDiagram S).direction 0 k :=
      { app := fun b ↦ SSet.Subcomplex.lift (pinnedMaps S.core _).ι (by
          rintro m _ ⟨x, rfl⟩
          exact (pinnedMaps_core_eq _ S).le _ x.2)
        naturality := fun b c g ↦ rfl }
    refine (isCompleteSegalSpace_pinnedDiagram_core hS).of_levelwise (F := F) (fun b ↦ ?_)
      fun _ ↦ hK _
    have : IsIso (F.app b) :=
      ⟨SSet.Subcomplex.lift (SSet.core _).ι (by
        rintro m _ ⟨x, rfl⟩
        exact (pinnedMaps_core_eq _ S).ge _ x.2), rfl, rfl⟩
    exact IsWeakEquivalence.of_isIso _
  refine ⟨⟨⟨hK, fun i k ↦ (key i k).toIsSegalSpace⟩, fun i k _ ↦ ?_⟩, fun i k _ ↦ key i k⟩
  have : IsIso (MultiSimplicialSpace.toZeroAbove i k) := (isIso_pi_iff _).2 fun l ↦ by
    have hl : ¬ i < l := by simp [Subsingleton.elim i l]
    rw [MultiSimplicialSpace.toZeroAbove, dif_neg hl]
    exact (eqToIso (if_neg hl).symm).isIso_hom
  exact IsWeakEquivalence.of_isIso _

/-- The levels of the classifying diagram of a symmetric monoidal quasicategory are complete Segal
spaces. -/
theorem SymmetricMonoidalQuasicategory.isCompleteNFoldSegalSpace_classifyingGamma
    (S : SymmetricMonoidalQuasicategory.{u}) (k : SegalGamma) :
    MultiSimplicialSpace.IsCompleteNFoldSegalSpace (n := 1)
      ((classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram)).levels.obj k) := by
  have := S.isQuasicategory k
  have h := isCompleteNFoldSegalSpace_classifyingDiagram (S.diagram.obj k)
  let F : classifyingDiagram (S.diagram.obj k) ⟶
      (classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram)).levels.obj k :=
    { app := fun v ↦ 𝟙 ((classifyingDiagram (S.diagram.obj k)).obj v)
      naturality := fun v w g ↦ ?_ }
  · exact h.of_levelwise (F := F) (fun v ↦ IsWeakEquivalence.id _) fun v ↦ h.isKan v
  · dsimp [classifyingGamma]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (NatTrans.congr_app
      ((congrArg classifyingDiagramFunctor.map (S.diagram.map_id k)).trans
        (classifyingDiagramFunctor.map_id _)) v)).symm

end Canon
