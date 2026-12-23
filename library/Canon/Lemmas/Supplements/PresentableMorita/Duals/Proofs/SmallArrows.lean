import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallLines
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallModuleAdjoint
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Existence

/-!
# The right adjoints of presheaves on small bimodules with two multiplications

## Main results

* `Supplements.PointedMorita.hasRightAdjointArrow_of_small`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements.PointedMorita

section Diagrams

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

/-- The diagram of an arrow is that of the cell. -/
theorem diagram_eq_cellDiagram {k : ℕ} (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋k⦌ _⦋0⦌) :
    P.diagram h hn x =
      NDelta.overMap (eqToHom (op_injective (op_initFunctor_cellIndex ⦋k⦌)).symm) ≫
        cellDiagram (((P.plainι.app (1 : ℕ)).app
          (op ((cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)))).app _ x) :=
  (P.exists_family_iso_diagrams h hn).choose_spec.choose_spec.2.2.1 k x

end Diagrams

variable {S : PrLModel} {W : SSet.{1}} {w : W ⟶ S.V}

/-- The line of a diagram at the identity is its middle part. -/
theorem lineOver_comp {V : SSet.{1}} (D : NDelta.over.{1} ((initFunctor 2).obj
    ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) ⟶ V) (e : (lastShape 2).obj ⦋1⦌ =
      (initFunctor 2).obj ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) :
    lineOver.{1} ≫ NDelta.overMap (eqToHom e) ≫ D = middleLine D := by
  refine (Category.assoc _ _ _).trans (congrArg (middleOver _ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D) ?_)
  exact (NDelta.overMap_comp _ _).symm.trans (congrArg NDelta.overMap (eqToHom_trans _ _))

/-- **The presheaves on a small bimodule have a right adjoint**, if the carriers at its end are
rigid. -/
theorem hasRightAdjointArrow_of_small (P : PointedMorita S.proj w 2) (h : IsPointing S.proj w)
    (F : PresheafFunctor S.proj S.toPrL) {D : NDelta.over.{1} ((initFunctor 2).obj
      ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) ⟶ CatInftyTimes.{0}}
    (hD : ∀ e, NDelta.IsInertEdge ((NDelta.overProj _).app _ e) →
      IsCoCartesianEdge CatInftyTimes.proj (D.app _ e))
    (hr : HasRigidCarriers smallPointsProj (NDelta.overMap ((initFunctor 2).map endFace) ≫ D))
    (x : (((underlyingSegal (2 + 1)).obj (P.plain.obj (1 : ℕ))).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    (hN : N = (((underlyingSegalCounit (2 + 1)).app (P.plain.obj (1 : ℕ))).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)
    (hND : cellDiagram (((P.plainι.app (1 : ℕ)).app
      (op ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌)))).app _ N) = D ≫ F.functor) :
    HasRightAdjointArrow N := by
  obtain ⟨P₁⟩ := nonempty_pointedMorita (n := 1) h le_rfl
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have hX : lineOver.{1} ≫ P.diagram h one_le_two N = middleLine D ≫ F.functor := by
    rw [P.diagram_eq_cellDiagram h one_le_two, hND, lineOver_comp]
    simp only [middleLine, Category.assoc]
    rfl
  refine P.hasRightAdjointArrow_of_line P₁ h
    (isCompatibleWithColimitsOfShape_of_prLTensor S.isSymmetricMonoidal.isCoCartesianFibration
      S.isEquivalence S.comp_proj small_nDelta_one isSifted_nDelta_one) x hN
    ((congrArg (AreNaturallyEquivalentOver S.proj · _) hX).mpr (.refl _ _)) fun N₁ hN₁ => ?_
  refine P₁.hasRightAdjointArrow_small h F ⟨?_, isCoCartesianEdge_middleLine hD⟩
    (hr.isRigid_middleLine (isCoCartesianFibration_catElementsProj _)) (N := N₁) hN₁
  have e := congrArg (· ≫ S.proj) hN₁
  exact ((Category.assoc (middleLine D) F.functor S.proj).trans
    (congrArg (middleLine D ≫ ·) F.functor_proj)).symm.trans
      (e.symm.trans (P₁.diagram_comp h le_rfl N₁))

end Supplements.PointedMorita

end
