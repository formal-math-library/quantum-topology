import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallCells

/-!
# Right adjoints of presheaves on small 2-morphisms

## Main results

* `Supplements.hasRightAdjointCells_small`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat
open Canon (bindingShape)

noncomputable section

attribute [local irreducible] underlyingSegal

namespace Supplements

/-- The value of a map of multisimplicial spaces at a cell. -/
theorem mapPoint_cellsMap {N j : ℕ} {X Y : NUpleSimplicialSpace.{1} N} (g : X ⟶ Y)
    (x : levelPoint (X.cells j) 1) : mapPoint (Bridge.cellsMap j g) x =
      (g.app (op ((cellIndexFunctor j N).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x :=
  rfl

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
  (P : PresentableMorita S T) (F : PresheafFunctor S.proj S.toPrL)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {ι : A ⟶ gammaAmbient pointedFamilies 2}
  (hι : IsAlgGammaEmbedding (pointedFamiliesProj ≫ CatInftyTimes.proj) ι)

include hT hι

/-- **Presheaves on small 2-morphisms have right adjoints.** -/
theorem hasRightAdjointCells_small {J : pointedFamilies ⟶ S.points T}
    (hJ : J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor)
    (hJa : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (SSet.opObjEquiv.symm m)) {Φ : A ⟶ P.pointed}
    (hΦ : Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J 2) :
    HasRightAdjointCells 2 (Functor.whiskerRight Φ (underlyingSegal 3))
      (smallRigidClasses T ι) := by
  refine P.hasRightAdjointCells_of_arrows (S.isPointing hT) one_le_two Φ fun x hx => ?_
  have e := mapPoint_cellsMap (j := 2) ((underlyingSegalCounit (2 + 1)).app (A.obj (1 : ℕ))) x
  generalize mapPoint (Bridge.cellsMap 2 ((underlyingSegalCounit (2 + 1)).app (A.obj (1 : ℕ)))) x =
    y at e hx ⊢
  exact hasRightAdjointArrow_of_faces hT P F hι hJ hJa hΦ e hx

end Supplements

end
