import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.PictureSpace

/-!
# Restrictions of cells are operators

The inclusion of the restriction of a cell along an operator on its parameters is an operator of
cells that keeps the numbers of intervals.

## Main definitions

* `Supplements.restrictOperator`, `Supplements.restrictOperatorTo`: the operators.
-/

open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace Supplements

variable (J : Cell) {m n : ℕ}

/-- The operator that includes the restriction of a cell. -/
def restrictOperator (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    (show BoxCell from J.restrictParam α) ⟶ (show BoxCell from J) :=
  ⟨(α, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The operator that includes a further restriction of a cell. -/
def restrictOperatorTo (θ : Fin (m + 1) →o Fin (J.dim + 1)) (α : Fin (n + 1) →o Fin (m + 1)) :
    (show BoxCell from J.restrictParam (θ.comp α)) ⟶ (show BoxCell from J.restrictParam θ) :=
  ⟨(α, fun _ => OrderHom.id), fun i j s => by
    have h : ExtSimplex.map θ (ExtSimplex.map α s) = ExtSimplex.map (θ.comp α) s :=
      (ExtSimplex.map_comp α θ s).symm
    exact ⟨le_of_eq (congrArg ((J.I i).a j) h), le_of_eq (congrArg ((J.I i).b j) h.symm)⟩⟩

/-- The picture of this operator is the inclusion. -/
theorem toPicture_map_restrictOperator (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    BoxCell.toPicture.map (restrictOperator J α) = restrictPicture J α :=
  rfl

/-- The picture of the operator of a further restriction is the inclusion. -/
theorem toPicture_map_restrictOperatorTo (θ : Fin (m + 1) →o Fin (J.dim + 1))
    (α : Fin (n + 1) →o Fin (m + 1)) :
    BoxCell.toPicture.map (restrictOperatorTo J θ α) = restrictPictureTo θ α :=
  rfl

/-- Restrictions keep the numbers of intervals. -/
theorem isIso_toIndex_map_restrictOperator (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    IsIso (BoxCell.toIndex.map (restrictOperator J α)) :=
  inferInstanceAs (IsIso (𝟙 (BoxCell.toIndex.obj J)))

/-- Further restrictions keep the numbers of intervals. -/
theorem isIso_toIndex_map_restrictOperatorTo (θ : Fin (m + 1) →o Fin (J.dim + 1))
    (α : Fin (n + 1) →o Fin (m + 1)) :
    IsIso (BoxCell.toIndex.map (restrictOperatorTo J θ α)) :=
  inferInstanceAs (IsIso (𝟙 (BoxCell.toIndex.obj J)))

end Supplements

end
