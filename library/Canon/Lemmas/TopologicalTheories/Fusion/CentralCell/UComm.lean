/-
The comparison with the braiding of alpha induction against the cells over it.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.BraidingSquare
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PairOver
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.SquareLaw

/-!
# The comparison with the braiding is a 2-morphism of the centre

Commuting two actions and joining them lies over itself along every endofunctor. So a comparison
with the components of `commuteJoin` is compatible with the cell of the braiding, the lift cells
and the cell of alpha induction at the braiding.

* `FarTopology.Fusion.cellCompatible_commuteJoin`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- A square is its conjugate conjugated back. -/
theorem core_conjugateBack {D : Type*} [Bicategory D] {a b c d : D} {u : a ⟶ b} {e' ē' : b ⟶ d}
    {e ē : a ⟶ c} {p : c ⟶ d} (R : e ≅ ē) (R' : e' ≅ ē') (γ : u ≫ e' ≅ e ≫ p) :
    γ = whiskerLeftIso u R' ≪≫
      (whiskerLeftIso u R'.symm ≪≫ γ ≪≫ whiskerRightIso R p) ≪≫ whiskerRightIso R.symm p := by
  ext
  simp

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x y : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)}
  {h₁ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj y x))}
  {h₂ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))}
  {χ₁ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj y x)}
  {χ₂ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The comparison with the braiding is a 2-morphism of the centre** when its components
commute two actions and join them and the cells over the tensor comparisons read as lift cells. -/
theorem cellCompatible_commuteJoin (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h')
    (hyx : IsPassing H k hlin (MB.tensorObj y x) h₁)
    (hxy : IsPassing H k hlin (MB.tensorObj x y) h₂)
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hx n)
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    (hR : HasPassingMonoidality hx R)
    (hχ₁ : χ₁.hom.trans = pairTrans (algModule MB μ η) y x)
    (hχ₂ : χ₂.hom.trans = pairTrans (algModule MB μ η) x y)
    {T₁ : CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily h' h) h₁ χ₁}
    {T₂ : CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily h h') h₂ χ₂}
    (hT₁ : ∀ X m, (cellSquare k (algModule MB μ η) T₁ X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) h' h X m) _).hom ≍ (liftCell X.1 y x m).hom)
    (hT₂ : ∀ X m, (cellSquare k (algModule MB μ η) T₂ X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) h h' X m) _).hom ≍ (liftCell X.1 x y m).hom)
    {U : h ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ≫ χ₁ ≅
      χ₂ ≫ (alphaPseudo (μ := μ) (η := η) H k hlin).map (β.bApp x y)}
    (hU : ∀ m, cellApp k (algModule MB μ η) U.hom m ≍
      (commuteJoin (algModule MB μ η) β x y m).hom) :
    CellCompatible (compCell (braidingCell n R h') T₁)
      (compCell T₂ (alphaCell hxy hyx (β.bApp x y))) U.hom := by
  let A := algModule MB μ η
  let c := (alphaPseudo (μ := μ) (η := η) H k hlin).obj y
  refine cellCompatible_of_overCell k A fun X m => ?_
  rw [cellSquare_compCell, cellSquare_compCell,
    core_conjugateBack (readTensorFamily k A h h' X m) (readTensorFamily k A h' h X m)
      (cellSquare k A (braidingCell n R h') X m)]
  refine core_overCell_reread (G := X.1.toPseudofunctor) (X := A.actObj x (A.actObj y m))
    (Y := A.actObj y (A.actObj x m)) (readTensorFamily k A h h' X m)
    (readTensorFamily k A h' h X m) _ _ _ _ ?_
  have ex := congrArg (fun t => t.app m) (hx.trans_eq X)
  have ey := congrArg (fun t => t.app m) (hy.trans_eq X)
  have ex' := congrArg (fun t => t.app (A.actObj y m)) (hx.trans_eq X)
  have ey' := congrArg (fun t => t.app (A.actObj x m)) (hy.trans_eq X)
  have e₁ := congrArg (fun t => t.app m) (hyx.trans_eq X)
  have e₂ := congrArg (fun t => t.app m) (hxy.trans_eq X)
  have c₀ := congrArg₂ (fun r q => A.actHom (𝟙 x) r ≫ q) ey ex'
  have c₁ := congrArg₂ (fun r q => A.actHom (𝟙 y) r ≫ q) ex ey'
  have v := congrArg (fun t => t.app (X.1.obj m)) (hx.trans_eq c)
  have v' := congrArg (fun t => t.app m) (hx.trans_eq c)
  have u₁ := congrArg (fun t => t.app (X.1.obj m)) hχ₁
  have p₁ := congrArg (fun t => t.app m) hχ₁
  have u₂ := congrArg (fun t => t.app (X.1.obj m)) hχ₂
  have p₂ := congrArg (fun t => t.app m) hχ₂
  exact core_overCell_congr c₀ e₁ (congrArg₂ (· ≫ ·) v u₁) (congrArg (· ≫ _) u₂)
    (congrArg₂ (· ≫ ·) v' p₁) (congrArg (· ≫ _) p₂)
    (core_compOver_heq c₀ c₁ e₁ v u₁ v' p₁ (cellSquare_braidingCell hx hy hn hR X m) (hT₁ X m))
    (core_compOver_heq c₀ e₂ e₁ u₂ rfl p₂ rfl (hT₂ X m)
      (cellSquare_alphaCell hxy hyx (β.bApp x y) X m))
    (hU (X.1.obj m)) (hU m) (overCell_commuteJoin X.1 x y m)

end FarTopology.Fusion

end
