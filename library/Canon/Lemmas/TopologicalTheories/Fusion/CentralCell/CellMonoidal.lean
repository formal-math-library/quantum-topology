/-
The cells of alpha induction are monoidal.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassComposite
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# The cells of alpha induction are monoidal

Passing through a composite is passing through its two factors, so the monoidality cells of a
passing read as unitors.

* `FarTopology.Fusion.HasPassingMonoidality`: this condition.
* `FarTopology.Fusion.OppEnd.cellMonoidal_at`: monoidality from readings at one object.
* `FarTopology.Fusion.alphaCell_monoidal`: the cells are monoidal along such cells.
-/

universe w₀ w₃ v₃ u₃ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

namespace OppEnd

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] (k : Type w₀) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Cells read as squares are monoidal when the square at a tensor is pasted from those of the
factors. -/
theorem cellMonoidal_at {P P' : LinearModuleEnd k A}
    {h : BraidFamily (tensorAssociator k A) P} {h' : BraidFamily (tensorAssociator k A) P'}
    {R : ∀ X Y, MonoidalityCell (tensorAssociator k A) h X Y}
    {R' : ∀ X Y, MonoidalityCell (tensorAssociator k A) h' X Y} {u : P ⟶ P'}
    (γ : CellOver (tensorAssociator k A) h h' u) (X Y : LinearModuleEnd k A) (m : M)
    {a₁ : P.1.obj (X.1.obj (Y.1.obj m)) ⟶ X.1.obj (P.1.obj (Y.1.obj m))}
    {a₁' : P'.1.obj (X.1.obj (Y.1.obj m)) ⟶ X.1.obj (P'.1.obj (Y.1.obj m))}
    {a₂ : P.1.obj (Y.1.obj m) ⟶ Y.1.obj (P.1.obj m)}
    {a₂' : P'.1.obj (Y.1.obj m) ⟶ Y.1.obj (P'.1.obj m)}
    (e₁ : (h X).hom.trans.app (Y.1.obj m) ≅ a₁) (e₁' : (h' X).hom.trans.app (Y.1.obj m) ≅ a₁')
    (e₂ : (h Y).hom.trans.app m ≅ a₂) (e₂' : (h' Y).hom.trans.app m ≅ a₂')
    (e : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅ a₁ ≫ X.1.map a₂)
    (e' : (h' ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅ a₁' ≫ X.1.map a₂')
    {P₁ : u.hom.trans.app (X.1.obj (Y.1.obj m)) ≫ a₁' ≅
      a₁ ≫ X.1.map (u.hom.trans.app (Y.1.obj m))}
    (hP₁ : Reads (cellApp k A (γ X).hom (Y.1.obj m))
      (readComp (readRight k A u X (Y.1.obj m)) e₁')
      (readComp e₁ (readLeft k A X u (Y.1.obj m))) P₁.hom)
    {P₂ : u.hom.trans.app (Y.1.obj m) ≫ a₂' ≅ a₂ ≫ Y.1.map (u.hom.trans.app m)}
    (hP₂ : Reads (cellIso k A (γ Y) m).hom (readComp (readRight k A u Y m) e₂')
      (readComp e₂ (readLeft k A Y u m)) P₂.hom)
    {P₀ : u.hom.trans.app (X.1.obj (Y.1.obj m)) ≫ a₁' ≫ X.1.map a₂' ≅
      (a₁ ≫ X.1.map a₂) ≫ X.1.map (Y.1.map (u.hom.trans.app m))}
    (hP₀ : Reads (cellApp k A (γ ((tensorAssociator k A).tensorObj X Y)).hom m)
      (readComp (readRight k A u ((tensorAssociator k A).tensorObj X Y) m) e')
      (readComp e (readLeft k A ((tensorAssociator k A).tensorObj X Y) u m)) P₀.hom)
    (hR : Reads (cellApp k A (R X Y).hom m)
      (readComp (readAssoc k A P X Y m) (readComp e (readAssoc k A X Y P m)))
      (readComp (readRight k A (h X) Y m ≪≫ e₁)
        (readComp (readAssoc k A X P Y m)
          (readLeft k A X (h Y) m ≪≫ X.1.toPseudofunctor.map₂Iso e₂)))
      (passTensorCell a₁ (X.1.map a₂)))
    (hR' : Reads (cellApp k A (R' X Y).hom m)
      (readComp (readAssoc k A P' X Y m) (readComp e' (readAssoc k A X Y P' m)))
      (readComp (readRight k A (h' X) Y m ≪≫ e₁')
        (readComp (readAssoc k A X P' Y m)
          (readLeft k A X (h' Y) m ≪≫ X.1.toPseudofunctor.map₂Iso e₂')))
      (passTensorCell a₁' (X.1.map a₂')))
    (hP : P₀.hom =
      (CategoryTheory.Bicategory.pasteNat P₁ (X.1.toPseudofunctor.mapSquare P₂)).hom) :
    let S := tensorAssociator k A
    cellApp k A (S.tensorHom (S.tensorHom u (𝟙 X)) (𝟙 Y) ◁ (R' X Y).hom ≫
        (CategoryTheory.Bicategory.pasteNat (S.tensorNat (γ X) (idNat (𝟙 Y)))
          (CategoryTheory.Bicategory.pasteNat (S.assocNat (𝟙 X) u (𝟙 Y))
            (S.tensorNat (idNat (𝟙 X)) (γ Y)))).hom) m =
      cellApp k A ((CategoryTheory.Bicategory.pasteNat (S.assocNat u (𝟙 X) (𝟙 Y))
          (CategoryTheory.Bicategory.pasteNat (cellAtTensor γ X Y)
            (S.assocNat (𝟙 X) (𝟙 Y) u))).hom ≫
        (R X Y).hom ▷ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) u)) m := by
  intro S
  have lA : Reads _ _ _ _ := (reads_tensorNat_right k A (γ X) Y m).transComp hP₁
  rw [← idNat_id_eq_refl] at lA
  have lC : Reads _ _ _ _ :=
    (reads_tensorNat_left k A X (γ Y) m).transComp (hP₂.mapSquare X.1.toPseudofunctor)
  rw [← idNat_id_eq_refl] at lC
  have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := readRight k A (S.tensorHom u (𝟙 X)) Y m ≪≫
      readRight k A u X (Y.1.obj m)) hR').comp
    (Reads.pasteNat (n := cellIso k A (S.tensorNat (γ X) (idNat (𝟙 Y))) m) lA
      (Reads.pasteNat (n := cellIso k A (S.assocNat (𝟙 X) u (𝟙 Y)) m)
        (m := cellIso k A (S.tensorNat (idNat (𝟙 X)) (γ Y)) m) (N := idNat _)
        (reads_assocNat_middle k A X u Y m) lC))
  have t₁ := core_readsSelf (cellIso k A (S.tensorHomIso (Iso.refl u) (S.tensorIdIso X Y)) m)
    (readRight k A u (S.tensorObj X Y) m)
  have t₂ := core_readsSelf_inv (cellIso k A (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl u)) m)
    (readLeft k A (S.tensorObj X Y) u m)
  have rB : Reads _ _ _ _ := Reads.sandwich (ep := e') (eq := e) t₁ hP₀ t₂
  have r : Reads _ _ _ _ := (Reads.pasteNat
      (n := cellIso k A (S.assocNat u (𝟙 X) (𝟙 Y)) m) (N := idNat _)
      (reads_assocNat_right k A u X Y m)
      (Reads.pasteNat (n := cellIso k A (cellAtTensor γ X Y) m)
        (m := cellIso k A (S.assocNat (𝟙 X) (𝟙 Y) u) m) (N' := idNat _) rB
        (reads_assocNat_left k A X Y u m))).comp (Reads.whiskerRight hR)
  exact Reads.eq l r (core_cellMonoidal P₁ (X.1.toPseudofunctor.mapSquare P₂) P₀ hP)

end OppEnd

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x x' : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')}

/-- The monoidality cells of a passing read as unitors. -/
def HasPassingMonoidality (hh : IsPassing H k hlin x h)
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y) :
    Prop :=
  ∀ (X Y : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg),
    let A := algModule MB μ η
    let αx := (alphaPseudo (μ := μ) (η := η) H k hlin).obj x
    let S := (OppEnd.monoidal k A).toTensorAssociator
    Reads (cellApp k A (R X Y).hom m)
      (readComp (OppEnd.readAssoc k A αx X Y m)
        (readComp (hh.appIso (S.tensorObj X Y) m) (OppEnd.readAssoc k A X Y αx m)))
      (readComp (OppEnd.readRight k A (h X) Y m ≪≫ hh.appIso X (Y.1.obj m))
        (readComp (OppEnd.readAssoc k A X αx Y m)
          (OppEnd.readLeft k A X (h Y) m ≪≫ X.1.toPseudofunctor.map₂Iso (hh.appIso Y m))))
      (passTensorCell (X.1.χApp x (Y.1.obj m)) (X.1.map (Y.1.χApp x m)))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cells are monoidal.** -/
theorem alphaCell_monoidal (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h')
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    {R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h' X Y}
    (hR : HasPassingMonoidality hh R) (hR' : HasPassingMonoidality hh' R') (f : x ⟶ x') :
    CellMonoidal R R' (alphaCell hh hh' f) := by
  intro X Y
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  exact OppEnd.cellMonoidal_at k (algModule MB μ η) (alphaCell hh hh' f) X Y m
    (hh.appIso X (Y.1.obj m)) (hh'.appIso X (Y.1.obj m)) (hh.appIso Y m) (hh'.appIso Y m)
    (hh.appIso _ m) (hh'.appIso _ m) (reads_alphaCell hh hh' f X (Y.1.obj m))
    (reads_alphaCell hh hh' f Y m)
    (P₀ := passNat (Y.1.comp X.1) f m) (reads_alphaCell hh hh' f _ m) (hR X Y m) (hR' X Y m)
    (passNat_compFunctor Y.1 X.1 f m)

end FarTopology.Fusion

end
