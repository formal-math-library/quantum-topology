/-
The monoidality cells of the half-braiding of alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Braid
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.PassTensor

/-!
# The monoidality cells of the braid of alpha induction

Passing `x` through a composite is passing it through the two factors in turn, which gives the
monoidality cells of the braid; they read as unitors.

* `FarTopology.Fusion.algBraidMonoidality`: the cells.
* `FarTopology.Fusion.hasPassingMonoidality_algBraidMonoidality`: their reading.
-/

universe w₀ w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- Unitors between conjugated ends read as the unitors along them. -/
theorem core_reads_passTensor {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p r : Q} {χ₁ R₁ : o ⟶ p}
    {χ₂ L₂ : p ⟶ r} (eR : R₁ ≅ χ₁) (eL : L₂ ≅ χ₂)
    (P : 𝟙 o ≫ (χ₁ ≫ χ₂) ≫ 𝟙 r ⟶ χ₁ ≫ 𝟙 p ≫ χ₂) :
    Reads (P ≫ eR.inv ▷ (𝟙 p ≫ χ₂) ≫ R₁ ◁ (𝟙 p ◁ eL.inv))
      (readComp (Iso.refl (𝟙 o)) (readComp (Iso.refl (χ₁ ≫ χ₂)) (Iso.refl (𝟙 r))))
      (readComp (eR ≪≫ Iso.refl χ₁) (readComp (Iso.refl (𝟙 p)) (eL ≪≫ Iso.refl χ₂)))
      P := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
    Iso.inv_hom_id, Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id, Category.comp_id,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k) (x : B)

/-- **The monoidality cells of the braid of alpha induction.** -/
def algBraidMonoidality (X Y : LinearModuleEnd k (algModule MB μ η)) :
    MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (algBraidApp (μ := μ) (η := η) H hsh k hlin x) X Y :=
  InducedBicategory.isoMk
    (passTensorIso H hsh X.1 Y.1 x ≪≫
      whiskerRightIso (whiskerRightIso (postWhiskerIdIso Y.1 (X.1.comp (algActFunctor H x))) _ ≪≫
        λ_ _).symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _
        (whiskerLeftIso _ (preWhiskerIdIso ((algActFunctor H x).comp Y.1) X.1) ≪≫ ρ_ _).symm))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cells read as unitors.** -/
theorem hasPassingMonoidality_algBraidMonoidality :
    HasPassingMonoidality (isPassing_algBraidApp (μ := μ) (η := η) H hsh k hlin x)
      (algBraidMonoidality (μ := μ) (η := η) H hsh k hlin x) := by
  intro X Y m A αx S
  have hX : (isPassing_algBraidApp (μ := μ) (η := η) H hsh k hlin x).appIso X (Y.1.obj m) =
      Iso.refl _ := rfl
  have hY : X.1.toPseudofunctor.map₂Iso
      ((isPassing_algBraidApp (μ := μ) (η := η) H hsh k hlin x).appIso Y m) = Iso.refl _ :=
    Iso.ext (X.1.map₂_id _)
  rw [hX, hY]
  refine (core_reads_passTensor
    (OppEnd.readRight k A (algBraidApp (μ := μ) (η := η) H hsh k hlin x X) Y m)
    (OppEnd.readLeft k A X (algBraidApp (μ := μ) (η := η) H hsh k hlin x Y) m) _).of_eq ?_ rfl
  change (passTensorModification H hsh X.1 Y.1 x).hom.as.app m ≫ _ ▷ _ ≫ _ ◁ (_ ◁ _) = _
  refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
  refine congrArg (fun z => _ ◁ (_ ◁ z)) ?_
  change (ρ_ _).inv ≫ _ ◁ 𝟙 (𝟙 _) = _
  rw [Bicategory.whiskerLeft_id]
  exact Category.comp_id _

end FarTopology.Fusion

end
