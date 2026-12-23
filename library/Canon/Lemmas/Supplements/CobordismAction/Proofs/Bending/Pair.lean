import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Reading
import Canon.TangleGeneral.Values.Proofs.Extension.Boxes

/-!
# The two boxes of a cancelling pair along a reading

Configurations of cancelling pairs in a diagram `T`, with their old data in `P`, have two boxes
each: the upper left one and the long one.  If the old data carry the unit of an adjunction in every
theory, then the upper left boxes generate `T` over `P` if and only if the long boxes do.

## Main results

* `Supplements.isGeneratedAlong_upperLeft_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (pairOld pairCell pairLong pairRegion pairOld_le pairCell_le
  pairOld_le_long pairLong_le upperLeftVertices longVertices)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {J K : Type} [SmallCategory J] {φ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ J}
  {M P T : J ⥤ SSet.{0}} {Y : TangleGeneral.Local.Diagram 2} {η : φ ⋙ M ⟶ Y} {i : P ⟶ T}
  {x : K → ((shape pairRegion).toDiagram ⟶ φ ⋙ T)} {p : K → ((shape pairOld).toDiagram ⟶ φ ⋙ P)}

/-- **Cancelling pairs.**  Configurations in `T` have their old data in `P`, and every map out of
`P` makes them unit data.  Then their upper left boxes generate `T` if and only if their long boxes
do. -/
theorem isGeneratedAlong_upperLeft_iff (hM : Canon.IsInjectivelyFibrant M) (hY : IsPlane Y)
    (w : ∀ k, shapeMap (pairOld_le.trans pairCell_le) ≫ x k = p k ≫ Functor.whiskerLeft φ i)
    (hp : ∀ k (z : (mapSpace P M) _⦋0⦌),
      SSet.π₀.mk ((readAlong η (p k)).app _ z) ∈ unitClasses hY) :
    IsGeneratedAlong η i unitBoundary.ι
        (fun k => shapeBox upperLeftVertices CobordismGeneral.Generation.upperLeft_mem_pairCell ≫
          shapeMap pairCell_le ≫ x k)
        (fun k => shapeBoxBoundary upperLeftVertices (fun G hG => (embFace_mem_inf_avoiding_iff
          CobordismGeneral.Generation.upperLeft_mem_pairCell (s := pairOld) rfl rfl rfl G).2 hG) ≫
          p k) ↔
      IsGeneratedAlong η i unitBoundary.ι
        (fun k => shapeBox longVertices CobordismGeneral.Generation.long_mem_pairLong ≫
          shapeMap pairLong_le ≫ x k)
        (fun k => shapeBoxBoundary longVertices (fun G hG => (embFace_mem_inf_avoiding_iff
          CobordismGeneral.Generation.long_mem_pairLong pairOld_eq_inf rfl rfl G).2 hG) ≫
            p k) := by
  have w₁ : ∀ k, shapeMap pairOld_le ≫ shapeMap pairCell_le ≫ x k =
      p k ≫ Functor.whiskerLeft φ i := fun k => by
    rw [← w, ← Category.assoc, TangleGeneral.Local.Sub.homOfLE_comp]
  have w₂ : ∀ k, shapeMap pairOld_le_long ≫ shapeMap pairLong_le ≫ x k =
      p k ≫ Functor.whiskerLeft φ i := fun k => by
    rw [← w, ← Category.assoc, TangleGeneral.Local.Sub.homOfLE_comp]
  have hcell := isGeneratedAlong_iff_of_extendsOver (j := shapeMap pairOld_le) hM hY.fibrant
    (.of_precomp hY.fibrant (isLocal_shapeMap_pairCell Y hY.isTarget)) hp w₁
  have hlong := isGeneratedAlong_iff_of_extendsOver (j := shapeMap pairOld_le_long) hM hY.fibrant
    (extendsOver_pair hY) hp w₂
  rw [TangleGeneral.Local.Sub.homOfLE_comp] at hcell hlong
  exact (isGeneratedAlong_iff_of_isPushout hY.fibrant isPushout_pairCell w₁).trans
    (hcell.trans (hlong.symm.trans
      (isGeneratedAlong_iff_of_isPushout hY.fibrant isPushout_pairLong w₂).symm))

end Supplements
