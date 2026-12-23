/-
The second axiom of a monoidal homomorphism from its open form.
-/
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# (HTA2) from the triangle of squares

The open form of (HTA2), the relation of the squares of `ω_{A,1,B}` and `1 ⊗ γ` with that of
`δ ⊗ 1`, implies the axiom: paste the square of the mate of `δ` above it.

* `FarTopology.Fusion.unitFirst_sqVPaste_unitRight`: the mate cancels.
* `FarTopology.Fusion.hta2_of_triangle`: the converse of `hta2_triangle`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FarTopology.Fusion

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit)

/-- The square of the mate of `δ ⊗ 1` above that of `δ ⊗ 1` is the unit square of `χ`. -/
theorem unitFirst_sqVPaste_unitRight (A B : M) :
    LegsComm (Bicategory.sqVPaste (H.unitFirst A B) (H.unitRight A B))
      (unitSquare (H.χApp A B))
      ((tensorator MB'.tensor (MB'.tensorUnit.rInvApp (H.obj A))
          (MB'.tensorUnit.rApp (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj B))).hom ≫
        (MB'.tensorHomIso (MB'.tensorUnit.rCounitIso (H.obj A)) (λ_ (𝟙 (H.obj B)))).hom ≫
        (MB'.tensorIdIso (H.obj A) (H.obj B)).hom)
      ((H.mapComp (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 B))
          (MB.tensorHom (MB.tensorUnit.rApp A) (𝟙 B))).inv ≫
        H.map₂ ((tensorator MB.tensor _ _ _ _).hom ≫
          (MB.tensorHomIso (MB.tensorUnit.rCounitIso A) (λ_ (𝟙 B))).hom ≫
          (MB.tensorIdIso A B).hom) ≫ (H.mapId _).hom) := by
  have h := ((H.tensorSquare_sqVPaste A B).congr_ends (H.unitEnd A B) (H.unitEnd A B)
    (SquareComm.sqVPaste
      (conjSquare_squareComm (H.tensorSquare (H.δSquare A) (H.idSquare B)) (H.unitEnd A B)
        (Iso.refl _))
      (conjSquare_squareComm (H.tensorSquare (H.δEndSquare A) (H.idSquare B)) (Iso.refl _)
        (H.unitEnd A B)))
    (conjSquare_squareComm _ _ _)).comp (H.unitSquare_tensorSquare A B)
  simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  simp only [Category.assoc, PrelaxFunctor.map₂_comp] at h ⊢
  exact h

/-- **(HTA2) from the triangle of squares.** -/
theorem hta2_of_triangle
    (h : ∀ A B : M, LegsComm (Bicategory.sqVPaste (H.unitMiddle A B) (H.unitLast A B))
      (H.unitRight A B) (MB'.twoUnitors.middleApp (H.obj A) (H.obj B)).hom
      ((H.mapComp _ _).inv ≫ H.map₂ (MB.twoUnitors.middleApp A B).hom)) :
    H.HTA2 MB MB' := by
  refine (MonoidalHomomorphismData.hta2_iff H).2 fun A B => ?_
  have hc := ((LegsComm.refl (H.unitFirst A B)).sqVPaste (h A B)).comp
    (unitFirst_sqVPaste_unitRight H A B)
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mp hc
  · simp only [TwoUnitors.μFig, Iso.trans_hom, whiskerLeftIso_hom, id_whiskerRight,
      Category.id_comp]
  · simp only [TwoUnitors.μFig, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv,
      PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc,
      id_whiskerRight, Category.id_comp, whiskerLeft_comp, Iso.inv_hom_id_assoc]

end FarTopology.Fusion
