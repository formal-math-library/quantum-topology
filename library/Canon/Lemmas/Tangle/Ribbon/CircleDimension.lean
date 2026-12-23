import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# Two circles are not one circle

The dimension of the generating object of the category of framed tangles is the class of the
unknotted circle with the blackboard framing, an endomorphism of the empty word. The ribbon
functor to the finite-dimensional vector spaces that sends the generating object to a plane
carries it to the scalar `2`. Hence the circle is not idempotent: two circles side by side are
not isotopic to one circle (`TangleB.FT.ribbonDim_comp_self_ne`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- In the finite-dimensional rational vector spaces with the trivial twist, the dimension of
the plane is the scalar `2`. -/
theorem ribbonDim_refl_twoDim :
    TensorCat.ribbonDim (Iso.refl (𝟭 (FGModuleCat ℚ))) (ModifiedTrace.twoDim ℚ) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)) := by
  unfold TensorCat.ribbonDim
  rw [TensorCat.ribbonTrace_eq_rightTrace, ModifiedTrace.fgModuleCat_rightTrace,
    ModifiedTrace.fgModuleCatTrace_id_twoDim]

/-- The class of the unknotted circle, the dimension of the generating object of the category of
framed tangles, is not idempotent: two circles are not isotopic to one circle. -/
theorem ribbonDim_comp_self_ne :
    TensorCat.ribbonDim FT.twist (of [true]) ≫ TensorCat.ribbonDim FT.twist (of [true]) ≠
      TensorCat.ribbonDim FT.twist (of [true]) := by
  intro h
  let _ : RigidCategory (FGModuleCat ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hX⟩ := exists_isRibbonFunctor (Iso.refl (𝟭 (FGModuleCat ℚ)))
    (ModifiedTrace.fgModuleCat_isRibbon_refl ℚ) (ModifiedTrace.twoDim ℚ)
  have hd := TensorCat.ribbonDim_map F hF.2.2 ([true] : List Bool)
  have hd2 : TensorCat.ribbonDim (Iso.refl (𝟭 (FGModuleCat ℚ))) (F.obj ([true] : List Bool)) ≫
      TensorCat.ribbonDim (Iso.refl (𝟭 (FGModuleCat ℚ))) (F.obj ([true] : List Bool)) =
      TensorCat.ribbonDim (Iso.refl (𝟭 (FGModuleCat ℚ))) (F.obj ([true] : List Bool)) := by
    rw [hd]
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← F.map_comp_assoc, h]
  rw [hX, ribbonDim_refl_twoDim] at hd2
  have h4 : ((2 : ℚ) * 2) • 𝟙 (𝟙_ (FGModuleCat ℚ)) = (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)) := by
    rw [← hd2]
    simp [mul_smul]
  have := (ModifiedTrace.fgModuleCat_smul_id_unit_bijective ℚ).1 h4
  norm_num at this

end FT

end TangleB
