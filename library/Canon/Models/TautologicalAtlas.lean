import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas


noncomputable section

open CategoryTheory AlgebraicGeometry

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

namespace TautologicalAtlasModel

theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) : 0 ≤ (1 : 𝕃 n).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem coeff_x_nonneg {n : ℕ} (j : Fin n) (m : Fin n →₀ ℤ) : 0 ≤ (𝕩 j).coeff m := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates = algebraMap (𝕃 n) _ := by
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f; simp
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (key _)

def tautAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ j := by
    rw [coordinates_refl]
    exact ⟨𝕩 j, 1, by simp, one_ne_zero, coeff_x_nonneg j, coeff_one_nonneg n, by simp⟩
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

end TautologicalAtlasModel
