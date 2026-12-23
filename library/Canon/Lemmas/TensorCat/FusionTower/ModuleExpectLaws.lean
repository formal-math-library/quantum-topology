import Canon.Lemmas.TensorCat.FusionTower.ModuleExpect

/-!
# The expectation of the limit algebra is a bimodule map

The expectation of the limit algebra of the tower on a module category onto the algebra of the
endomorphisms of the unit object in the limit category of the tower is given on every level by
the algebraic expectation of an algebra of internal endomorphisms. It commutes with
multiplication by the elements of the smaller algebra on either side, and it respects the levels.

## Main results

* `TensorCat.moduleTowerExpect_mul_moduleIncl`, `TensorCat.moduleTowerExpect_moduleIncl_mul`: the
  expectation is a bimodule map.
* `TensorCat.moduleTowerExpect_mem_towerLevel`: the expectation respects the levels.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] [RightRigidCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M]
  (T : C) {X : M} (A : InternalEnd C X) (ε₀ : A.obj ⟶ 𝟙_ C)

/-- The expectation commutes with multiplication on the right by an element of the smaller
algebra. -/
theorem moduleTowerExpect_mul_moduleIncl (x : TowerModuleAlg T X) (b : towerAlg T) :
    moduleTowerExpect T A ε₀ (x * moduleIncl T X b) = moduleTowerExpect T A ε₀ x * b := by
  obtain ⟨n, s, y, rfl, rfl⟩ := exists_moduleLevelHom_levelHom T X x b
  rw [moduleIncl_levelHom, ← map_mul, moduleTowerExpect_levelHom, moduleTowerExpect_levelHom]
  refine Eq.trans ?_ (TowerLimit.homMk_comp_homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨𝟙_ C⟩)
    (e := ⟨𝟙_ C⟩) n y _).symm
  congr 1
  rw [show (s * moduleInclLevel T X n y : End (towerObj T n ⊙ₗ X)) =
      ((ρ_ (towerObj T n)).inv ≫ y ≫ (ρ_ (towerObj T n)).hom) ⊵ₗ X ≫ s from rfl,
    InternalEnd.expect_precomp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The expectation commutes with multiplication on the left by an element of the smaller
algebra. -/
theorem moduleTowerExpect_moduleIncl_mul (x : TowerModuleAlg T X) (b : towerAlg T) :
    moduleTowerExpect T A ε₀ (moduleIncl T X b * x) = b * moduleTowerExpect T A ε₀ x := by
  obtain ⟨n, s, y, rfl, rfl⟩ := exists_moduleLevelHom_levelHom T X x b
  rw [moduleIncl_levelHom, ← map_mul, moduleTowerExpect_levelHom, moduleTowerExpect_levelHom]
  refine Eq.trans ?_ (TowerLimit.homMk_comp_homMk (c := (⟨𝟙_ C⟩ : TowerLimit T)) (d := ⟨𝟙_ C⟩)
    (e := ⟨𝟙_ C⟩) n _ y).symm
  congr 1
  rw [show (moduleInclLevel T X n y * s : End (towerObj T n ⊙ₗ X)) =
      s ≫ ((ρ_ (towerObj T n)).inv ≫ y ≫ (ρ_ (towerObj T n)).hom) ⊵ₗ X from rfl,
    InternalEnd.expect_postcomp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The expectation respects the levels. -/
theorem moduleTowerExpect_mem_towerLevel {n : ℕ} {x : TowerModuleAlg T X}
    (hx : x ∈ moduleLevel T X n) : moduleTowerExpect T A ε₀ x ∈ towerLevel T n := by
  obtain ⟨s, rfl⟩ := mem_moduleLevel_iff.1 hx
  rw [moduleTowerExpect_levelHom]
  exact mem_towerLevel_iff.2 (TowerLimit.isOfLevel_homMk n _)

end TensorCat
