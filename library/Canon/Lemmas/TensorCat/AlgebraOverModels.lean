import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.TensorCat.FRS.MoritaEquivalence
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Bimodules behind the tests of algebras over pairs

The unit as a bimodule through a character, an algebra as a bimodule over itself and the unit,
and the two characters of the pairs.
-/

universe v u

namespace TensorCat.AlgebraOverModels

open CategoryTheory MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit as a bimodule through a character of `A`. -/
def lineBimodule {A : C} [MonObj A] (f : A ⟶ 𝟙_ C) [IsMonHom f] :
    BimoduleStructure A (𝟙_ C) (𝟙_ C) where
  actLeft := f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom
  actRight := (ρ_ (𝟙_ C)).hom
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom]
    change 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ _ = _
    simp
  mul_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom]
    simp [MonObj.mul_def, tensorHom_def, unitors_equal]
    rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc]
    simp [unitors_equal, unitors_inv_equal]
  actRight_one := by simp
  actRight_mul := by simp [unitors_equal]
  actLeft_actRight := by simp [unitors_equal]

/-- An algebra as a bimodule over itself and the unit. -/
def leftSelf (A : C) [MonObj A] : BimoduleStructure A (𝟙_ C) A where
  actLeft := μ[A]
  actRight := (ρ_ A).hom
  one_actLeft := MonObj.one_mul A
  mul_actLeft := MonObj.mul_assoc A
  actRight_one := by simp
  actRight_mul := by simp [unitors_equal]
  actLeft_actRight := by simp

/-- An algebra as a bimodule over the unit and itself. -/
def rightSelf (A : C) [MonObj A] : BimoduleStructure (𝟙_ C) A A where
  actLeft := (λ_ A).hom
  actRight := μ[A]
  one_actLeft := by simp
  mul_actLeft := by simp
  actRight_one := MonObj.mul_one A
  actRight_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  actLeft_actRight := by simp

/-- The unit bimodule tensored with itself over the unit is itself. -/
theorem unit_isTensorOver :
    (BimoduleStructure.self (𝟙_ C)).IsTensorOver (BimoduleStructure.self (𝟙_ C))
      (BimoduleStructure.self (𝟙_ C)) (λ_ (𝟙_ C)).hom where
  condition := by
    simp [BimoduleStructure.self, MonObj.mul_def, unitors_equal]
  isCoequalizer :=
    ⟨Limits.Cofork.IsColimit.mk _ (fun s => (λ_ (𝟙_ C)).inv ≫ s.π)
      (fun s => Iso.hom_inv_id_assoc _ _) fun s m hm => by
        change (λ_ (𝟙_ C)).hom ≫ m = s.π at hm
        rw [← hm, Iso.inv_hom_id_assoc]⟩
  left_compat := by simp [BimoduleStructure.self, MonObj.mul_def, unitors_equal]
  right_compat := by simp [BimoduleStructure.self, MonObj.mul_def, unitors_equal]

/-! ### The pairs -/

/-- The rational pairs. -/
abbrev pairsObj : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- Their pointwise multiplication. -/
@[instance_reducible]
noncomputable def pairsMon : MonObj pairsObj :=
  (FGModuleCat.weightedFrobenius ℚ fun _ : Fin 2 => 1).toMonObj

attribute [local instance] pairsMon

/-- The value at a coordinate. -/
noncomputable def coordinate (i : Fin 2) : pairsObj ⟶ 𝟙_ (FGModuleCat.{0} ℚ) :=
  FGModuleCat.ofHom (LinearMap.proj i)

instance coordinate_isMonHom (i : Fin 2) : IsMonHom (coordinate i) where
  one_hom := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change algebraMap ℚ (Fin 2 → ℚ) 1 i = 1
    simp
  mul_hom := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change (a * b) i = a i * b i
    rfl

theorem coordinate_ne : coordinate 0 ≠ coordinate 1 := fun h => by
  have e : (Pi.single 0 1 : Fin 2 → ℚ) 0 = (Pi.single 0 1 : Fin 2 → ℚ) 1 :=
    congrArg (fun f : pairsObj ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
      f.hom.hom (Pi.single 0 1 : Fin 2 → ℚ)) h
  simp at e

/-! ### The matrices -/

/-- The rational matrices of size two. -/
abbrev matricesObj : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)

end TensorCat.AlgebraOverModels
