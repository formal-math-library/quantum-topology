import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# Non-degeneracy from twists

By the balancing equation the double braiding of `X` and `Y` acts on a summand `Z` of `X ⊗ Y` as
`θ_Z / (θ_X θ_Y)`. So twists alone show that an object is not transparent, and a pre-modular
category without non-trivial transparent simple objects is modular.

## Main statements

* `Canon.twistScalar_eq_of_centralizes`
* `Canon.not_centralizes_rightDual_of_twistScalar_sq_ne_one`
* `Canon.isModularCategory_of_not_muegerCentre`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- If `X` centralises `Y`, a non-zero map from `Z` to `X ⊗ Y` forces `θ_Z = θ_X θ_Y`. -/
theorem twistScalar_eq_of_centralizes {X Y Z : C} [HasScalarEnd_o k X] [HasScalarEnd_o k Y]
    [HasScalarEnd_o k Z] (h : Centralizes X Y) {f : Z ⟶ X ⊗ Y} (hf : f ≠ 0) :
    twistScalar k Z = twistScalar k X * twistScalar k Y := by
  have e := RibbonCategory.twist_naturality f
  rw [RibbonCategory.twist_tensor, ← Category.assoc (β_ X Y).hom,
    show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ from h, Category.id_comp,
    twist_eq_smul (k := k) X, twist_eq_smul (k := k) Y, twist_eq_smul (k := k) Z,
    Linear.smul_comp, Category.id_comp, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id] at e
  simp only [Linear.comp_smul, Category.comp_id, smul_smul]
    at e
  rw [← sub_eq_zero, ← sub_smul] at e
  rcases smul_eq_zero.1 e with h0 | h0
  · rw [mul_comm] at h0
    exact (sub_eq_zero.1 h0).symm
  · exact absurd h0 hf

/-- An object with scalar endomorphisms whose twist does not square to one does not centralise
its dual. -/
theorem not_centralizes_rightDual_of_twistScalar_sq_ne_one [HasScalarEnd_o k (𝟙_ C)] (X : C)
    [HasScalarEnd_o k X] [HasScalarEnd_o k Xᘁ] (h : twistScalar k X ^ 2 ≠ 1) :
    ¬ Centralizes X Xᘁ := fun hX => by
  refine h ?_
  have hX0 : 𝟙 X ≠ 0 := fun h0 => one_ne_zero (α := k)
    ((HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1 (by simp [h0]))
  have hη : η_ X Xᘁ ≠ 0 := fun h0 => hX0 <| by
    have e := ExactPairing.evaluation_coevaluation X Xᘁ
    rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at e
    rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv, Category.comp_id, ← e,
      Limits.comp_zero, Limits.zero_comp]
  have e := twistScalar_eq_of_centralizes k hX hη
  rw [twistScalar_tensorUnit, twistScalar_rightDual] at e
  rw [sq, ← e]

end Canon

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- A pre-modular category in characteristic zero without non-trivial transparent simple objects
is modular. -/
theorem isModularCategory_of_not_muegerCentre
    (h : ∀ X : C, Simple X → ¬ Nonempty (X ≅ 𝟙_ C) → ¬ muegerCentre C X) :
    IsModularCategory k C where
  isUnit_sMatrix := by
    intro _
    refine (isUnit_sMatrix_iff k).2 ⟨?_, ?_⟩
    · rw [← globalDim_eq_sum_qdim_sq]
      exact globalDim_ne_zero_of_charZero k
    · exact hasTrivialMuegerCentre_of_simple fun X hX hmX => by
        by_contra hne
        exact h X hX hne hmX

end Canon
