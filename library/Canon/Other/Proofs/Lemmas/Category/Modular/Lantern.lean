import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# The lantern relation of twists and its determinant

For three objects `X`, `Y`, `Z` with scalar endomorphisms the twists of `X ⊗ Y`, `Y ⊗ Z` and
`X ⊗ Z`, placed inside the triple product, multiply to the twist of the triple product times the
three twists. Taking determinants on the morphisms from a simple object gives the equation of
Vafa between the twists.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Lantern

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The twist of `X ⊗ Z` as an endomorphism of `(X ⊗ Y) ⊗ Z`, moved there by the braiding of `Y`
past `Z`. -/
def innerTwistOuter (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  ((α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫
    (RibbonCategory.twist (X ⊗ Z)).hom ▷ Y ≫
    ((α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv)

/-- The twist of `Y ⊗ Z` as an endomorphism of `(X ⊗ Y) ⊗ Z`. -/
def innerTwistRight (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  (α_ X Y Z).hom ≫ X ◁ (RibbonCategory.twist (Y ⊗ Z)).hom ≫ (α_ X Y Z).inv

/-- The lantern relation. -/
theorem lantern (X Y Z : C) [HasScalarEnd_o k X] [HasScalarEnd_o k Y] [HasScalarEnd_o k Z] :
    innerTwistOuter X Y Z ≫ innerTwistRight X Y Z ≫ (RibbonCategory.twist (X ⊗ Y)).hom ▷ Z =
      (twistScalar k X * twistScalar k Y * twistScalar k Z) •
        (RibbonCategory.twist ((X ⊗ Y) ⊗ Z)).hom := by
  have hXZ : (RibbonCategory.twist (X ⊗ Z)).hom =
      (twistScalar k X * twistScalar k Z) • ((β_ X Z).hom ≫ (β_ Z X).hom) := by
    rw [RibbonCategory.twist_tensor, twist_eq_smul (k := k) X, twist_eq_smul (k := k) Z]
    simp [tensorHom_def, smul_smul, mul_comm]
  have hYZ : (RibbonCategory.twist (Y ⊗ Z)).hom =
      (twistScalar k Y * twistScalar k Z) • ((β_ Y Z).hom ≫ (β_ Z Y).hom) := by
    rw [RibbonCategory.twist_tensor, twist_eq_smul (k := k) Y, twist_eq_smul (k := k) Z]
    simp [tensorHom_def, smul_smul, mul_comm]
  rw [innerTwistOuter, innerTwistRight, hXZ, hYZ, RibbonCategory.twist_tensor (X ⊗ Y) Z,
    twist_eq_smul (k := k) Z]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, tensorHom_def, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]
  congr 1
  · ring
  · simp [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]

end Lantern

section Det

variable [Preadditive C] [Linear k C]

/-- A diagonal map on a finite product of finite-dimensional spaces has as determinant the product
of the factors, each to the power of the dimension of its space. -/
theorem det_pi_smul {ι : Type*} [Finite ι] (W : ι → Type*) [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)] (c : ι → k) [Fintype ι] :
    LinearMap.det (LinearMap.pi fun i => c i • LinearMap.proj i : (∀ i, W i) →ₗ[k] ∀ i, W i) =
      ∏ i, c i ^ Module.finrank k (W i) := by
  classical
  let b := Pi.basis fun i => Module.finBasis k (W i)
  rw [← LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix b b (LinearMap.pi fun i => c i • LinearMap.proj i) =
      Matrix.diagonal fun p => c p.1 := by
    ext p q
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    obtain ⟨i, a⟩ := p
    obtain ⟨j, a'⟩ := q
    simp only [b, Pi.basis_apply, Pi.basis_repr, LinearMap.pi_apply, LinearMap.smul_apply,
      LinearMap.proj_apply]
    by_cases hij : i = j
    · subst hij
      simp [Finsupp.single_apply, eq_comm]
    · simp [hij]
  rw [h, Matrix.det_diagonal, Fintype.prod_sigma]
  simp

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The determinant of the twist of the first factor on the morphisms from `R`, for a first
factor split into objects with scalar endomorphisms. -/
theorem det_rightComp_twist_whiskerRight [HasFiniteBiproducts C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] {J : Type} [Fintype J] {P : C} (f : J → C)
    [∀ j, HasScalarEnd_o k (f j)] (e : P ≅ ⨁ f) (Z R : C) :
    LinearMap.det (Linear.rightComp k R ((RibbonCategory.twist P).hom ▷ Z)) =
      ∏ j, twistScalar k (f j) ^ Module.finrank k (R ⟶ f j ⊗ Z) := by
  classical
  let E : (R ⟶ P ⊗ Z) ≃ₗ[k] ∀ j, R ⟶ f j ⊗ Z :=
    (Linear.homCongr k (Iso.refl R) (whiskerRightIso e Z ≪≫ rightDistributor f Z)) ≪≫ₗ
      HomFinrank.homBiproductEquiv k R fun j => f j ⊗ Z
  have hE : ∀ φ j, E φ j = φ ≫ (e.hom ≫ biproduct.π f j) ▷ Z := fun φ j => by
    simp [E, HomFinrank.homBiproductEquiv, Linear.homCongr, rightDistributor_hom_comp_biproduct_π]
  rw [← LinearMap.det_conj _ E, ← det_pi_smul (fun j => R ⟶ f j ⊗ Z) fun j =>
    twistScalar k (f j)]
  congr 1
  refine LinearMap.ext fun φ => funext fun j => ?_
  obtain ⟨ψ, rfl⟩ := E.surjective φ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, hE]
  change (ψ ≫ (RibbonCategory.twist P).hom ▷ Z) ≫ _ = _
  rw [Category.assoc, ← comp_whiskerRight, ← RibbonCategory.twist_naturality,
    twist_eq_smul (k := k) (f j)]
  simp

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Determinants are unchanged by conjugation with an isomorphism. -/
theorem det_rightComp_conj [∀ X Y : C, Module.Finite k (X ⟶ Y)] {A B : C} (e : A ≅ B)
    (g : B ⟶ B) (R : C) :
    LinearMap.det (Linear.rightComp k R (e.hom ≫ g ≫ e.inv)) =
      LinearMap.det (Linear.rightComp k R g) := by
  rw [← LinearMap.det_conj (Linear.rightComp k R g) (Linear.homCongr k (Iso.refl R) e.symm)]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp [Linear.homCongr, Linear.rightComp]

end Det

end Canon
