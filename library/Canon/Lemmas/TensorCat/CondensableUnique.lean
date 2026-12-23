import Canon.TensorCat.Condensable
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The condensable algebra on `𝟙 ⊕ X` is unique

Let `X` be an object of a linear monoidal category with `X ⊗ X ≅ 𝟙`, and let `A` be a direct
sum of the unit object and `X`, such that the morphisms from the unit object to `A` form a
line.  An algebra structure on `A` is given by two scalars: its unit is `a` times the
inclusion of the unit object, and its multiplication on `X ⊗ X ≅ 𝟙` is `c` times that
inclusion; the other components of the multiplication are fixed by the unit laws.  If the
algebra is separable then `c ≠ 0`: a section of the multiplication that is a map of bimodules
has, by the left and the right module law, a component `X ⟶ X ⊗ 𝟙` that is at once the
component at `𝟙 ⊗ 𝟙` of the separability idempotent and `c` times its component at `X ⊗ X`.
Hence over an algebraically closed field any two separable algebra structures on `A` are
isomorphic, by the automorphism of `A` that multiplies the unit object by `a₂ / a₁` and `X` by
a square root of `a₂ c₁ / (a₁ c₂)`.

## Main results

* `TensorCat.UnitSum.inr_tensor_inr_mul_ne_zero`: the multiplication of a separable algebra
  structure on `𝟙 ⊕ X` does not vanish on `X ⊗ X`.
* `TensorCat.UnitSum.exists_iso_unit_mul`: two separable algebras on direct sums `𝟙 ⊕ X` are
  isomorphic.
* `TensorCat.exists_iso_unit_eq_inl_of_isCondensable`: a condensable algebra on a direct sum of
  the unit object and `X` has a decomposition in which its unit is the inclusion of the unit
  object and its multiplication on `X ⊗ X` is an isomorphism `X ⊗ X ≅ 𝟙` followed by the unit.
* `TensorCat.nonempty_mon_iso_of_isCondensable`: two condensable algebras on direct sums of the
  unit object and `X` are isomorphic monoid objects.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Rearrange

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Naturality of the associator, in the form used for the right module law. -/
theorem tensorHom_comp_associator_hom {U V A₁ A₂ A₃ Y W : D} (e : U ⟶ A₁ ⊗ A₂) (i : V ⟶ A₃)
    (q : A₁ ⟶ Y) (r : A₂ ⊗ A₃ ⟶ W) :
    (e ⊗ₘ i) ≫ (α_ A₁ A₂ A₃).hom ≫ (q ⊗ₘ r) =
      ((e ≫ (q ⊗ₘ 𝟙 A₂)) ⊗ₘ i) ≫ (α_ Y A₂ A₃).hom ≫ (𝟙 Y ⊗ₘ r) := by
  have h1 : q ⊗ₘ r = (q ⊗ₘ (𝟙 A₂ ⊗ₘ 𝟙 A₃)) ≫ (𝟙 Y ⊗ₘ r) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom_id, Category.id_comp]
  have h2 : (e ≫ (q ⊗ₘ 𝟙 A₂)) ⊗ₘ i = (e ⊗ₘ i) ≫ ((q ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 A₃) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, associator_naturality_assoc]

/-- Naturality of the associator, second form used for the right module law. -/
theorem tensorHom_comp_associator_hom' {U V V' A₂ A₃ Y W : D} (e : U ⟶ Y ⊗ V) (j : V ⟶ A₂)
    (i : V' ⟶ A₃) (r : A₂ ⊗ A₃ ⟶ W) :
    ((e ≫ (𝟙 Y ⊗ₘ j)) ⊗ₘ i) ≫ (α_ Y A₂ A₃).hom ≫ (𝟙 Y ⊗ₘ r) =
      (e ⊗ₘ 𝟙 V') ≫ (α_ Y V V').hom ≫ (𝟙 Y ⊗ₘ ((j ⊗ₘ i) ≫ r)) := by
  have h1 : (e ≫ (𝟙 Y ⊗ₘ j)) ⊗ₘ i = (e ⊗ₘ 𝟙 V') ≫ ((𝟙 Y ⊗ₘ j) ⊗ₘ i) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : 𝟙 Y ⊗ₘ ((j ⊗ₘ i) ≫ r) = (𝟙 Y ⊗ₘ (j ⊗ₘ i)) ≫ (𝟙 Y ⊗ₘ r) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, associator_naturality_assoc]

/-- Naturality of the associator, in the form used for the left module law. -/
theorem tensorHom_comp_associator_inv {U V A₁ A₂ A₃ Y W : D} (i : V ⟶ A₁) (e : U ⟶ A₂ ⊗ A₃)
    (r : A₁ ⊗ A₂ ⟶ W) (q : A₃ ⟶ Y) :
    (i ⊗ₘ e) ≫ (α_ A₁ A₂ A₃).inv ≫ (r ⊗ₘ q) =
      (i ⊗ₘ (e ≫ (𝟙 A₂ ⊗ₘ q))) ≫ (α_ A₁ A₂ Y).inv ≫ (r ⊗ₘ 𝟙 Y) := by
  have h1 : r ⊗ₘ q = ((𝟙 A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ q) ≫ (r ⊗ₘ 𝟙 Y) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom_id, Category.id_comp]
  have h2 : i ⊗ₘ (e ≫ (𝟙 A₂ ⊗ₘ q)) = (i ⊗ₘ e) ≫ (𝟙 A₁ ⊗ₘ (𝟙 A₂ ⊗ₘ q)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, associator_inv_naturality_assoc]

/-- A morphism into `A ⊗ 𝟙`, tensored on the left and multiplied, in terms of the right
unitor. -/
theorem tensorHom_comp_rightUnitor_inv {V V' A₁ A₂ W : D} (i : V ⟶ A₁) (j : V' ⟶ A₂)
    (r : A₁ ⊗ A₂ ⟶ W) :
    (i ⊗ₘ (j ≫ (ρ_ A₂).inv)) ≫ (α_ A₁ A₂ (𝟙_ D)).inv ≫ (r ⊗ₘ 𝟙 (𝟙_ D)) =
      ((i ⊗ₘ j) ≫ r) ≫ (ρ_ W).inv := by
  have h1 : i ⊗ₘ (j ≫ (ρ_ A₂).inv) = (i ⊗ₘ j) ≫ (𝟙 A₁ ⊗ₘ (ρ_ A₂).inv) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, Category.assoc, Category.assoc, id_tensorHom, ← rightUnitor_tensor_inv_assoc,
    tensorHom_id, ← rightUnitor_inv_naturality]

end Rearrange

namespace UnitSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A X : C} {i₀ : 𝟙_ C ⟶ A} {i₁ : X ⟶ A} {p₀ : A ⟶ 𝟙_ C} {p₁ : A ⟶ X}
  (h₀₀ : i₀ ≫ p₀ = 𝟙 _) (h₁₁ : i₁ ≫ p₁ = 𝟙 _) (h₀₁ : i₀ ≫ p₁ = 0) (h₁₀ : i₁ ≫ p₀ = 0)
  (htot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 A)
  (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include htot hX hU in
/-- Every morphism from the unit object to `A = 𝟙 ⊕ X` is a multiple of the inclusion of the
unit object. -/
theorem exists_eq_smul_inl (f : 𝟙_ C ⟶ A) : ∃ c : k, f = c • i₀ := by
  obtain ⟨c, hc⟩ := hU (f ≫ p₀)
  refine ⟨c, ?_⟩
  calc f = f ≫ (p₀ ≫ i₀ + p₁ ≫ i₁) := by rw [htot, Category.comp_id]
    _ = (f ≫ p₀) ≫ i₀ + (f ≫ p₁) ≫ i₁ := by simp [Preadditive.comp_add]
    _ = c • i₀ := by
      rw [hc, hX (f ≫ p₁), zero_comp, add_zero, Linear.smul_comp, Category.id_comp]

omit [MonoidalPreadditive C] in
include hX in
/-- There is no non-zero morphism from the unit object to `X ⊗ 𝟙`. -/
theorem eq_zero_of_hom_tensor_unit (f : 𝟙_ C ⟶ X ⊗ 𝟙_ C) : f = 0 := by
  have h := hX (f ≫ (ρ_ X).hom)
  calc f = (f ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by simp
    _ = 0 := by rw [h, zero_comp]

omit [MonoidalPreadditive C] in
include hX in
/-- There is no non-zero morphism from the unit object to `𝟙 ⊗ X`. -/
theorem eq_zero_of_hom_unit_tensor (f : 𝟙_ C ⟶ 𝟙_ C ⊗ X) : f = 0 := by
  have h := hX (f ≫ (λ_ X).hom)
  calc f = (f ≫ (λ_ X).hom) ≫ (λ_ X).inv := by simp
    _ = 0 := by rw [h, zero_comp]

variable {η : 𝟙_ C ⟶ A} {μ : A ⊗ A ⟶ A} (hl : η ▷ A ≫ μ = (λ_ A).hom)
  (hr : A ◁ η ≫ μ = (ρ_ A).hom)

omit [MonoidalLinear k C] in
include h₀₀ htot hX hU hl in
/-- The unit of an algebra structure on `A = 𝟙 ⊕ X` is a non-zero multiple of the inclusion of
the unit object. -/
theorem exists_unit_eq_smul_inl (hne : 𝟙 (𝟙_ C) ≠ 0) : ∃ a : k, a ≠ 0 ∧ η = a • i₀ := by
  obtain ⟨a, ha⟩ := exists_eq_smul_inl htot hX hU η
  refine ⟨a, ?_, ha⟩
  rintro rfl
  rw [zero_smul] at ha
  have h1 : (λ_ A).hom = 0 := by rw [← hl, ha]; simp
  have h2 : 𝟙 A = 0 := by
    calc 𝟙 A = (λ_ A).inv ≫ (λ_ A).hom := by simp
      _ = 0 := by rw [h1, comp_zero]
  apply hne
  rw [← h₀₀, ← Category.comp_id i₀, h2, comp_zero, zero_comp]

include hl in
/-- If the unit `η` of an algebra structure on `A = 𝟙 ⊕ X` is `a • i₀` with `a ≠ 0`, then the
multiplication restricted along the inclusion `i₀` in the left factor is `a⁻¹` times the left unitor
of `A`. -/
theorem inl_whiskerRight_mul {a : k} (ha : a ≠ 0) (hη : η = a • i₀) :
    i₀ ▷ A ≫ μ = a⁻¹ • (λ_ A).hom := by
  rw [← hl, hη]
  simp [smul_smul, inv_mul_cancel₀ ha]

include hr in
/-- If the unit `η` of an algebra structure on `A = 𝟙 ⊕ X` is `a • i₀` with `a ≠ 0`, then the
multiplication restricted along the inclusion `i₀` in the right factor is `a⁻¹` times the right
unitor of `A`. -/
theorem whiskerLeft_inl_mul {a : k} (ha : a ≠ 0) (hη : η = a • i₀) :
    A ◁ i₀ ≫ μ = a⁻¹ • (ρ_ A).hom := by
  rw [← hr, hη]
  simp [smul_smul, inv_mul_cancel₀ ha]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include htot hX hU in
/-- The multiplication of an algebra structure on `A = 𝟙 ⊕ X`, restricted to `X ⊗ X ≅ 𝟙`, is
a multiple of the inclusion of the unit object. -/
theorem exists_inr_tensor_inr_mul (ε : X ⊗ X ≅ 𝟙_ C) (μ : A ⊗ A ⟶ A) :
    ∃ c : k, (i₁ ⊗ₘ i₁) ≫ μ = c • (ε.hom ≫ i₀) := by
  obtain ⟨c, hc⟩ := hU (ε.inv ≫ (i₁ ⊗ₘ i₁) ≫ μ ≫ p₀)
  have hz := hX (ε.inv ≫ (i₁ ⊗ₘ i₁) ≫ μ ≫ p₁)
  refine ⟨c, ?_⟩
  calc (i₁ ⊗ₘ i₁) ≫ μ = ((i₁ ⊗ₘ i₁) ≫ μ) ≫ (p₀ ≫ i₀ + p₁ ≫ i₁) := by
        rw [htot, Category.comp_id]
    _ = ε.hom ≫ (ε.inv ≫ (i₁ ⊗ₘ i₁) ≫ μ ≫ p₀) ≫ i₀ +
          ε.hom ≫ (ε.inv ≫ (i₁ ⊗ₘ i₁) ≫ μ ≫ p₁) ≫ i₁ := by
        simp [Preadditive.comp_add]
    _ = c • (ε.hom ≫ i₀) := by
        rw [hc, hz]
        simp

omit [Preadditive C] [MonoidalPreadditive C] in
include hl in
/-- Unit law on a tensor product of morphisms, on the left. -/
theorem unit_tensorHom_mul {Z : C} (f : Z ⟶ A) : (η ⊗ₘ f) ≫ μ = (λ_ Z).hom ≫ f := by
  rw [tensorHom_def'_assoc, hl, leftUnitor_naturality]

omit [Preadditive C] [MonoidalPreadditive C] in
include hr in
/-- Unit law on a tensor product of morphisms, on the right. -/
theorem tensorHom_unit_mul {Z : C} (f : Z ⟶ A) : (f ⊗ₘ η) ≫ μ = (ρ_ Z).hom ≫ f := by
  rw [tensorHom_def_assoc, hr, rightUnitor_naturality]

include htot in
/-- The identity of `A ⊗ A` for `A = 𝟙 ⊕ X` is the sum of the four projections. -/
theorem id_tensor_eq_sum :
    𝟙 (A ⊗ A) = (p₀ ⊗ₘ p₀) ≫ (i₀ ⊗ₘ i₀) + (p₀ ⊗ₘ p₁) ≫ (i₀ ⊗ₘ i₁) +
      (p₁ ⊗ₘ p₀) ≫ (i₁ ⊗ₘ i₀) + (p₁ ⊗ₘ p₁) ≫ (i₁ ⊗ₘ i₁) := by
  rw [← id_tensorHom_id, ← htot]
  simp only [tensorHom_comp_tensorHom, MonoidalPreadditive.add_tensor,
    MonoidalPreadditive.tensor_add]
  abel

include htot in
/-- A morphism into `A ⊗ A` for `A = 𝟙 ⊕ X` is the sum of its four components. -/
theorem comp_eq_sum_components {U : C} (e : U ⟶ A ⊗ A) :
    e = e ≫ (p₀ ⊗ₘ p₀) ≫ (i₀ ⊗ₘ i₀) + e ≫ (p₀ ⊗ₘ p₁) ≫ (i₀ ⊗ₘ i₁) +
      e ≫ (p₁ ⊗ₘ p₀) ≫ (i₁ ⊗ₘ i₀) + e ≫ (p₁ ⊗ₘ p₁) ≫ (i₁ ⊗ₘ i₁) := by
  calc e = e ≫ 𝟙 (A ⊗ A) := (Category.comp_id e).symm
    _ = _ := by
      rw [id_tensor_eq_sum (i₀ := i₀) (i₁ := i₁) htot]
      simp only [Preadditive.comp_add]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- An object whose square is the unit object is not zero, when the unit object is not. -/
theorem id_ne_zero_of_tensor_self_iso (hne : 𝟙 (𝟙_ C) ≠ 0) (ε : X ⊗ X ≅ 𝟙_ C) : 𝟙 X ≠ 0 := by
  intro h
  apply hne
  have h2 : 𝟙 (X ⊗ X) = 0 := by
    rw [← id_tensorHom_id, h, MonoidalPreadditive.zero_tensor]
  calc 𝟙 (𝟙_ C) = ε.inv ≫ 𝟙 (X ⊗ X) ≫ ε.hom := by simp
    _ = 0 := by rw [h2]; simp

include h₀₀ h₁₁ htot hX hU hl hr in
/-- For a separable algebra structure on `A = 𝟙 ⊕ X` with `X` not zero, the multiplication
does not vanish on `X ⊗ X`. -/
theorem inr_tensor_inr_mul_ne_zero (hne : 𝟙 (𝟙_ C) ≠ 0) (hX1 : 𝟙 X ≠ 0) {a : k} (ha : a ≠ 0)
    (hη : η = a • i₀) (σ : A ⟶ A ⊗ A) (hσ : σ ≫ μ = 𝟙 A)
    (hσl : A ◁ σ ≫ (α_ A A A).inv ≫ μ ▷ A = μ ≫ σ)
    (hσr : σ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ = μ ≫ σ) : (i₁ ⊗ₘ i₁) ≫ μ ≠ 0 := by
  intro hc
  have hX2 : 𝟙 (X ⊗ 𝟙_ C) ≠ 0 := by
    intro h
    apply hX1
    calc 𝟙 X = (ρ_ X).inv ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom := by simp
      _ = 0 := by rw [h]; simp
  -- the right module law: the component `X ⟶ X ⊗ 𝟙` of the section vanishes
  have hD : i₁ ≫ σ ≫ (p₁ ⊗ₘ p₀) = 0 := by
    have key : (η ⊗ₘ i₁) ≫ (σ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ) ≫ (p₁ ⊗ₘ p₀) =
        (η ⊗ₘ i₁) ≫ (μ ≫ σ) ≫ (p₁ ⊗ₘ p₀) := by rw [hσr]
    have hR : (η ⊗ₘ i₁) ≫ (μ ≫ σ) ≫ (p₁ ⊗ₘ p₀) = (λ_ X).hom ≫ i₁ ≫ σ ≫ (p₁ ⊗ₘ p₀) := by
      rw [← Category.assoc, ← Category.assoc, unit_tensorHom_mul hl]
      simp only [Category.assoc]
    have he : (η ≫ σ) ≫ (p₁ ⊗ₘ 𝟙 A) = ((η ≫ σ) ≫ (p₁ ⊗ₘ p₁)) ≫ (𝟙 X ⊗ₘ i₁) := by
      have h0 : (η ≫ σ) ≫ (p₁ ⊗ₘ p₀) = 0 := eq_zero_of_hom_tensor_unit hX _
      calc (η ≫ σ) ≫ (p₁ ⊗ₘ 𝟙 A) = (η ≫ σ) ≫ (p₁ ⊗ₘ (p₀ ≫ i₀ + p₁ ≫ i₁)) := by rw [htot]
        _ = ((η ≫ σ) ≫ (p₁ ⊗ₘ p₀)) ≫ (𝟙 X ⊗ₘ i₀) +
              ((η ≫ σ) ≫ (p₁ ⊗ₘ p₁)) ≫ (𝟙 X ⊗ₘ i₁) := by
            simp only [MonoidalPreadditive.tensor_add, Preadditive.comp_add, Category.assoc,
              tensorHom_comp_tensorHom, Category.comp_id]
        _ = _ := by rw [h0, zero_comp, zero_add]
    have hL : (η ⊗ₘ i₁) ≫ (σ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ) ≫ (p₁ ⊗ₘ p₀) = 0 := by
      calc (η ⊗ₘ i₁) ≫ (σ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ) ≫ (p₁ ⊗ₘ p₀)
          = ((η ≫ σ) ⊗ₘ i₁) ≫ (α_ A A A).hom ≫ (p₁ ⊗ₘ (μ ≫ p₀)) := by
            rw [← tensorHom_id, ← id_tensorHom]
            simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
              Category.comp_id, Category.id_comp]
        _ = (((η ≫ σ) ≫ (p₁ ⊗ₘ p₁)) ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom ≫
              (𝟙 X ⊗ₘ ((i₁ ⊗ₘ i₁) ≫ μ ≫ p₀)) := by
            rw [tensorHom_comp_associator_hom, he, tensorHom_comp_associator_hom']
        _ = 0 := by
            rw [← Category.assoc (i₁ ⊗ₘ i₁), hc, zero_comp, MonoidalPreadditive.tensor_zero,
              comp_zero, comp_zero]
    rw [hL, hR] at key
    exact (cancel_epi (λ_ X).hom).1 (by rw [← key, comp_zero])
  -- the left module law: the component of the idempotent at `𝟙 ⊗ 𝟙` vanishes
  obtain ⟨x, hx⟩ := exists_eq_smul_inl htot hX hU (((η ≫ σ) ≫ (𝟙 A ⊗ₘ p₀)) ≫ (ρ_ A).hom)
  have hx' : (η ≫ σ) ≫ (𝟙 A ⊗ₘ p₀) = x • (i₀ ≫ (ρ_ A).inv) := by
    calc (η ≫ σ) ≫ (𝟙 A ⊗ₘ p₀) = (((η ≫ σ) ≫ (𝟙 A ⊗ₘ p₀)) ≫ (ρ_ A).hom) ≫ (ρ_ A).inv := by simp
      _ = _ := by rw [hx, Linear.smul_comp]
  have hx0 : x = 0 := by
    have key : (i₁ ⊗ₘ η) ≫ (A ◁ σ ≫ (α_ A A A).inv ≫ μ ▷ A) ≫ (p₁ ⊗ₘ p₀) =
        (i₁ ⊗ₘ η) ≫ (μ ≫ σ) ≫ (p₁ ⊗ₘ p₀) := by rw [hσl]
    have hR : (i₁ ⊗ₘ η) ≫ (μ ≫ σ) ≫ (p₁ ⊗ₘ p₀) = 0 := by
      rw [← Category.assoc, ← Category.assoc, tensorHom_unit_mul hr]
      simp only [Category.assoc]
      rw [hD, comp_zero]
    have hL : (i₁ ⊗ₘ η) ≫ (A ◁ σ ≫ (α_ A A A).inv ≫ μ ▷ A) ≫ (p₁ ⊗ₘ p₀) =
        (x * a⁻¹) • 𝟙 (X ⊗ 𝟙_ C) := by
      have hm : (i₁ ⊗ₘ i₀) ≫ μ = a⁻¹ • ((ρ_ X).hom ≫ i₁) := by
        rw [tensorHom_def_assoc, whiskerLeft_inl_mul hr ha hη, Linear.comp_smul,
          rightUnitor_naturality]
      calc (i₁ ⊗ₘ η) ≫ (A ◁ σ ≫ (α_ A A A).inv ≫ μ ▷ A) ≫ (p₁ ⊗ₘ p₀)
          = (i₁ ⊗ₘ (η ≫ σ)) ≫ (α_ A A A).inv ≫ ((μ ≫ p₁) ⊗ₘ p₀) := by
            rw [← tensorHom_id, ← id_tensorHom]
            simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
              Category.comp_id, Category.id_comp]
        _ = x • ((i₁ ⊗ₘ (i₀ ≫ (ρ_ A).inv)) ≫ (α_ A A (𝟙_ C)).inv ≫ ((μ ≫ p₁) ⊗ₘ 𝟙 (𝟙_ C))) := by
            rw [tensorHom_comp_associator_inv, hx', tensorHom_def, MonoidalLinear.whiskerLeft_smul,
              Linear.comp_smul, Linear.smul_comp, ← tensorHom_def]
        _ = (x * a⁻¹) • 𝟙 (X ⊗ 𝟙_ C) := by
            rw [tensorHom_comp_rightUnitor_inv, ← Category.assoc (i₁ ⊗ₘ i₀), hm]
            simp only [Linear.smul_comp, Category.assoc, smul_smul]
            rw [← Category.assoc i₁, h₁₁]
            simp
    rw [hL, hR] at key
    rcases smul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd (inv_eq_zero.1 h) ha
    · exact absurd h hX2
  -- the idempotent is concentrated on `X ⊗ X`, where the multiplication vanishes
  have h1 : (η ≫ σ) ≫ (p₀ ⊗ₘ p₀) = 0 := by
    have : (η ≫ σ) ≫ (p₀ ⊗ₘ p₀) = ((η ≫ σ) ≫ (𝟙 A ⊗ₘ p₀)) ≫ (p₀ ⊗ₘ 𝟙 (𝟙_ C)) := by
      simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rw [this, hx', hx0, zero_smul, zero_comp]
  have h2 : (η ≫ σ) ≫ (p₀ ⊗ₘ p₁) = 0 := eq_zero_of_hom_unit_tensor hX _
  have h3 : (η ≫ σ) ≫ (p₁ ⊗ₘ p₀) = 0 := eq_zero_of_hom_tensor_unit hX _
  have hη0 : η = 0 := by
    calc η = (η ≫ σ) ≫ μ := by rw [Category.assoc, hσ, Category.comp_id]
      _ = 0 := by
        rw [comp_eq_sum_components htot (η ≫ σ)]
        simp only [← Category.assoc] at h1 h2 h3 ⊢
        rw [h1, h2, h3]
        simp only [zero_comp, zero_add, Category.assoc]
        rw [hc, comp_zero, comp_zero, comp_zero]
  rw [hη0] at hη
  have hi : i₀ = 0 := by
    have := congrArg (fun t => a⁻¹ • t) hη
    simpa [smul_smul, inv_mul_cancel₀ ha] using this.symm
  apply hne
  rw [← h₀₀, hi, zero_comp]

include hl in
/-- Multiplication by the unit summand on the left. -/
theorem inl_tensorHom_mul {a : k} (ha : a ≠ 0) (hη : η = a • i₀) {Z : C} (f : Z ⟶ A) :
    (i₀ ⊗ₘ f) ≫ μ = a⁻¹ • ((λ_ Z).hom ≫ f) := by
  rw [tensorHom_def'_assoc, inl_whiskerRight_mul hl ha hη, Linear.comp_smul,
    leftUnitor_naturality]

include hr in
/-- Multiplication by the unit summand on the right. -/
theorem tensorHom_inl_mul {a : k} (ha : a ≠ 0) (hη : η = a • i₀) {Z : C} (f : Z ⟶ A) :
    (f ⊗ₘ i₀) ≫ μ = a⁻¹ • ((ρ_ Z).hom ≫ f) := by
  rw [tensorHom_def_assoc, whiskerLeft_inl_mul hr ha hη, Linear.comp_smul,
    rightUnitor_naturality]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
include htot in
/-- Two morphisms out of `A ⊗ A` for `A = 𝟙 ⊕ X` are equal when they agree on the four
summands. -/
theorem tensor_hom_ext {Y : C} {f g : A ⊗ A ⟶ Y} (h00 : (i₀ ⊗ₘ i₀) ≫ f = (i₀ ⊗ₘ i₀) ≫ g)
    (h01 : (i₀ ⊗ₘ i₁) ≫ f = (i₀ ⊗ₘ i₁) ≫ g) (h10 : (i₁ ⊗ₘ i₀) ≫ f = (i₁ ⊗ₘ i₀) ≫ g)
    (h11 : (i₁ ⊗ₘ i₁) ≫ f = (i₁ ⊗ₘ i₁) ≫ g) : f = g := by
  calc f = 𝟙 (A ⊗ A) ≫ f := (Category.id_comp f).symm
    _ = 𝟙 (A ⊗ A) ≫ g := by
      rw [id_tensor_eq_sum (i₀ := i₀) (i₁ := i₁) htot]
      simp only [Preadditive.add_comp, Category.assoc, h00, h01, h10, h11]
    _ = g := Category.id_comp g

/-- Scalars come out of a tensor product of morphisms. -/
theorem smul_tensorHom_smul {W₁ W₂ Y₁ Y₂ : C} (r s : k) (f : W₁ ⟶ Y₁) (g : W₂ ⟶ Y₂) :
    (r • f) ⊗ₘ (s • g) = (r * s) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

include h₀₀ h₁₁ h₀₁ h₁₀ htot hX hU in
/-- Two separable algebras `A` and `A'` that are both direct sums `𝟙 ⊕ X`, where `X ⊗ X ≅ 𝟙`,
are isomorphic, by an isomorphism `A ≅ A'` that is a scalar on each of the two summands. -/
theorem exists_iso_unit_mul [IsAlgClosed k] {A' : C} {j₀ : 𝟙_ C ⟶ A'} {j₁ : X ⟶ A'}
    {q₀ : A' ⟶ 𝟙_ C} {q₁ : A' ⟶ X} (k₀₀ : j₀ ≫ q₀ = 𝟙 _) (k₁₁ : j₁ ≫ q₁ = 𝟙 _)
    (k₀₁ : j₀ ≫ q₁ = 0) (k₁₀ : j₁ ≫ q₀ = 0) (ktot : q₀ ≫ j₀ + q₁ ≫ j₁ = 𝟙 A')
    (hne : 𝟙 (𝟙_ C) ≠ 0) (ε : X ⊗ X ≅ 𝟙_ C)
    {η₁ : 𝟙_ C ⟶ A} {μ₁ : A ⊗ A ⟶ A} {η₂ : 𝟙_ C ⟶ A'} {μ₂ : A' ⊗ A' ⟶ A'}
    (hl₁ : η₁ ▷ A ≫ μ₁ = (λ_ A).hom) (hr₁ : A ◁ η₁ ≫ μ₁ = (ρ_ A).hom)
    (hl₂ : η₂ ▷ A' ≫ μ₂ = (λ_ A').hom) (hr₂ : A' ◁ η₂ ≫ μ₂ = (ρ_ A').hom)
    (hs₁ : ∃ σ : A ⟶ A ⊗ A, σ ≫ μ₁ = 𝟙 A ∧
      A ◁ σ ≫ (α_ A A A).inv ≫ μ₁ ▷ A = μ₁ ≫ σ ∧ σ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ₁ = μ₁ ≫ σ)
    (hs₂ : ∃ σ : A' ⟶ A' ⊗ A', σ ≫ μ₂ = 𝟙 A' ∧
      A' ◁ σ ≫ (α_ A' A' A').inv ≫ μ₂ ▷ A' = μ₂ ≫ σ ∧
        σ ▷ A' ≫ (α_ A' A' A').hom ≫ A' ◁ μ₂ = μ₂ ≫ σ) :
    ∃ φ : A ≅ A', η₁ ≫ φ.hom = η₂ ∧ μ₁ ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ μ₂ := by
  obtain ⟨a₁, ha₁, hη₁⟩ := exists_unit_eq_smul_inl h₀₀ htot hX hU hl₁ hne
  obtain ⟨a₂, ha₂, hη₂⟩ := exists_unit_eq_smul_inl k₀₀ ktot hX hU hl₂ hne
  obtain ⟨c₁, hc₁⟩ := exists_inr_tensor_inr_mul (i₁ := i₁) htot hX hU ε μ₁
  obtain ⟨c₂, hc₂⟩ := exists_inr_tensor_inr_mul (i₁ := j₁) ktot hX hU ε μ₂
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    obtain ⟨σ, h1, h2, h3⟩ := hs₁
    exact inr_tensor_inr_mul_ne_zero h₀₀ h₁₁ htot hX hU hl₁ hr₁ hne
      (id_ne_zero_of_tensor_self_iso hne ε) ha₁ hη₁ σ h1 h2 h3
      (by rw [hc₁, zero_smul])
  have hc₂0 : c₂ ≠ 0 := by
    rintro rfl
    obtain ⟨σ, h1, h2, h3⟩ := hs₂
    exact inr_tensor_inr_mul_ne_zero k₀₀ k₁₁ ktot hX hU hl₂ hr₂ hne
      (id_ne_zero_of_tensor_self_iso hne ε) ha₂ hη₂ σ h1 h2 h3
      (by rw [hc₂, zero_smul])
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (a₂ / a₁ * c₁ / c₂) (n := 2) (by norm_num)
  have hα0 : a₂ / a₁ ≠ 0 := div_ne_zero ha₂ ha₁
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hβ
    exact div_ne_zero (mul_ne_zero hα0 hc₁0) hc₂0 hβ.symm
  have hP00 : (p₀ ≫ j₀) ≫ (q₀ ≫ i₀) = p₀ ≫ i₀ := by
    rw [Category.assoc, ← Category.assoc j₀, k₀₀, Category.id_comp]
  have hP01 : (p₀ ≫ j₀) ≫ (q₁ ≫ i₁) = 0 := by
    rw [Category.assoc, ← Category.assoc j₀, k₀₁, zero_comp, comp_zero]
  have hP10 : (p₁ ≫ j₁) ≫ (q₀ ≫ i₀) = 0 := by
    rw [Category.assoc, ← Category.assoc j₁, k₁₀, zero_comp, comp_zero]
  have hP11 : (p₁ ≫ j₁) ≫ (q₁ ≫ i₁) = p₁ ≫ i₁ := by
    rw [Category.assoc, ← Category.assoc j₁, k₁₁, Category.id_comp]
  have hQ00 : (q₀ ≫ i₀) ≫ (p₀ ≫ j₀) = q₀ ≫ j₀ := by
    rw [Category.assoc, ← Category.assoc i₀, h₀₀, Category.id_comp]
  have hQ01 : (q₀ ≫ i₀) ≫ (p₁ ≫ j₁) = 0 := by
    rw [Category.assoc, ← Category.assoc i₀, h₀₁, zero_comp, comp_zero]
  have hQ10 : (q₁ ≫ i₁) ≫ (p₀ ≫ j₀) = 0 := by
    rw [Category.assoc, ← Category.assoc i₁, h₁₀, zero_comp, comp_zero]
  have hQ11 : (q₁ ≫ i₁) ≫ (p₁ ≫ j₁) = q₁ ≫ j₁ := by
    rw [Category.assoc, ← Category.assoc i₁, h₁₁, Category.id_comp]
  let φ : A ≅ A' :=
    { hom := (a₂ / a₁) • (p₀ ≫ j₀) + β • (p₁ ≫ j₁)
      inv := (a₂ / a₁)⁻¹ • (q₀ ≫ i₀) + β⁻¹ • (q₁ ≫ i₁)
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, hP00, hP01, hP10, hP11, smul_zero, add_zero, zero_add, smul_smul,
          inv_mul_cancel₀ hα0, inv_mul_cancel₀ hβ0, one_smul, htot]
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, hQ00, hQ01, hQ10, hQ11, smul_zero, add_zero, zero_add, smul_smul,
          mul_inv_cancel₀ hα0, mul_inv_cancel₀ hβ0, one_smul, ktot] }
  have hφ₀ : i₀ ≫ φ.hom = (a₂ / a₁) • j₀ := by
    change i₀ ≫ ((a₂ / a₁) • (p₀ ≫ j₀) + β • (p₁ ≫ j₁)) = _
    rw [Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, ← Category.assoc, h₀₀,
      Category.id_comp, ← Category.assoc, h₀₁, zero_comp, smul_zero, add_zero]
  have hφ₁ : i₁ ≫ φ.hom = β • j₁ := by
    change i₁ ≫ ((a₂ / a₁) • (p₀ ≫ j₀) + β • (p₁ ≫ j₁)) = _
    rw [Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, ← Category.assoc, h₁₀,
      zero_comp, smul_zero, zero_add, ← Category.assoc, h₁₁, Category.id_comp]
  refine ⟨φ, ?_, tensor_hom_ext (i₀ := i₀) (i₁ := i₁) htot ?_ ?_ ?_ ?_⟩
  · rw [hη₁, hη₂, Linear.smul_comp, hφ₀, smul_smul, mul_div_cancel₀ _ ha₁]
  · rw [← Category.assoc, inl_tensorHom_mul hl₁ ha₁ hη₁, tensorHom_comp_tensorHom_assoc, hφ₀,
      smul_tensorHom_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hφ₀,
      inl_tensorHom_mul hl₂ ha₂ hη₂, smul_smul]
    congr 1
    field_simp
  · rw [← Category.assoc, inl_tensorHom_mul hl₁ ha₁ hη₁, tensorHom_comp_tensorHom_assoc, hφ₀,
      hφ₁, smul_tensorHom_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hφ₁,
      inl_tensorHom_mul hl₂ ha₂ hη₂, smul_smul]
    congr 1
    field_simp
  · rw [← Category.assoc, tensorHom_inl_mul hr₁ ha₁ hη₁, tensorHom_comp_tensorHom_assoc, hφ₀,
      hφ₁, smul_tensorHom_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hφ₁,
      tensorHom_inl_mul hr₂ ha₂ hη₂, smul_smul]
    congr 1
    field_simp
  · rw [← Category.assoc, hc₁, tensorHom_comp_tensorHom_assoc, hφ₁, smul_tensorHom_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hφ₀, hc₂, smul_smul]
    congr 1
    rw [← pow_two, hβ]
    field_simp

end UnitSum

section Condensable

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C]

omit [MonoidalPreadditive C] [BraidedCategory C] in
/-- The data of a direct sum decomposition `A ≅ 𝟙 ⊕ X`, from a bilimit bicone. -/
theorem exists_unitSum_of_isBilimit {A X : C} (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit)
    (e : A ≅ b.pt) :
    ∃ (i₀ : 𝟙_ C ⟶ A) (i₁ : X ⟶ A) (p₀ : A ⟶ 𝟙_ C) (p₁ : A ⟶ X), i₀ ≫ p₀ = 𝟙 _ ∧
      i₁ ≫ p₁ = 𝟙 _ ∧ i₀ ≫ p₁ = 0 ∧ i₁ ≫ p₀ = 0 ∧ p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 A := by
  refine ⟨b.inl ≫ e.inv, b.inr ≫ e.inv, e.hom ≫ b.fst, e.hom ≫ b.snd, by simp, by simp,
    by simp, by simp, ?_⟩
  calc (e.hom ≫ b.fst) ≫ (b.inl ≫ e.inv) + (e.hom ≫ b.snd) ≫ (b.inr ≫ e.inv)
      = e.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ e.inv := by simp
    _ = 𝟙 A := by rw [IsBilimit.binary_total hb]; simp

open MonObj in
omit [IsAlgClosed k] in
/-- **The normal form of a condensable algebra on `𝟙 ⊕ X`.**  In a braided linear monoidal
category let `X` be an object with `X ⊗ X ≅ 𝟙`, and let `A` be a condensable algebra whose
underlying object is a direct sum of the unit object and `X`.  Then the direct sum
decomposition can be chosen so that the unit of `A` is the inclusion of the summand `𝟙`, and
the multiplication of `A`, restricted to `X ⊗ X`, is an isomorphism `X ⊗ X ≅ 𝟙` followed by
the unit of `A`. -/
theorem exists_iso_unit_eq_inl_of_isCondensable {A X : C} [MonObj A]
    (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) (e : A ≅ b.pt) (ε : X ⊗ X ≅ 𝟙_ C)
    (h : IsCondensable k A) :
    ∃ e' : A ≅ b.pt, η[A] ≫ e'.hom = b.inl ∧
      ∃ φ : X ⊗ X ≅ 𝟙_ C,
        ((b.inr ≫ e'.inv) ⊗ₘ (b.inr ≫ e'.inv)) ≫ μ[A] = φ.hom ≫ η[A] := by
  obtain ⟨-, hs, hconn⟩ := h
  have h₀₀ : (b.inl ≫ e.inv) ≫ (e.hom ≫ b.fst) = 𝟙 _ := by simp
  have h₁₁ : (b.inr ≫ e.inv) ≫ (e.hom ≫ b.snd) = 𝟙 _ := by simp
  have h₀₁ : (b.inl ≫ e.inv) ≫ (e.hom ≫ b.snd) = 0 := by simp
  have htot :
      (e.hom ≫ b.fst) ≫ (b.inl ≫ e.inv) + (e.hom ≫ b.snd) ≫ (b.inr ≫ e.inv) = 𝟙 A := by
    calc (e.hom ≫ b.fst) ≫ (b.inl ≫ e.inv) + (e.hom ≫ b.snd) ≫ (b.inr ≫ e.inv)
        = e.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ e.inv := by simp
      _ = 𝟙 A := by rw [IsBilimit.binary_total hb]; simp
  obtain ⟨g, hg, hspan⟩ := finrank_eq_one_iff'.1 hconn
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h => hg (by rw [← Category.id_comp g, h, zero_comp])
  have hi₀ : b.inl ≫ e.inv ≠ 0 := fun h => hne (by rw [← h₀₀, h, zero_comp])
  obtain ⟨s, hs'⟩ := hspan (b.inl ≫ e.inv)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hi₀ (by rw [← hs', zero_smul])
  have hall : ∀ f : 𝟙_ C ⟶ A, ∃ c : k, f = c • (b.inl ≫ e.inv) := by
    intro f
    obtain ⟨t, ht⟩ := hspan f
    exact ⟨t * s⁻¹, by
      rw [← ht, ← hs', smul_smul, _root_.mul_assoc, inv_mul_cancel₀ hs0, _root_.mul_one]⟩
  have hX : ∀ f : 𝟙_ C ⟶ X, f = 0 := by
    intro f
    obtain ⟨c, hc⟩ := hall (f ≫ b.inr ≫ e.inv)
    calc f = (f ≫ b.inr ≫ e.inv) ≫ (e.hom ≫ b.snd) := by simp
      _ = 0 := by rw [hc, Linear.smul_comp, h₀₁, smul_zero]
  have hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _ := by
    intro f
    obtain ⟨c, hc⟩ := hall (f ≫ b.inl ≫ e.inv)
    exact ⟨c, by
      calc f = (f ≫ b.inl ≫ e.inv) ≫ (e.hom ≫ b.fst) := by simp
        _ = c • 𝟙 _ := by rw [hc, Linear.smul_comp, h₀₀]⟩
  obtain ⟨a, ha, hη⟩ :=
    UnitSum.exists_unit_eq_smul_inl h₀₀ htot hX hU (MonObj.one_mul A) hne
  obtain ⟨c, hc⟩ :=
    UnitSum.exists_inr_tensor_inr_mul (i₁ := b.inr ≫ e.inv) htot hX hU ε μ[A]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨σ, h1, h2, h3⟩ := hs
    exact UnitSum.inr_tensor_inr_mul_ne_zero h₀₀ h₁₁ htot hX hU (MonObj.one_mul A)
      (MonObj.mul_one A) hne (UnitSum.id_ne_zero_of_tensor_self_iso hne ε) ha hη σ h1 h2 h3
      (by rw [hc, zero_smul])
  have htot' : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := IsBilimit.binary_total hb
  let t : b.pt ≅ b.pt :=
    { hom := a⁻¹ • (b.fst ≫ b.inl) + b.snd ≫ b.inr
      inv := a • (b.fst ≫ b.inl) + b.snd ≫ b.inr
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, BinaryBicone.inl_fst_assoc,
          BinaryBicone.inr_snd_assoc, BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc,
          zero_comp, comp_zero, smul_zero, add_zero, zero_add, smul_smul,
          mul_inv_cancel₀ ha, one_smul]
        exact htot'
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, BinaryBicone.inl_fst_assoc,
          BinaryBicone.inr_snd_assoc, BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc,
          zero_comp, comp_zero, smul_zero, add_zero, zero_add, smul_smul,
          inv_mul_cancel₀ ha, one_smul]
        exact htot' }
  have hinr : b.inr ≫ (e ≪≫ t).inv = b.inr ≫ e.inv := by
    simp [t]
  refine ⟨e ≪≫ t, ?_, ⟨(c * a⁻¹) • ε.hom, (a * c⁻¹) • ε.inv, ?_, ?_⟩, ?_⟩
  · rw [hη]
    simp [t, smul_smul, inv_mul_cancel₀ ha]
  · have h1 : a * c⁻¹ * (c * a⁻¹) = 1 := by field_simp
    simp [smul_smul, h1]
  · have h1 : c * a⁻¹ * (a * c⁻¹) = 1 := by field_simp
    simp [smul_smul, h1]
  · have h1 : a * (c * a⁻¹) = c := by field_simp
    rw [hinr, hc, hη]
    simp [smul_smul, h1]

/-- **The condensable algebra on `𝟙 ⊕ X` is unique.**  In a braided linear monoidal category
over an algebraically closed field, let `X` be an object with `X ⊗ X ≅ 𝟙`.  Any two
condensable algebras whose underlying objects are direct sums of the unit object and `X` are
isomorphic as algebras, by an isomorphism that is a scalar on each of the two summands.  So
the condensation of `𝟙 ⊕ X` does not depend on the algebra structure chosen. -/
theorem nonempty_mon_iso_of_isCondensable {A₁ A₂ X : C} [MonObj A₁] [MonObj A₂]
    (b₁ : BinaryBicone (𝟙_ C) X) (hb₁ : b₁.IsBilimit) (e₁ : A₁ ≅ b₁.pt)
    (b₂ : BinaryBicone (𝟙_ C) X) (hb₂ : b₂.IsBilimit) (e₂ : A₂ ≅ b₂.pt) (ε : X ⊗ X ≅ 𝟙_ C)
    (h₁ : IsCondensable k A₁) (h₂ : IsCondensable k A₂) :
    Nonempty (Mon.mk A₁ ≅ Mon.mk A₂) := by
  obtain ⟨-, hs₁, hconn⟩ := h₁
  obtain ⟨-, hs₂, -⟩ := h₂
  obtain ⟨i₀, i₁, p₀, p₁, h₀₀, h₁₁, h₀₁, h₁₀, htot⟩ := exists_unitSum_of_isBilimit b₁ hb₁ e₁
  obtain ⟨j₀, j₁, q₀, q₁, k₀₀, k₁₁, k₀₁, k₁₀, ktot⟩ := exists_unitSum_of_isBilimit b₂ hb₂ e₂
  obtain ⟨g, hg, hspan⟩ := finrank_eq_one_iff'.1 hconn
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h => hg (by rw [← Category.id_comp g, h, zero_comp])
  have hi₀ : i₀ ≠ 0 := fun h => hne (by rw [← h₀₀, h, zero_comp])
  obtain ⟨s, hs⟩ := hspan i₀
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hi₀ (by rw [← hs, zero_smul])
  have hall : ∀ f : 𝟙_ C ⟶ A₁, ∃ c : k, f = c • i₀ := by
    intro f
    obtain ⟨t, ht⟩ := hspan f
    exact ⟨t * s⁻¹, by rw [← ht, ← hs, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]⟩
  have hX : ∀ f : 𝟙_ C ⟶ X, f = 0 := by
    intro f
    obtain ⟨c, hc⟩ := hall (f ≫ i₁)
    calc f = (f ≫ i₁) ≫ p₁ := by rw [Category.assoc, h₁₁, Category.comp_id]
      _ = 0 := by rw [hc, Linear.smul_comp, h₀₁, smul_zero]
  have hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _ := by
    intro f
    obtain ⟨c, hc⟩ := hall (f ≫ i₀)
    exact ⟨c, by
      calc f = (f ≫ i₀) ≫ p₀ := by rw [Category.assoc, h₀₀, Category.comp_id]
        _ = c • 𝟙 _ := by rw [hc, Linear.smul_comp, h₀₀]⟩
  obtain ⟨φ, hφ₁, hφ₂⟩ := UnitSum.exists_iso_unit_mul h₀₀ h₁₁ h₀₁ h₁₀ htot hX hU k₀₀ k₁₁ k₀₁
    k₁₀ ktot hne ε (MonObj.one_mul A₁) (MonObj.mul_one A₁) (MonObj.one_mul A₂)
    (MonObj.mul_one A₂) hs₁ hs₂
  exact ⟨Mon.mkIso (M := Mon.mk A₁) (N := Mon.mk A₂) φ hφ₁ hφ₂⟩

end Condensable

end TensorCat
