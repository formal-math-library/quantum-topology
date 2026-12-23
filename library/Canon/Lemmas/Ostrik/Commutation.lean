/-
Commutativity of an algebra in a braided category from morphisms that generate it.
-/
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Commutativity is inherited from generators

Two morphisms `g : W ⟶ A`, `h : U ⟶ A` into an algebra of a braided monoidal category commute when
the braiding followed by the product of `h` and `g` is the product of `g` and `h`. The morphisms
that commute with a fixed one on either side are closed under products and precomposition, so an
algebra is commutative if the inclusions of its summands, or morphisms that generate them, commute
with each other.

* `TensorCat.Ostrik.Commute`: the relation.
* `TensorCat.Ostrik.Commute.mul_left`, `TensorCat.Ostrik.Commute.mul_right`: closure under
  products, from the hexagon identities.
* `TensorCat.Ostrik.braiding_mul_left_smul`: scalars of commutation multiply on products.
* `TensorCat.Ostrik.isCommMonObj_of_decomposition`: commutativity from the inclusions of the
  summands.
-/

namespace TensorCat.Ostrik

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- The morphisms `g` and `h` into the algebra `A` commute along the braiding. -/
def Commute {W U : C} (g : W ⟶ A) (h : U ⟶ A) : Prop :=
  (β_ W U).hom ≫ (h ⊗ₘ g) ≫ μ[A] = (g ⊗ₘ h) ≫ μ[A]

/-- Precomposition in the first morphism keeps commutation. -/
theorem Commute.comp_left {W W' U : C} {g : W ⟶ A} {h : U ⟶ A} (hgh : Commute g h)
    (e : W' ⟶ W) : Commute (e ≫ g) h := by
  unfold Commute at *
  have h1 : (β_ W' U).hom ≫ U ◁ e = e ▷ U ≫ (β_ W U).hom :=
    (BraidedCategory.braiding_naturality_left e U).symm
  have h2 : (h ⊗ₘ (e ≫ g)) = U ◁ e ≫ (h ⊗ₘ g) := by simp [tensorHom_def']
  rw [h2, Category.assoc, reassoc_of% h1, hgh, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- Precomposition in the second morphism keeps commutation. -/
theorem Commute.comp_right {W U U' : C} {g : W ⟶ A} {h : U ⟶ A} (hgh : Commute g h)
    (e : U' ⟶ U) : Commute g (e ≫ h) := by
  unfold Commute at *
  have h1 : (β_ W U').hom ≫ e ▷ W = W ◁ e ≫ (β_ W U).hom :=
    (BraidedCategory.braiding_naturality_right W e).symm
  have h2 : ((e ≫ h) ⊗ₘ g) = e ▷ W ≫ (h ⊗ₘ g) := by simp [tensorHom_def]
  rw [h2, Category.assoc, reassoc_of% h1, hgh, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- The unit commutes with every morphism. -/
theorem commute_one_left {U : C} (h : U ⟶ A) : Commute η[A] h := by
  unfold Commute
  have e1 : (h ⊗ₘ η[A]) ≫ μ[A] = (ρ_ U).hom ≫ h := by
    rw [tensorHom_def, Category.assoc, mul_one, rightUnitor_naturality]
  have e2 : (η[A] ⊗ₘ h) ≫ μ[A] = (λ_ U).hom ≫ h := by
    rw [tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]
  rw [e1, e2, ← Category.assoc, braiding_rightUnitor]

omit [BraidedCategory C] in
/-- The product of three morphisms is associative. -/
theorem tensorHom_mul_assoc {X Y Z : C} (a : X ⟶ A) (b : Y ⟶ A) (c : Z ⟶ A) :
    ((a ⊗ₘ b) ≫ μ[A] ⊗ₘ c) ≫ μ[A] = (α_ X Y Z).hom ≫ (a ⊗ₘ (b ⊗ₘ c) ≫ μ[A]) ≫ μ[A] := by
  calc ((a ⊗ₘ b) ≫ μ[A] ⊗ₘ c) ≫ μ[A] = (((a ⊗ₘ b) ⊗ₘ c) ≫ μ[A] ▷ A) ≫ μ[A] := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    _ = ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := by
        rw [Category.assoc, MonObj.mul_assoc]
    _ = (α_ X Y Z).hom ≫ (a ⊗ₘ (b ⊗ₘ c)) ≫ A ◁ μ[A] ≫ μ[A] := by
        rw [associator_naturality_assoc]
    _ = _ := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A morphism that commutes with `g₁` and `g₂` commutes with their product. -/
theorem Commute.mul_left {W₁ W₂ U : C} {g₁ : W₁ ⟶ A} {g₂ : W₂ ⟶ A} {h : U ⟶ A}
    (h₁ : Commute g₁ h) (h₂ : Commute g₂ h) : Commute ((g₁ ⊗ₘ g₂) ≫ μ[A]) h := by
  unfold Commute at *
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc]
  have eL : (h ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ[A]) ≫ μ[A] =
      (α_ U W₁ W₂).inv ≫ ((h ⊗ₘ g₁) ≫ μ[A] ⊗ₘ g₂) ≫ μ[A] := by
    rw [tensorHom_mul_assoc, Iso.inv_hom_id_assoc]
  rw [eL, Iso.hom_inv_id_assoc]
  have e1 : (β_ W₁ U).hom ▷ W₂ ≫ ((h ⊗ₘ g₁) ≫ μ[A] ⊗ₘ g₂) = ((g₁ ⊗ₘ h) ≫ μ[A] ⊗ₘ g₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, h₁]
  rw [reassoc_of% e1, tensorHom_mul_assoc, Iso.inv_hom_id_assoc]
  have e2 : W₁ ◁ (β_ W₂ U).hom ≫ (g₁ ⊗ₘ (h ⊗ₘ g₂) ≫ μ[A]) = (g₁ ⊗ₘ (g₂ ⊗ₘ h) ≫ μ[A]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h₂]
  rw [reassoc_of% e2, tensorHom_mul_assoc]

/-- A morphism that commutes with `h₁` and `h₂` commutes with their product. -/
theorem Commute.mul_right {W U₁ U₂ : C} {g : W ⟶ A} {h₁ : U₁ ⟶ A} {h₂ : U₂ ⟶ A}
    (c₁ : Commute g h₁) (c₂ : Commute g h₂) : Commute g ((h₁ ⊗ₘ h₂) ≫ μ[A]) := by
  unfold Commute at *
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [tensorHom_mul_assoc, Iso.inv_hom_id_assoc]
  have e1 : U₁ ◁ (β_ W U₂).hom ≫ (h₁ ⊗ₘ (h₂ ⊗ₘ g) ≫ μ[A]) = (h₁ ⊗ₘ (g ⊗ₘ h₂) ≫ μ[A]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, c₂]
  rw [reassoc_of% e1, ← tensorHom_mul_assoc]
  have e2 : (β_ W U₁).hom ▷ U₂ ≫ ((h₁ ⊗ₘ g) ≫ μ[A] ⊗ₘ h₂) = ((g ⊗ₘ h₁) ≫ μ[A] ⊗ₘ h₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, c₁]
  rw [reassoc_of% e2, tensorHom_mul_assoc, Iso.inv_hom_id_assoc]

/-- Every morphism commutes with the unit. -/
theorem commute_one_right {W : C} (g : W ⟶ A) : Commute g η[A] := by
  unfold Commute
  have e1 : (η[A] ⊗ₘ g) ≫ μ[A] = (λ_ W).hom ≫ g := by
    rw [tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]
  have e2 : (g ⊗ₘ η[A]) ≫ μ[A] = (ρ_ W).hom ≫ g := by
    rw [tensorHom_def, Category.assoc, mul_one, rightUnitor_naturality]
  rw [e1, e2, ← Category.assoc, braiding_leftUnitor]

/-- If the double braiding is trivial, commutation is symmetric. -/
theorem Commute.symm_of_monodromy {W U : C} {g : W ⟶ A} {h : U ⟶ A} (hgh : Commute g h)
    (hm : (β_ U W).hom ≫ (β_ W U).hom = 𝟙 (U ⊗ W)) : Commute h g := by
  unfold Commute at *
  rw [← hgh, reassoc_of% hm]

variable [Preadditive C] [MonoidalPreadditive C]

/-- **An algebra is commutative** if the inclusions of its summands commute with each other. -/
theorem isCommMonObj_of_decomposition {ι : Type*} {X : ι → C} (D : Decomposition X A)
    (h : ∀ i j, Commute (D.ι i) (D.ι j)) : IsCommMonObj A := by
  classical
  have hsum : ∀ (s t : Finset (Fin D.n)),
      Commute (∑ i ∈ s, D.π i ≫ D.ι i) (∑ j ∈ t, D.π j ≫ D.ι j) := fun s t => by
    unfold Commute
    simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (((h j i).comp_left (D.π j)).comp_right (D.π i))
  have := hsum Finset.univ Finset.univ
  rw [D.total] at this
  exact ⟨by simpa [Commute] using this⟩

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

omit [BraidedCategory C] [MonObj A] in
/-- A scalar leaves the left factor of a tensor product of morphisms. -/
theorem smul_tensorHom (r : k) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]

omit [BraidedCategory C] [MonObj A] in
/-- A scalar leaves the right factor of a tensor product of morphisms. -/
theorem tensorHom_smul (r : k) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]

/-- Scalar multiples of commuting morphisms commute. -/
theorem Commute.smul {W U : C} {g : W ⟶ A} {h : U ⟶ A} (hgh : Commute g h) (r t : k) :
    Commute (r • g) (t • h) := by
  unfold Commute at *
  rw [smul_tensorHom, tensorHom_smul, smul_tensorHom, tensorHom_smul, smul_comm t r]
  simp only [Linear.smul_comp, Linear.comp_smul, hgh]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A scalar of commutation is kept by precomposition. -/
theorem braiding_comp_left_smul {W W' U : C} {g : W ⟶ A} {h : U ⟶ A} {a : k}
    (hgh : (β_ W U).hom ≫ (h ⊗ₘ g) ≫ μ[A] = a • ((g ⊗ₘ h) ≫ μ[A])) (e : W' ⟶ W) :
    (β_ W' U).hom ≫ (h ⊗ₘ (e ≫ g)) ≫ μ[A] = a • (((e ≫ g) ⊗ₘ h) ≫ μ[A]) := by
  have h1 : (β_ W' U).hom ≫ U ◁ e = e ▷ U ≫ (β_ W U).hom :=
    (BraidedCategory.braiding_naturality_left e U).symm
  have h2 : (h ⊗ₘ (e ≫ g)) = U ◁ e ≫ (h ⊗ₘ g) := by simp [tensorHom_def']
  rw [h2, Category.assoc, reassoc_of% h1, hgh, Linear.comp_smul, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The scalars of commutation with a morphism multiply on products. -/
theorem braiding_mul_left_smul {W₁ W₂ U : C} {g₁ : W₁ ⟶ A} {g₂ : W₂ ⟶ A} {h : U ⟶ A} {a b : k}
    (h₁ : (β_ W₁ U).hom ≫ (h ⊗ₘ g₁) ≫ μ[A] = a • ((g₁ ⊗ₘ h) ≫ μ[A]))
    (h₂ : (β_ W₂ U).hom ≫ (h ⊗ₘ g₂) ≫ μ[A] = b • ((g₂ ⊗ₘ h) ≫ μ[A])) :
    (β_ (W₁ ⊗ W₂) U).hom ≫ (h ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ[A]) ≫ μ[A] =
      (a * b) • ((((g₁ ⊗ₘ g₂) ≫ μ[A]) ⊗ₘ h) ≫ μ[A]) := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc]
  have eL : (h ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ[A]) ≫ μ[A] =
      (α_ U W₁ W₂).inv ≫ ((h ⊗ₘ g₁) ≫ μ[A] ⊗ₘ g₂) ≫ μ[A] := by
    rw [tensorHom_mul_assoc, Iso.inv_hom_id_assoc]
  rw [eL, Iso.hom_inv_id_assoc]
  have e1 : (β_ W₁ U).hom ▷ W₂ ≫ ((h ⊗ₘ g₁) ≫ μ[A] ⊗ₘ g₂) =
      a • ((g₁ ⊗ₘ h) ≫ μ[A] ⊗ₘ g₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, h₁, smul_tensorHom]
  rw [reassoc_of% e1, Linear.smul_comp, tensorHom_mul_assoc]
  simp only [Linear.comp_smul, Iso.inv_hom_id_assoc]
  have e2 : W₁ ◁ (β_ W₂ U).hom ≫ (g₁ ⊗ₘ (h ⊗ₘ g₂) ≫ μ[A]) =
      b • (g₁ ⊗ₘ (g₂ ⊗ₘ h) ≫ μ[A]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h₂, tensorHom_smul]
  rw [reassoc_of% e2, tensorHom_mul_assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]

end TensorCat.Ostrik
