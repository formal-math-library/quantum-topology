/-
Von Neumann regular morphisms in the extension of scalars of a linear category.
-/
import Canon.Lemmas.Algebra.RegularBaseChange
import Canon.Lemmas.TensorCat.ScalarExt.End
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Regular morphisms of the extension of scalars

A morphism `f` of a category is von Neumann regular when `f ≫ g ≫ f = f` for some `g`.

Let `k` be a field of characteristic zero, `L` a field extension of `k`, and `C` a `k`-linear
category with finite biproducts and finite-dimensional morphism spaces all of whose morphisms
are regular. Then every morphism of `TensorCat.ScalarExt k L C` is regular
(`TensorCat.ScalarExt.exists_comp_comp_eq`).

A morphism `f : X ⟶ Y` of the extension is a corner of the endomorphism `p₁ ≫ f ≫ i₂` of the
image of `X ⊞ Y`, where `p₁` and `i₂` are the images of the first projection and of the second
inclusion. The endomorphism algebra of that image is `L ⊗[k] End (X ⊞ Y)`
(`TensorCat.ScalarExt.endAlgEquiv`), the extension of scalars of a regular algebra of finite
dimension over `k`, and such an algebra stays regular under extension of scalars in
characteristic zero (`Algebra.TensorProduct.exists_mul_mul_eq_of_charZero`).
-/

universe w w' v u

namespace TensorCat.ScalarExt

open CategoryTheory CategoryTheory.Limits TensorProduct

variable {k : Type w} [Field k] [CharZero k] {L : Type w'} [Field L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- Every morphism of the extension of scalars of `C` from a field `k` of characteristic zero
to a field `L` is von Neumann regular, if `C` has finite biproducts, finite-dimensional
morphism spaces, and every morphism of `C` is von Neumann regular. -/
theorem exists_comp_comp_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {X Y : ScalarExt k L C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  -- the images of the structure maps of the biproduct `X ⊞ Y`
  let Z : ScalarExt k L C := ⟨X ⊞ Y⟩
  let i₁ : (⟨X⟩ : ScalarExt k L C) ⟶ Z := (embedding k L C).map biprod.inl
  let p₁ : Z ⟶ (⟨X⟩ : ScalarExt k L C) := (embedding k L C).map biprod.fst
  let i₂ : (⟨Y⟩ : ScalarExt k L C) ⟶ Z := (embedding k L C).map biprod.inr
  let p₂ : Z ⟶ (⟨Y⟩ : ScalarExt k L C) := (embedding k L C).map biprod.snd
  have h1 : i₁ ≫ p₁ = 𝟙 _ := by
    change (embedding k L C).map _ ≫ (embedding k L C).map _ = 𝟙 ((embedding k L C).obj X)
    rw [← CategoryTheory.Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have h2 : i₂ ≫ p₂ = 𝟙 _ := by
    change (embedding k L C).map _ ≫ (embedding k L C).map _ = 𝟙 ((embedding k L C).obj Y)
    rw [← CategoryTheory.Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  -- `f` as an endomorphism of the image of `X ⊞ Y`, an element of `L ⊗[k] End (X ⊞ Y)`
  let x : End Z := p₁ ≫ f ≫ i₂
  have : Module.Finite k (End (X ⊞ Y)) := hfin (X ⊞ Y) (X ⊞ Y)
  have hA : ∀ a : End (X ⊞ Y), ∃ b : End (X ⊞ Y), a * b * a = a := by
    intro a
    obtain ⟨b, hb⟩ := hreg (show X ⊞ Y ⟶ X ⊞ Y from a)
    exact ⟨b, by simpa [End.mul_def] using hb⟩
  obtain ⟨y', hy'⟩ := Algebra.TensorProduct.exists_mul_mul_eq_of_charZero L hA (endAlgEquiv Z x)
  let y : End Z := (endAlgEquiv Z).symm y'
  have hxy : x ≫ y ≫ x = x := by
    have h : x * y * x = x := by
      apply (endAlgEquiv Z).injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, hy']
    rw [End.mul_def, End.mul_def] at h
    exact h
  refine ⟨i₂ ≫ y ≫ p₁, ?_⟩
  calc f ≫ (i₂ ≫ y ≫ p₁) ≫ f
      = (i₁ ≫ p₁) ≫ f ≫ (i₂ ≫ y ≫ p₁) ≫ f ≫ i₂ ≫ p₂ := by
        rw [h1, h2, Category.id_comp, Category.comp_id]
    _ = i₁ ≫ (x ≫ y ≫ x) ≫ p₂ := by
        simp only [x, Category.assoc]
    _ = i₁ ≫ x ≫ p₂ := by rw [hxy]
    _ = (i₁ ≫ p₁) ≫ f ≫ i₂ ≫ p₂ := by
        simp only [x, Category.assoc]
    _ = f := by
        rw [h1, h2, Category.id_comp, Category.comp_id]

end TensorCat.ScalarExt
