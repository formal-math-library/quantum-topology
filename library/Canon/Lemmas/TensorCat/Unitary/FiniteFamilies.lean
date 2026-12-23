/-
Unitary fusion categories are the fusion categories with a monoidal dagger that is positive on
finite families of morphisms.
-/
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive

/-!
# Unitary fusion categories by finite families of morphisms

A fusion category over `ℂ` with a dagger is a unitary fusion category (`TensorCat.IsCStarFusion`)
if and only if, for every finite family of morphisms `fᵢ : X ⟶ Yᵢ` out of one object, the sum of
the `fᵢ† ∘ fᵢ` vanishes only when every `fᵢ` does, the dagger of a tensor product of morphisms is
the tensor product of the daggers, and the associator and the two unitors are unitary
(`TensorCat.isCStarFusion_iff_forall_sum_eq_zero`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions
open scoped ComplexOrder

/-- In a semisimple C*-category a sum of morphisms `fᵢ ≫ fᵢ†` vanishes only when every `fᵢ`
does. -/
theorem eq_zero_of_sum_comp_dagger {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [IsLocallyFinite ℂ D] [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] {ι : Type*}
    [Fintype ι] {X : D} {Y : ι → D} (f : ∀ i, X ⟶ Y i) (h : ∑ i, f i ≫ dagger (f i) = 0) (i : ι) :
    f i = 0 := by
  by_contra hi
  obtain ⟨S, _, w, hw⟩ := exists_simple_comp_ne_zero (f i) hi
  have hs : ∑ j, daggerInner (w ≫ f j) (w ≫ f j) = 0 := by
    apply smul_id_injective ℂ (id_nonzero S)
    simp only [Finset.sum_smul, ← comp_dagger_eq_daggerInner_smul, zero_smul, dagger_comp,
      Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (f _) (dagger (f _)) (dagger w)]
    rw [← Preadditive.sum_comp, h, Limits.zero_comp, Limits.comp_zero]
  exact hw ((daggerInner_self_eq_zero_iff _).1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    daggerInner_self_nonneg (w ≫ f j)).1 hs i (Finset.mem_univ i)))

/-- **Unitary fusion categories by finite families.** A fusion category over `ℂ` with a dagger is
a unitary fusion category if and only if

* for every finite family of morphisms `fᵢ : X ⟶ Yᵢ`, the sum of the endomorphisms `fᵢ† ∘ fᵢ` of
  `X` vanishes only when every `fᵢ` does;
* the dagger of a tensor product of morphisms is the tensor product of their daggers;
* the associator and the two unitors are unitary. -/
theorem isCStarFusion_iff_forall_sum_eq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] :
    IsCStarFusion C ↔
      (∀ (ι : Type) [Fintype ι] (X : C) (Y : ι → C) (f : ∀ i, X ⟶ Y i),
        ∑ i, f i ≫ dagger (f i) = 0 → ∀ i, f i = 0) ∧
      (∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
      (∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv) ∧
      (∀ X : C, dagger (λ_ X).hom = (λ_ X).inv) ∧ ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv := by
  refine ⟨fun _ => ⟨fun ι _ X Y f h => eq_zero_of_sum_comp_dagger f h,
    IsProperMonoidalDagger.dagger_tensorHom, IsProperMonoidalDagger.dagger_associator,
    IsProperMonoidalDagger.dagger_leftUnitor, IsProperMonoidalDagger.dagger_rightUnitor⟩, ?_⟩
  rintro ⟨h, h₁, h₂, h₃, h₄⟩
  have : IsProperMonoidalDagger C :=
    { eq_zero_of_dagger_comp_self := fun {X Y} f hf => by
        have h0 := h Unit Y (fun _ => X) (fun _ => dagger f) (by simpa [dagger_dagger] using hf) ()
        simpa [dagger_dagger] using congrArg dagger h0
      dagger_tensorHom := h₁
      dagger_associator := h₂
      dagger_leftUnitor := h₃
      dagger_rightUnitor := h₄ }
  exact isCStarFusion_of_isPositiveDagger (isPositiveDagger_of_add_eq_zero fun {X Y Z} a b hab =>
    h Bool X (fun i => cond i Y Z) (fun | true => a | false => b) (by simpa using hab) true)

end TensorCat
