/-
The multiplicity of the unit in the alternating powers, computed by the word data.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.CategoryWords
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.FreeCount
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The word data count the unit in alternating products

In a tensor category with the word data of `g` and `τ`, let `M` have the classes of `1 + g` and
`T` those of `1 + τ`. Then the multiplicity of the unit in `(T ⊗ M) ^ n` is
`WordData.boxCount`.

## Main results

* `FarTopology.Subfactor.finrank_unit_hom_iterate_eq_boxCount`
* `FarTopology.Subfactor.finrank_unit_hom_iterate_fullSubcategory`
-/

open CategoryTheory MonoidalCategory Module TensorCat CategoryTheory.Semisimple

universe v u

namespace FarTopology.Subfactor

section Count

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The product with an object whose classes are those of `1 + S` adds the product with `S`. -/
theorem classVec_tensor_of_classVec_eq_add [Simple (𝟙_ C)] {A S : C} [Simple S]
    (hA : classVec A =
      Finsupp.single (SimpleClass.mk (𝟙_ C)) 1 + Finsupp.single (SimpleClass.mk S) 1)
    (X : C) : classVec (A ⊗ X) =
      classVec X + (classVec X).sum fun a c => c • classVec (S ⊗ a.out) := by
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨eS⟩ := SimpleClass.nonempty_out_mk_iso S
  have h : ∀ a : SimpleClass C,
      classVec (A ⊗ a.out) = Finsupp.single a 1 + classVec (S ⊗ a.out) := fun a => by
    rw [classVec_tensor_right, hA, Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul,
      classVec_congr (whiskerRightIso e1 a.out ≪≫ λ_ a.out), classVec_simple,
      SimpleClass.mk_out, classVec_congr (whiskerRightIso eS a.out)]
  rw [classVec_tensor_left]
  simp only [h, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_add,
    Finsupp.sum_single]

/-- **The multiplicity of the unit in the alternating products.** -/
theorem finrank_unit_hom_iterate_eq_boxCount [Simple (𝟙_ C)] {g τ M T : C} [Simple g] [Simple τ]
    (W : WordData (SimpleClass C)) (he : W.e = SimpleClass.mk (𝟙_ C))
    (hG : ∀ a, classVec (g ⊗ a.out) = Finsupp.single (W.G a) 1)
    (hT : ∀ a, classVec (τ ⊗ a.out) = W.T a)
    (hM : classVec M =
      Finsupp.single (SimpleClass.mk (𝟙_ C)) 1 + Finsupp.single (SimpleClass.mk g) 1)
    (hTτ : classVec T =
      Finsupp.single (SimpleClass.mk (𝟙_ C)) 1 + Finsupp.single (SimpleClass.mk τ) 1)
    (n : ℕ) :
    finrank ℂ (𝟙_ C ⟶ (fun Y : C => T ⊗ (M ⊗ Y))^[n] (𝟙_ C)) = W.boxCount n := by
  have hg : ∀ X : C, classVec (M ⊗ X) = classVec X + W.gVec (classVec X) := fun X => by
    rw [classVec_tensor_of_classVec_eq_add hM]
    simp only [hG, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  have hτ : ∀ X : C, classVec (T ⊗ X) = classVec X + W.tauVec (classVec X) := fun X => by
    rw [classVec_tensor_of_classVec_eq_add hTτ]
    simp only [hT]
    rfl
  have key : ∀ m, classVec ((fun Y : C => T ⊗ (M ⊗ Y))^[m] (𝟙_ C)) =
      ((fun v => v + W.tauVec v) ∘ fun v => v + W.gVec v)^[m] (Finsupp.single W.e 1) := fun m => by
    induction m with
    | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, classVec_simple, he]
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hτ, hg]
      rfl
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  rw [WordData.boxCount, ← key, he, classVec_apply]
  exact (Linear.homCongr ℂ e1.symm (Iso.refl _)).finrank_eq

end Count

/-- In a monoidal full subcategory the alternating products and the maps to them are those of the
surrounding category. -/
theorem finrank_unit_hom_iterate_fullSubcategory {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear ℂ D] (K : ObjectProperty D) [ObjectProperty.IsMonoidal K]
    (M T : K.FullSubcategory) (n : ℕ) :
    finrank ℂ (𝟙_ K.FullSubcategory ⟶
        (fun Y : K.FullSubcategory => T ⊗ (M ⊗ Y))^[n] (𝟙_ K.FullSubcategory)) =
      finrank ℂ (𝟙_ D ⟶ (fun Y : D => T.obj ⊗ (M.obj ⊗ Y))^[n] (𝟙_ D)) := by
  have hiter : ((fun Y : K.FullSubcategory => T ⊗ (M ⊗ Y))^[n] (𝟙_ K.FullSubcategory)).obj =
      (fun Y : D => T.obj ⊗ (M.obj ⊗ Y))^[n] (𝟙_ D) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  rw [← hiter]
  exact LinearEquiv.finrank_eq
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end FarTopology.Subfactor
