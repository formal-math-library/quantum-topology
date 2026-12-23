import Canon.Lemmas.MainEquivalence.Kunneth.ProductValues
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sections act injectively on products of values

Let the values of an exterior product be sums of products of values of the factors.  If the first
factor has one value up to multiples, in degree zero, a map out of it that does not kill this value
kills no value of the exterior product.

## Main result

* `MainEquivalence.ValueProducts.comp_ne_zero`
-/

noncomputable section

open CategoryTheory

namespace MainEquivalence

variable {k : Type*} [Field k] {Q₁ Q₂ Q C₁ C₂ C : Type*} [Category* Q₁] [Category* Q₂] [Category* Q]
  [Category* C₁] [Category* C₂] [Category* C] [Preadditive C₁] [Preadditive C₂] [Preadditive C]
  [Linear k C₁] [Linear k C₂] [Linear k C] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C ℤ]
  {y₁ : C₁} {y₂ : C₂} {y : C} {e₁ : Q₁ ⥤ C₁} {e₂ : Q₂ ⥤ C₂} {e : Q ⥤ C} {X : Q₁ ⥤ Q₂ ⥤ Q}

/-- **Sections act injectively.**  Let all maps from `y₁` to the shifts of `e₁ O` be multiples of
one map `j` of degree zero.  If a map `s` out of `O` does not kill `j`, it kills no value at an
exterior product with `O`. -/
theorem ValueProducts.comp_ne_zero (V : ValueProducts k y₁ y₂ y e₁ e₂ e X) {O N : Q₁} {s : O ⟶ N}
    {j : y₁ ⟶ (e₁.obj O)⟦(0 : ℤ)⟧} (hj : ∀ a : y₁ ⟶ (e₁.obj O)⟦(0 : ℤ)⟧, ∃ c : k, a = c • j)
    (h₀ : ∀ i : ℤ, i ≠ 0 → ∀ a : y₁ ⟶ (e₁.obj O)⟦i⟧, a = 0) (hs : j ≫ (e₁.map s)⟦(0 : ℤ)⟧' ≠ 0)
    {M : Q₂} {m : ℤ} {x : y ⟶ (e.obj ((X.obj O).obj M))⟦m⟧} (hx : x ≠ 0) :
    x ≫ (e.map ((X.map s).app M))⟦m⟧' ≠ 0 := by
  obtain ⟨x', rfl⟩ : ∃ x', x = V.mul O M 0 m m (zero_add m) j x' := by
    clear hx
    induction V.mem_span O M m x using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, l, h, x₁, x₂, rfl⟩ := hz
      rcases eq_or_ne i 0 with rfl | hi
      · obtain rfl : l = m := by omega
        obtain ⟨c, rfl⟩ := hj x₁
        exact ⟨c • x₂, by rw [map_smul, map_smul, LinearMap.smul_apply]⟩
      · exact ⟨0, by rw [h₀ i hi x₁, map_zero, map_zero, LinearMap.zero_apply]⟩
    | zero => exact ⟨0, (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (map_add _ _ _).symm⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, (map_smul _ _ _).symm⟩
  have e' := V.mul_comp s (𝟙 M) 0 m m (zero_add m) j x'
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at e'
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 hs)
  obtain ⟨r, hr, -⟩ := V.exists_apply_mul N M 0 m m (zero_add m) φ
  refine fun h => smul_ne_zero hφ (fun hx' => hx (by rw [hx', map_zero])) ((hr _ x').symm.trans ?_)
  rw [e', h, map_zero]

end MainEquivalence

end
