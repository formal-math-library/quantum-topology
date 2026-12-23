import Canon.Lemmas.TensorCat.VecG.CoendHopf

/-!
# Another coproduct on a group algebra

An involution of the algebra of a Hopf algebra carries its coproduct to one for the same product.
Over the field with three elements the group algebra of `ℤ/3`, the coend of graded vector spaces,
has such an involution that keeps the counit and not the coproduct.

* `TensorCat.conjHopfObj`: the image of a Hopf algebra under an involution of its algebra.
* `TensorCat.VecG.exists_hopfObj_comul_ne`: the other coproduct on the group algebra of `ℤ/3`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The image of a Hopf algebra under an involution of its algebra. -/
@[instance_reducible]
def conjHopfObj [HopfObj X] (f : X ⟶ X) (hf : f ≫ f = 𝟙 X) [IsMonHom f] : HopfObj X where
  toMonObj := inferInstance
  counit := f ≫ ε
  comul := f ≫ Δ ≫ (f ⊗ₘ f)
  antipode := f ≫ 𝒮 ≫ f
  counit_comul := by
    rw [← tensorHom_id, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
      reassoc_of% hf, Category.comp_id, MonoidalCategory.tensorHom_def, ComonObj.counit_comul_assoc,
      ← leftUnitor_inv_naturality, reassoc_of% hf]
  comul_counit := by
    rw [← id_tensorHom, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
      reassoc_of% hf, Category.comp_id, MonoidalCategory.tensorHom_def',
      ComonObj.comul_counit_assoc, ← rightUnitor_inv_naturality, reassoc_of% hf]
  comul_assoc := by
    have h₁ : (f ⊗ₘ f) ≫ X ◁ (f ≫ Δ ≫ (f ⊗ₘ f)) = X ◁ Δ ≫ (f ⊗ₘ (f ⊗ₘ f)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        reassoc_of% hf, Category.comp_id, Category.id_comp]
    have h₂ : (f ⊗ₘ f) ≫ (f ≫ Δ ≫ (f ⊗ₘ f)) ▷ X = Δ ▷ X ≫ ((f ⊗ₘ f) ⊗ₘ f) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        reassoc_of% hf, Category.comp_id, Category.id_comp]
    rw [Category.assoc, Category.assoc, h₁, ComonObj.comul_assoc_assoc, Category.assoc,
      Category.assoc, reassoc_of% h₂, associator_naturality]
  mul_comul := by
    have h : (f ⊗ₘ f) ≫ μ = μ ≫ f := (IsMonHom.mul_hom f).symm
    rw [← reassoc_of% h, BimonObj.mul_comul_assoc, tensorHom_comp_tensorHom, ← h,
      ← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc]
  one_comul := by
    have h : η ≫ f = η := IsMonHom.one_hom f
    change η ≫ f ≫ Δ ≫ (f ⊗ₘ f) = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)
    have h' : η ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) := BimonObj.one_comul X
    rw [reassoc_of% h, reassoc_of% h', tensorHom_comp_tensorHom, h]
  mul_counit := by
    have h : (f ⊗ₘ f) ≫ μ = μ ≫ f := (IsMonHom.mul_hom f).symm
    have h' : μ ≫ ε = (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom := BimonObj.mul_counit X
    change μ ≫ f ≫ ε = ((f ≫ ε) ⊗ₘ (f ≫ ε)) ≫ (λ_ (𝟙_ C)).hom
    rw [← reassoc_of% h, h', tensorHom_comp_tensorHom_assoc]
  one_counit := by
    have h : η ≫ f = η := IsMonHom.one_hom f
    rw [reassoc_of% h, BimonObj.one_counit]
  antipode_left := by
    have h : (f ⊗ₘ f) ≫ μ = μ ≫ f := (IsMonHom.mul_hom f).symm
    have h' : η ≫ f = η := IsMonHom.one_hom f
    have h₁ : (f ⊗ₘ f) ≫ (f ≫ 𝒮 ≫ f) ▷ X = 𝒮 ▷ X ≫ (f ⊗ₘ f) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        reassoc_of% hf, Category.comp_id, Category.id_comp]
    rw [Category.assoc, Category.assoc, reassoc_of% h₁, h, HopfObj.antipode_left_assoc, h',
      Category.assoc]
  antipode_right := by
    have h : (f ⊗ₘ f) ≫ μ = μ ≫ f := (IsMonHom.mul_hom f).symm
    have h' : η ≫ f = η := IsMonHom.one_hom f
    have h₁ : (f ⊗ₘ f) ≫ X ◁ (f ≫ 𝒮 ≫ f) = X ◁ 𝒮 ≫ (f ⊗ₘ f) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        reassoc_of% hf, Category.comp_id, Category.id_comp]
    rw [Category.assoc, Category.assoc, reassoc_of% h₁, h, HopfObj.antipode_right_assoc, h',
      Category.assoc]

end Conj

namespace VecG

open groupCohomology

/-- The trivial abelian cocycle on `ℤ/3` with values in the field with three elements. -/
abbrev cubeCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) (ZMod 3)ˣ := 1

/-- The involution `e_1 ↦ 2 e_0 + 2 e_1` of the group algebra of `ℤ/3` over the field with three
elements. -/
noncomputable def cubeInvolution :
    coendObj (ZMod 3) (mulAbelianCocycles₃.toCocycle cubeCocycle) ⟶
      coendObj (ZMod 3) (mulAbelianCocycles₃.toCocycle cubeCocycle) :=
  ofMat (Matrix.of fun g h : ZMod 3 =>
    (![![1, 0, 0], ![2, 2, 0], ![1, 2, 1]] : ZMod 3 → ZMod 3 → ZMod 3) g h)
    fun _ _ h => absurd rfl h

/-- The matrix of the involution. -/
theorem mat_cubeInvolution (g h : Multiplicative (ZMod 3)) :
    mat cubeInvolution g h =
      (![![1, 0, 0], ![2, 2, 0], ![1, 2, 1]] : ZMod 3 → ZMod 3 → ZMod 3) g.toAdd h.toAdd :=
  rfl

/-- The morphism is an involution. -/
theorem cubeInvolution_comp_self : cubeInvolution ≫ cubeInvolution = 𝟙 _ := by
  apply hom_ext
  intro g h
  rw [mat_comp_apply, mat_id_apply]
  simp only [mat_cubeInvolution]
  revert g h
  decide

/-- The involution is a morphism of algebras. -/
theorem isMonHom_cubeInvolution :
    letI := coendHopfObj cubeCocycle (fun _ _ _ => rfl) 1
    IsMonHom cubeInvolution := by
  let _ := coendHopfObj cubeCocycle (fun _ _ _ => rfl) 1
  constructor
  · change shiftOne cubeCocycle 1 ≫ cubeInvolution = shiftOne cubeCocycle 1
    apply hom_ext
    intro u h
    rw [shiftOne, mat_smap_comp, mat_smap, mat_cubeInvolution, one_mul]
    revert h
    decide
  · change shiftMul cubeCocycle 1 ≫ cubeInvolution =
      (cubeInvolution ⊗ₘ cubeInvolution) ≫ shiftMul cubeCocycle 1
    have h₁ : ∀ g g' x x' : Multiplicative (ZMod 3),
        mat (cubeInvolution ⊗ₘ cubeInvolution) (g, g') (x, x') =
          mat cubeInvolution g x * mat cubeInvolution g' x' := fun g g' x x' => mat_tensorHom ..
    have h₂ : ∀ g g' h : Multiplicative (ZMod 3), mat (shiftMul cubeCocycle 1) (g, g') h =
        if g * g' = h then 1 else 0 := fun g g' h => by
      rw [shiftMul, mat_smap, inv_one, mul_one]
    apply hom_ext
    rintro ⟨g, g'⟩ h
    rw [shiftMul, mat_smap_comp, ← shiftMul, mat_comp_apply, one_mul]
    change mat cubeInvolution (g * g' * 1⁻¹) h =
      ∑ p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3), _
    rw [Fintype.sum_prod_type, inv_one, mul_one]
    simp only [h₁, h₂, mat_cubeInvolution]
    revert g g' h
    decide

/-- The group algebra of `ℤ/3` over the field with three elements has another coproduct, with the
same product, unit and counit. -/
theorem exists_hopfObj_comul_ne :
    ∃ H : HopfObj (coendObj (ZMod 3) (mulAbelianCocycles₃.toCocycle cubeCocycle)),
      H.toMonObj = (coendHopfObj cubeCocycle (fun _ _ _ => rfl) 1).toMonObj ∧
        H.counit = sumCounit cubeCocycle ∧ H.comul ≠ diagComul cubeCocycle := by
  let _ := coendHopfObj cubeCocycle (fun _ _ _ => rfl) 1
  have := isMonHom_cubeInvolution
  refine ⟨conjHopfObj cubeInvolution cubeInvolution_comp_self, rfl, ?_, fun h => ?_⟩
  · change cubeInvolution ≫ sumCounit cubeCocycle = sumCounit cubeCocycle
    have h₂ : ∀ g u, mat (sumCounit cubeCocycle) g u = 1 := fun g u => by
      rw [sumCounit, mat_smap]
      exact if_pos rfl
    apply hom_ext
    intro g u
    rw [mat_comp_apply]
    simp only [h₂, mat_cubeInvolution]
    revert g
    decide
  · have h' : cubeInvolution ≫ diagComul cubeCocycle ≫ (cubeInvolution ⊗ₘ cubeInvolution) =
      diagComul cubeCocycle := h
    have h₁ : ∀ g x x' : Multiplicative (ZMod 3),
        mat (diagComul cubeCocycle ≫ (cubeInvolution ⊗ₘ cubeInvolution)) g (x, x') =
          mat cubeInvolution g x * mat cubeInvolution g x' := fun g x x' => by
      rw [diagComul, mat_smap_comp, one_mul]
      exact mat_tensorHom ..
    have h₂ : ∀ g x x' : Multiplicative (ZMod 3), mat (diagComul cubeCocycle) g (x, x') =
        if (g, g) = (x, x') then 1 else 0 := fun g x x' => by
      rw [diagComul, mat_smap]
    have e : ∀ g x x' : Multiplicative (ZMod 3), ∑ j : Multiplicative (ZMod 3),
        mat cubeInvolution g j * (mat cubeInvolution j x * mat cubeInvolution j x') =
          if (g, g) = (x, x') then 1 else 0 := fun g x x' => by
      rw [← h₂, ← h', mat_comp_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (h₁ j x x').symm
    simp only [mat_cubeInvolution] at e
    revert e
    decide

end VecG

end TensorCat
