/-
Partial traces of morphisms against double duals.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.RadfordFourth.SerreTrace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Partial traces and Serre traces

For exact pairings `(W, W')` and `(W', W'')` a morphism `P ⊗ W ⟶ Z ⊗ W''` has a right partial
trace `P ⟶ Z` and a morphism `W'' ⊗ P ⟶ W ⊗ Z` a left one. Composed with a Serre trace of
`(P, Z)` they are Serre traces of `(P ⊗ W, Z ⊗ W'')` and `(W'' ⊗ P, W ⊗ Z)`.

* `TensorCat.ptrRight`, `TensorCat.ptrLeft`: the two partial traces.
* `TensorCat.IsSerreTrace.traceRight`, `TensorCat.IsSerreTrace.traceLeft`: the Serre traces.
* `TensorCat.ptrRight_mate`, `TensorCat.ptrLeft_mate`: naturality in the traced object.
* `TensorCat.ptrRight_tensor`, `TensorCat.ptrLeft_tensor`: the trace over a tensor product.
* `TensorCat.ptrLeft_ptrRight`: the two partial traces commute.
-/

universe w v u

namespace CategoryTheory.ExactPairing.AreMates

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X₁ Y₁ X₂ Y₂ : C}
  [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁}

/-- Mates are also exchanged by the coevaluations. -/
theorem coevaluation_comp (h : AreMates f g) : η_ X₁ Y₁ ≫ f ▷ Y₁ = η_ X₂ Y₂ ≫ X₂ ◁ g := by
  unfold AreMates at h
  calc η_ X₁ Y₁ ≫ f ▷ Y₁
      = η_ X₁ Y₁ ⊗≫ f ▷ Y₁ ⊗≫ (η_ X₂ Y₂ ▷ X₂ ⊗≫ X₂ ◁ ε_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := by
        rw [evaluation_coevaluation'']; monoidal
    _ = η_ X₁ Y₁ ⊗≫ (𝟙_ C ◁ f ≫ η_ X₂ Y₂ ▷ X₂) ▷ Y₁ ⊗≫ (X₂ ◁ ε_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := by
        monoidal
    _ = η_ X₁ Y₁ ⊗≫ η_ X₂ Y₂ ▷ X₁ ▷ Y₁ ⊗≫ X₂ ◁ ((Y₂ ◁ f ≫ ε_ X₂ Y₂) ▷ Y₁) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X₁ Y₁ ≫ η_ X₂ Y₂ ▷ (X₁ ⊗ Y₁)) ⊗≫
          X₂ ◁ ((g ▷ X₁ ≫ ε_ X₁ Y₁) ▷ Y₁) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = η_ X₂ Y₂ ⊗≫ X₂ ◁ (Y₂ ◁ η_ X₁ Y₁ ≫ g ▷ (X₁ ⊗ Y₁)) ⊗≫
          X₂ ◁ (ε_ X₁ Y₁ ▷ Y₁) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = η_ X₂ Y₂ ⊗≫ X₂ ◁ g ⊗≫ X₂ ◁ (Y₁ ◁ η_ X₁ Y₁ ⊗≫ ε_ X₁ Y₁ ▷ Y₁) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = η_ X₂ Y₂ ≫ X₂ ◁ g := by
        rw [coevaluation_evaluation'']; monoidal

end CategoryTheory.ExactPairing.AreMates

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W W' W'' : C) [ExactPairing W W']
  [ExactPairing W' W'']

/-- The right partial trace of a morphism `P ⊗ W ⟶ Z ⊗ W''`. -/
def ptrRight {P Z : C} (g : P ⊗ W ⟶ Z ⊗ W'') : P ⟶ Z :=
  tensorRightHomEquiv P W W' (Z ⊗ W'') g ≫ (α_ Z W'' W').hom ≫ Z ◁ ε_ W' W'' ≫ (ρ_ Z).hom

/-- The left partial trace of a morphism `W'' ⊗ P ⟶ W ⊗ Z`. -/
def ptrLeft {P Z : C} (g : W'' ⊗ P ⟶ W ⊗ Z) : P ⟶ Z :=
  tensorLeftHomEquiv P W' W'' (W ⊗ Z) g ≫ (α_ W' W Z).inv ≫ ε_ W W' ▷ Z ≫ (λ_ Z).hom

variable {W W' W''}

/-- The right partial trace of a composite pairs the two adjuncts. -/
theorem ptrRight_comp {P Y Z : C} (h : P ⊗ W ⟶ Y) (g : Y ⟶ Z ⊗ W'') :
    ptrRight W W' W'' (h ≫ g) =
      tensorRightHomEquiv P W W' Y h ≫ (tensorRightHomEquiv Y W' W'' Z).symm g := by
  rw [ptrRight, tensorRightHomEquiv_naturality, Category.assoc]
  rfl

/-- The left partial trace of a composite pairs the two adjuncts. -/
theorem ptrLeft_comp {P Y Z : C} (h : W'' ⊗ P ⟶ Y) (g : Y ⟶ W ⊗ Z) :
    ptrLeft W W' W'' (h ≫ g) =
      tensorLeftHomEquiv P W' W'' Y h ≫ (tensorLeftHomEquiv Y W W' Z).symm g := by
  rw [ptrLeft, tensorLeftHomEquiv_naturality, Category.assoc]
  rfl

/-- The right partial trace is natural in the source. -/
theorem ptrRight_whiskerRight_comp {P P' Z : C} (f : P ⟶ P') (g : P' ⊗ W ⟶ Z ⊗ W'') :
    ptrRight W W' W'' (f ▷ W ≫ g) = f ≫ ptrRight W W' W'' g := by
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ (P ◁ η_ W W' ≫ f ▷ (W ⊗ W')) ⊗≫ g ▷ W' ⊗≫ Z ◁ ε_ W' W'' ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The right partial trace is natural in the target. -/
theorem ptrRight_comp_whiskerRight {P Z Z' : C} (g : P ⊗ W ⟶ Z ⊗ W'') (c : Z ⟶ Z') :
    ptrRight W W' W'' (g ≫ c ▷ W'') = ptrRight W W' W'' g ≫ c := by
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ P ◁ η_ W W' ⊗≫ g ▷ W' ⊗≫ (c ▷ (W'' ⊗ W') ≫ Z' ◁ ε_ W' W'') ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The left partial trace is natural in the source. -/
theorem ptrLeft_whiskerLeft_comp {P P' Z : C} (f : P ⟶ P') (g : W'' ⊗ P' ⟶ W ⊗ Z) :
    ptrLeft W W' W'' (W'' ◁ f ≫ g) = f ≫ ptrLeft W W' W'' g := by
  simp only [ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ (η_ W' W'' ▷ P ≫ (W' ⊗ W'') ◁ f) ⊗≫ W' ◁ g ⊗≫ ε_ W W' ▷ Z ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The left partial trace is natural in the target. -/
theorem ptrLeft_comp_whiskerLeft {P Z Z' : C} (g : W'' ⊗ P ⟶ W ⊗ Z) (c : Z ⟶ Z') :
    ptrLeft W W' W'' (g ≫ W ◁ c) = ptrLeft W W' W'' g ≫ c := by
  simp only [ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ η_ W' W'' ▷ P ⊗≫ W' ◁ g ⊗≫ ((W' ⊗ W) ◁ c ≫ ε_ W W' ▷ Z') ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable {V V' V'' : C} [ExactPairing V V'] [ExactPairing V' V''] {f : V ⟶ W} {f' : W' ⟶ V'}
  {f'' : V'' ⟶ W''}

/-- The right partial trace is natural in the traced object. -/
theorem ptrRight_mate (hf : AreMates f f') (hf' : AreMates f' f'') {P Z : C}
    (g : P ⊗ W ⟶ Z ⊗ V'') :
    ptrRight V V' V'' (P ◁ f ≫ g) = ptrRight W W' W'' (g ≫ Z ◁ f'') := by
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ P ◁ (η_ V V' ≫ f ▷ V') ⊗≫ g ▷ V' ⊗≫ Z ◁ ε_ V' V'' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ W W' ⊗≫ ((P ⊗ W) ◁ f' ≫ g ▷ V') ⊗≫ Z ◁ ε_ V' V'' ⊗≫ 𝟙 _ := by
        rw [hf.coevaluation_comp]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ W W' ⊗≫ g ▷ W' ⊗≫ Z ◁ (V'' ◁ f' ≫ ε_ V' V'') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [show V'' ◁ f' ≫ ε_ V' V'' = f'' ▷ W' ≫ ε_ W' W'' from hf']; monoidal

/-- The left partial trace is natural in the traced object. -/
theorem ptrLeft_mate (hf : AreMates f f') (hf' : AreMates f' f'') {P Z : C}
    (g : W'' ⊗ P ⟶ V ⊗ Z) :
    ptrLeft V V' V'' (f'' ▷ P ≫ g) = ptrLeft W W' W'' (g ≫ f ▷ Z) := by
  simp only [ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ (η_ V' V'' ≫ V' ◁ f'') ▷ P ⊗≫ V' ◁ g ⊗≫ ε_ V V' ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ W' W'' ▷ P ⊗≫ (f' ▷ (W'' ⊗ P) ≫ V' ◁ g) ⊗≫ ε_ V V' ▷ Z ⊗≫ 𝟙 _ := by
        rw [← hf'.coevaluation_comp]; monoidal
    _ = 𝟙 _ ⊗≫ η_ W' W'' ▷ P ⊗≫ W' ◁ g ⊗≫ (f' ▷ V ≫ ε_ V V') ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [show f' ▷ V ≫ ε_ V V' = W' ◁ f ≫ ε_ W W' from hf.symm]; monoidal

omit f f' f'' in
/-- The right partial trace over a tensor product is the iterated right partial trace. -/
theorem ptrRight_tensor {P Z : C} (g : P ⊗ (W ⊗ V) ⟶ Z ⊗ (W'' ⊗ V'')) :
    ptrRight (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') g = ptrRight W W' W''
      (ptrRight V V' V'' ((α_ P W V).hom ≫ g ≫ (α_ Z W'' V'').inv)) := by
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation]
  monoidal

omit f f' f'' in
/-- The left partial trace over a tensor product is the iterated left partial trace. -/
theorem ptrLeft_tensor {P Z : C} (g : (W'' ⊗ V'') ⊗ P ⟶ (W ⊗ V) ⊗ Z) :
    ptrLeft (W ⊗ V) (V' ⊗ W') (W'' ⊗ V'') g = ptrLeft V V' V''
      (ptrLeft W W' W'' ((α_ W'' V'' P).inv ≫ g ≫ (α_ W V Z).hom)) := by
  simp only [ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation]
  monoidal

omit f f' f'' in
/-- The two partial traces commute. -/
theorem ptrLeft_ptrRight {P Z : C} (g : (V'' ⊗ P) ⊗ W ⟶ (V ⊗ Z) ⊗ W'') :
    ptrLeft V V' V'' (ptrRight W W' W'' g) = ptrRight W W' W''
      (ptrLeft V V' V'' ((α_ V'' P W).inv ≫ g ≫ (α_ V Z W'').hom)) := by
  simp only [ptrRight, ptrLeft, tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ ((η_ V' V'' ▷ P) ▷ 𝟙_ C ≫ ((V' ⊗ V'') ⊗ P) ◁ η_ W W') ⊗≫ V' ◁ g ▷ W' ⊗≫
        (((V' ⊗ V) ⊗ Z) ◁ ε_ W' W'' ≫ (ε_ V V' ▷ Z) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ⊗ P) ◁ η_ W W' ≫ (η_ V' V'' ▷ P) ▷ (W ⊗ W')) ⊗≫ V' ◁ g ▷ W' ⊗≫
        ((ε_ V V' ▷ Z) ▷ (W'' ⊗ W') ≫ (𝟙_ C ⊗ Z) ◁ ε_ W' W'') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η_ V' V'' ▷ P) (η_ W W'), whisker_exchange (ε_ V V' ▷ Z) (ε_ W' W'')]
    _ = _ := by monoidal

end Monoidal

section Serre

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (W W' W'' : C)
  [ExactPairing W W'] [ExactPairing W' W'']

/-- The right partial trace, as a linear map. -/
def ptrRightLinear (P Z : C) : (P ⊗ W ⟶ Z ⊗ W'') →ₗ[k] (P ⟶ Z) where
  toFun := ptrRight W W' W''
  map_add' f g := by simp [ptrRight, tensorRightHomEquiv]
  map_smul' c f := by simp [ptrRight, tensorRightHomEquiv]

/-- The left partial trace, as a linear map. -/
def ptrLeftLinear (P Z : C) : (W'' ⊗ P ⟶ W ⊗ Z) →ₗ[k] (P ⟶ Z) where
  toFun := ptrLeft W W' W''
  map_add' f g := by simp [ptrLeft, tensorLeftHomEquiv]
  map_smul' c f := by simp [ptrLeft, tensorLeftHomEquiv]

/-- The linear right partial trace is the right partial trace. -/
@[simp] theorem ptrRightLinear_apply {P Z : C} (g : P ⊗ W ⟶ Z ⊗ W'') :
    ptrRightLinear k W W' W'' P Z g = ptrRight W W' W'' g := rfl

/-- The linear left partial trace is the left partial trace. -/
@[simp] theorem ptrLeftLinear_apply {P Z : C} (g : W'' ⊗ P ⟶ W ⊗ Z) :
    ptrLeftLinear k W W' W'' P Z g = ptrLeft W W' W'' g := rfl

variable {k} {P Z : C} {t : (P ⟶ Z) →ₗ[k] k}

/-- A Serre trace of `(P, Z)` gives one of `(P ⊗ W, Z ⊗ W'')`. -/
theorem IsSerreTrace.traceRight (ht : IsSerreTrace t) :
    IsSerreTrace (t ∘ₗ ptrRightLinear k W W' W'' P Z) := by
  intro Y
  let E := tensorRightHomEquiv P W W' Y
  let F := tensorRightHomEquiv Y W' W'' Z
  refine ⟨fun g g' h => ?_, fun φ => ?_⟩
  · refine F.symm.injective (ht.hom_ext fun a => ?_)
    obtain ⟨b, rfl⟩ := E.surjective a
    rw [← ptrRight_comp, ← ptrRight_comp]
    exact LinearMap.congr_fun h b
  · let E' : (P ⟶ Y ⊗ W') →ₗ[k] (P ⊗ W ⟶ Y) :=
      { toFun := E.symm
        map_add' := fun a b => by simp [E, tensorRightHomEquiv]
        map_smul' := fun c a => by simp [E, tensorRightHomEquiv] }
    refine ⟨F (ht.lift (φ ∘ₗ E')), LinearMap.ext fun a => ?_⟩
    change t (ptrRight W W' W'' (a ≫ F _)) = φ a
    rw [ptrRight_comp, Equiv.symm_apply_apply, ht.lift_spec]
    exact congrArg φ (E.symm_apply_apply a)

/-- A Serre trace of `(P, Z)` gives one of `(W'' ⊗ P, W ⊗ Z)`. -/
theorem IsSerreTrace.traceLeft (ht : IsSerreTrace t) :
    IsSerreTrace (t ∘ₗ ptrLeftLinear k W W' W'' P Z) := by
  intro Y
  let E := tensorLeftHomEquiv P W' W'' Y
  let F := tensorLeftHomEquiv Y W W' Z
  refine ⟨fun g g' h => ?_, fun φ => ?_⟩
  · refine F.symm.injective (ht.hom_ext fun a => ?_)
    obtain ⟨b, rfl⟩ := E.surjective a
    rw [← ptrLeft_comp, ← ptrLeft_comp]
    exact LinearMap.congr_fun h b
  · let E' : (P ⟶ W' ⊗ Y) →ₗ[k] (W'' ⊗ P ⟶ Y) :=
      { toFun := E.symm
        map_add' := fun a b => by simp [E, tensorLeftHomEquiv]
        map_smul' := fun c a => by simp [E, tensorLeftHomEquiv] }
    refine ⟨F (ht.lift (φ ∘ₗ E')), LinearMap.ext fun a => ?_⟩
    change t (ptrLeft W W' W'' (a ≫ F _)) = φ a
    rw [ptrLeft_comp, Equiv.symm_apply_apply, ht.lift_spec]
    exact congrArg φ (E.symm_apply_apply a)

end Serre

end TensorCat
