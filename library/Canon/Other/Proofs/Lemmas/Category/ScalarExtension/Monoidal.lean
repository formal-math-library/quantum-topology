import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor products on an extension of scalars

The extension of scalars of a linear monoidal category is linear monoidal, with the tensor product
of `a ⊗ f` and `b ⊗ g` equal to `a b ⊗ (f ⊗ g)`, and it is rigid if the category is.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.ScalarExtension

universe w v u

variable {k : Type w} [Field k] {K : Type v} [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The tensor product of morphisms of `C` as a bilinear map. -/
def tensorBilinear (X Y X' Y' : C) : (X ⟶ Y) →ₗ[k] (X' ⟶ Y') →ₗ[k] (X ⊗ X' ⟶ Y ⊗ Y') :=
  LinearMap.mk₂ k (fun f g => f ⊗ₘ g) (fun f f' g => MonoidalPreadditive.add_tensor f f' g)
    (fun c f g => by simp [tensorHom_def]) (fun f g g' => MonoidalPreadditive.tensor_add f g g')
    fun c f g => by simp [tensorHom_def]

/-- The tensor product of morphisms, the bilinear extension of that of `C`. -/
noncomputable def tensorHomBilinear (X Y X' Y' : C) :
    K ⊗[k] (X ⟶ Y) →ₗ[k] K ⊗[k] (X' ⟶ Y') →ₗ[k] K ⊗[k] (X ⊗ X' ⟶ Y ⊗ Y') :=
  TensorProduct.map₂ (LinearMap.mul k K) (tensorBilinear X Y X' Y')

@[simp]
theorem tensorHomBilinear_tmul {X Y X' Y' : C} (a b : K) (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHomBilinear X Y X' Y' (a ⊗ₜ[k] f) (b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ⊗ₘ g) :=
  rfl

/-- An isomorphism of `C` as an isomorphism of the extension of scalars. -/
noncomputable abbrev mapIso {X Y : C} (e : X ≅ Y) : (⟨X⟩ : ScalarExtension k K C) ≅ ⟨Y⟩ :=
  (baseFunctor k K C).mapIso e

noncomputable instance monoidalStruct : MonoidalCategoryStruct (ScalarExtension k K C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  tensorHom f g := tensorHomBilinear _ _ _ _ f g
  whiskerLeft X _ _ f := tensorHomBilinear _ _ _ _ (homMk 1 (𝟙 X.obj)) f
  whiskerRight f Y := tensorHomBilinear _ _ _ _ f (homMk 1 (𝟙 Y.obj))
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := mapIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := mapIso (λ_ X.obj)
  rightUnitor X := mapIso (ρ_ X.obj)

@[simp]
theorem tensorHom_homMk {X Y X' Y' : C} (a b : K) (f : X ⟶ Y) (g : X' ⟶ Y') :
    ((homMk a f : (⟨X⟩ : ScalarExtension k K C) ⟶ ⟨Y⟩) ⊗ₘ
      (homMk b g : (⟨X'⟩ : ScalarExtension k K C) ⟶ ⟨Y'⟩)) = homMk (a * b) (f ⊗ₘ g) :=
  rfl

theorem tensorHom_add {X Y X' Y' : ScalarExtension k K C} (f : X ⟶ Y) (g g' : X' ⟶ Y') :
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g' :=
  (tensorHomBilinear _ _ _ _ f).map_add g g'

theorem add_tensorHom {X Y X' Y' : ScalarExtension k K C} (f f' : X ⟶ Y) (g : X' ⟶ Y') :
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g :=
  LinearMap.congr_fun ((tensorHomBilinear _ _ _ _).map_add f f') g

@[simp]
theorem tensorHom_zero {X Y X' Y' : ScalarExtension k K C} (f : X ⟶ Y) :
    f ⊗ₘ (0 : X' ⟶ Y') = 0 :=
  (tensorHomBilinear _ _ _ _ f).map_zero

@[simp]
theorem zero_tensorHom {X Y X' Y' : ScalarExtension k K C} (g : X' ⟶ Y') :
    (0 : X ⟶ Y) ⊗ₘ g = 0 :=
  LinearMap.congr_fun (tensorHomBilinear _ _ _ _).map_zero g

noncomputable instance monoidal : MonoidalCategory (ScalarExtension k K C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => by simp [id_eq]; rfl)
    (id_tensorHom := fun X _ _ f => rfl)
    (tensorHom_id := fun f Y => rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
      induction f₁ using induction_hom with
      | zero => simp
      | add f f' hf hf' => simp only [Preadditive.add_comp, add_tensorHom, hf, hf']
      | tmul a f₁ =>
        induction g₁ using induction_hom with
        | zero => simp
        | add f f' hf hf' => simp only [Preadditive.comp_add, add_tensorHom, hf, hf']
        | tmul b g₁ =>
          induction f₂ using induction_hom with
          | zero => simp
          | add f f' hf hf' => simp only [Preadditive.add_comp, tensorHom_add, hf, hf']
          | tmul c f₂ =>
            induction g₂ using induction_hom with
            | zero => simp
            | add f f' hf hf' => simp only [Preadditive.comp_add, tensorHom_add, hf, hf']
            | tmul d g₂ =>
              simp only [tensorHom_homMk, homMk_comp]
              rw [mul_mul_mul_comm, ← tensorHom_comp_tensorHom])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      induction f₁ using induction_hom with
      | zero => simp
      | add f f' hf hf' => simp only [Preadditive.add_comp, Preadditive.comp_add, add_tensorHom,
          hf, hf']
      | tmul a f₁ =>
        induction f₂ using induction_hom with
        | zero => simp
        | add f f' hf hf' => simp only [Preadditive.add_comp, Preadditive.comp_add, add_tensorHom,
            tensorHom_add, hf, hf']
        | tmul b f₂ =>
          induction f₃ using induction_hom with
          | zero => simp
          | add f f' hf hf' => simp only [Preadditive.add_comp, Preadditive.comp_add,
              tensorHom_add, hf, hf']
          | tmul c f₃ =>
            change homMk (a * b * c * 1) (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ _ _ _).hom) =
              homMk (1 * (a * (b * c))) ((α_ _ _ _).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)))
            rw [associator_naturality, mul_one, one_mul, mul_assoc])
    (leftUnitor_naturality := fun {X Y} f => by
      induction f using induction_hom with
      | zero => simp
      | add f f' hf hf' => simp only [Preadditive.add_comp, Preadditive.comp_add, tensorHom_add,
          hf, hf']
      | tmul a f =>
        change homMk (1 * a * 1) ((𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ _).hom) =
          homMk (1 * a) ((λ_ _).hom ≫ f)
        simp)
    (rightUnitor_naturality := fun {X Y} f => by
      induction f using induction_hom with
      | zero => simp
      | add f f' hf hf' => simp only [Preadditive.add_comp, Preadditive.comp_add, add_tensorHom,
          hf, hf']
      | tmul a f =>
        change homMk (a * 1 * 1) ((f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom) =
          homMk (1 * a) ((ρ_ _).hom ≫ f)
        simp)
    (pentagon := fun W X Y Z => by
      change homMk ((1 * 1 : K) * (1 * (1 * 1))) (((α_ W.obj X.obj Y.obj).hom ⊗ₘ 𝟙 Z.obj) ≫
          (α_ _ _ _).hom ≫ (𝟙 W.obj ⊗ₘ (α_ _ _ _).hom)) =
        homMk ((1 * 1 : K)) ((α_ _ _ _).hom ≫ (α_ _ _ _).hom)
      simp)
    (triangle := fun X Y => by
      change homMk ((1 : K) * (1 * 1)) ((α_ X.obj (𝟙_ C) Y.obj).hom ≫ (𝟙 X.obj ⊗ₘ (λ_ _).hom)) =
        homMk ((1 * 1 : K)) ((ρ_ X.obj).hom ⊗ₘ 𝟙 Y.obj)
      simp)

@[simp]
theorem whiskerLeft_homMk (X : C) {Y Z : C} (a : K) (f : Y ⟶ Z) :
    (⟨X⟩ : ScalarExtension k K C) ◁ (homMk a f : (⟨Y⟩ : ScalarExtension k K C) ⟶ ⟨Z⟩) =
      homMk a (X ◁ f) := by
  change homMk (1 * a) (𝟙 X ⊗ₘ f) = _
  rw [one_mul, id_tensorHom]

@[simp]
theorem whiskerRight_homMk (X : C) {Y Z : C} (a : K) (f : Y ⟶ Z) :
    (homMk a f : (⟨Y⟩ : ScalarExtension k K C) ⟶ ⟨Z⟩) ▷ (⟨X⟩ : ScalarExtension k K C) =
      homMk a (f ▷ X) := by
  change homMk (a * 1) (f ⊗ₘ 𝟙 X) = _
  rw [mul_one, tensorHom_id]

noncomputable instance monoidalPreadditive : MonoidalPreadditive (ScalarExtension k K C) where
  whiskerLeft_zero {X Y Z} := by rw [← id_tensorHom]; exact tensorHom_zero _
  zero_whiskerRight {X Y Z} := by rw [← tensorHom_id]; exact zero_tensorHom _
  whiskerLeft_add f g := by simp only [← id_tensorHom, tensorHom_add]
  add_whiskerRight f g := by simp only [← tensorHom_id, add_tensorHom]

instance monoidalLinear : MonoidalLinear K (ScalarExtension k K C) where
  whiskerLeft_smul X _ _ r f := by
    induction f using induction_hom with
    | zero => simp
    | add f f' hf hf' => simp only [smul_add, MonoidalPreadditive.whiskerLeft_add, hf, hf']
    | tmul a f =>
      change homMk (1 * (r * a)) (𝟙 X.obj ⊗ₘ f) = homMk (r * (1 * a)) (𝟙 X.obj ⊗ₘ f)
      simp
  smul_whiskerRight r _ _ f X := by
    induction f using induction_hom with
    | zero => simp
    | add f f' hf hf' => simp only [smul_add, MonoidalPreadditive.add_whiskerRight, hf, hf']
    | tmul a f =>
      change homMk (r * a * 1) (f ⊗ₘ 𝟙 X.obj) = homMk (r * (a * 1)) (f ⊗ₘ 𝟙 X.obj)
      simp

noncomputable instance baseFunctorMonoidal : (baseFunctor k K C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change (homMk (1 : K) f ▷ (⟨X'⟩ : ScalarExtension k K C)) ≫ homMk 1 (𝟙 _) =
          homMk 1 (𝟙 _) ≫ homMk 1 (f ▷ X')
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        change ((⟨X'⟩ : ScalarExtension k K C) ◁ homMk (1 : K) f) ≫ homMk 1 (𝟙 _) =
          homMk 1 (𝟙 _) ≫ homMk 1 (X' ◁ f)
        simp
      associativity := fun X Y Z => by
        change (homMk (1 : K) (𝟙 (X ⊗ Y)) ▷ (⟨Z⟩ : ScalarExtension k K C)) ≫ homMk 1 (𝟙 _) ≫
            homMk 1 (α_ X Y Z).hom =
          homMk 1 (α_ X Y Z).hom ≫ ((⟨X⟩ : ScalarExtension k K C) ◁ homMk 1 (𝟙 (Y ⊗ Z))) ≫
            homMk 1 (𝟙 _)
        simp
      left_unitality := fun X => by
        change homMk (1 : K) (λ_ X).hom = (homMk 1 (𝟙 (𝟙_ C)) ▷ (⟨X⟩ : ScalarExtension k K C)) ≫
          homMk 1 (𝟙 _) ≫ homMk 1 (λ_ X).hom
        simp
      right_unitality := fun X => by
        change homMk (1 : K) (ρ_ X).hom = ((⟨X⟩ : ScalarExtension k K C) ◁ homMk 1 (𝟙 (𝟙_ C))) ≫
          homMk 1 (𝟙 _) ≫ homMk 1 (ρ_ X).hom
        simp }

/-- A dual pair of `C` gives one of the extension of scalars. -/
@[instance_reducible]
noncomputable def exactPairing (X Y : C) [ExactPairing X Y] :
    ExactPairing (⟨X⟩ : ScalarExtension k K C) ⟨Y⟩ where
  coevaluation' := homMk 1 (η_ X Y)
  evaluation' := homMk 1 (ε_ X Y)
  coevaluation_evaluation' := by
    change _ ≫ (mapIso (α_ Y X Y)).inv ≫ _ = (mapIso (ρ_ Y)).hom ≫ (mapIso (λ_ Y)).inv
    simp [mapIso]
  evaluation_coevaluation' := by
    change _ ≫ (mapIso (α_ X Y X)).hom ≫ _ = (mapIso (λ_ X)).hom ≫ (mapIso (ρ_ X)).inv
    simp [mapIso]

noncomputable instance rigidCategory [RigidCategory C] :
    RigidCategory (ScalarExtension k K C) where
  rightDual X := { rightDual := ⟨X.objᘁ⟩, exact := exactPairing X.obj X.objᘁ }
  leftDual X := { leftDual := ⟨(ᘁX.obj : C)⟩, exact := exactPairing (ᘁX.obj : C) X.obj }

end Canon.ScalarExtension
