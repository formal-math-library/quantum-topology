import Canon.Lemmas.MainEquivalence.LinearFunctions.Polynomials
import Canon.Lemmas.TensorCat.Coordinate

/-!
# Multiplication of functions

Let `F` be a monoidal functor, for example pullback of sheaves along an affine map `Z ⟶ Y`.  An
arrow `F X ⟶ 𝟙` is a family of functions on `Z`, linear in `X`.  The product of a function linear in
`X` and a function linear in `Y` is linear in `X ⊗ Y`.

## Main definitions

* `MainEquivalence.functionMul F a b`: the product of two functions.

## Main results

* `MainEquivalence.map_associator_comp_functionMul`: products are associative.
* `MainEquivalence.map_tensorPowAdd_comp_functionMul`: products of powers are powers.
* `MainEquivalence.exists_map_comp_functionMul`: multiples of functions by constants.
-/

noncomputable section

universe v v' v'' u u' u''

open CategoryTheory MonoidalCategory BraidRep TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X Y Z : C}

/-- **The product** of a function `a`, linear in `X`, and a function `b`, linear in `Y`. -/
def functionMul (a : F.obj X ⟶ 𝟙_ D) (b : F.obj Y ⟶ 𝟙_ D) : F.obj (X ⊗ Y) ⟶ 𝟙_ D :=
  δ F X Y ≫ (a ⊗ₘ b) ≫ (λ_ _).hom

variable {F} {a : F.obj X ⟶ 𝟙_ D} {b : F.obj Y ⟶ 𝟙_ D} {c : F.obj Z ⟶ 𝟙_ D}

/-- Products of functions are natural in the first factor. -/
theorem map_whiskerRight_comp_functionMul {X' : C} (p : X' ⟶ X) :
    F.map (p ▷ Y) ≫ functionMul F a b = functionMul F (F.map p ≫ a) b := by
  simp [functionMul, tensorHom_def]

/-- Products of functions are natural in the second factor. -/
theorem map_whiskerLeft_comp_functionMul {Y' : C} (q : Y' ⟶ Y) :
    F.map (X ◁ q) ≫ functionMul F a b = functionMul F a (F.map q ≫ b) := by
  simp [functionMul, tensorHom_def']

/-- **Products of functions are associative.** -/
theorem map_associator_comp_functionMul :
    F.map (α_ X Y Z).hom ≫ functionMul F a (functionMul F b c) =
      functionMul F (functionMul F a b) c := by
  have h₁ : a ⊗ₘ functionMul F b c = F.obj X ◁ δ F Y Z ≫ (a ⊗ₘ b ⊗ₘ c) ≫ 𝟙_ D ◁ (λ_ _).hom := by
    rw [functionMul, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h₂ : functionMul F a b ⊗ₘ c = δ F X Y ▷ F.obj Z ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ (λ_ _).hom ▷ 𝟙_ D := by
    rw [functionMul, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [functionMul, h₁, functionMul, h₂]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc]
  simp [unitors_equal]

/-- Products of functions are associative, with the inverse associator. -/
theorem map_associator_inv_comp_functionMul :
    F.map (α_ X Y Z).inv ≫ functionMul F (functionMul F a b) c =
      functionMul F a (functionMul F b c) := by
  rw [← map_associator_comp_functionMul, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
    Category.id_comp]

/-- Constants come out of the first factor. -/
theorem functionMul_comp_left (f : 𝟙_ D ⟶ 𝟙_ D) :
    functionMul F (a ≫ f) b = functionMul F a b ≫ f := by
  simp [functionMul, tensorHom_def', unitors_equal]

/-- Constants come out of the second factor. -/
theorem functionMul_comp_right (f : 𝟙_ D ⟶ 𝟙_ D) :
    functionMul F a (b ≫ f) = functionMul F a b ≫ f := by
  simp [functionMul, tensorHom_def]

/-- The product with the constant `1` on the left. -/
theorem functionMul_η_left : functionMul F (η F) b = F.map (λ_ Y).hom ≫ b := by
  simp [functionMul, tensorHom_def]

/-- The product with the constant `1` on the right. -/
theorem functionMul_η_right : functionMul F a (η F) = F.map (ρ_ X).hom ≫ a := by
  simp [functionMul, tensorHom_def', unitors_equal]

/-- Products of functions for a composite of functors. -/
theorem functionMul_comp {E : Type u''} [Category.{v''} E] [MonoidalCategory E] {G : D ⥤ E}
    [G.Monoidal] (a : (F ⋙ G).obj X ⟶ 𝟙_ E) (b : (F ⋙ G).obj Y ⟶ 𝟙_ E) :
    functionMul (F ⋙ G) a b =
      G.map (δ F X Y) ≫ functionMul G (X := F.obj X) (Y := F.obj Y) a b := by
  simp only [functionMul, comp_δ, Category.assoc]

/-- The empty product. -/
theorem functionPower_zero : functionPower F a 0 = η F := by
  simp [functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso]

/-- Powers are products. -/
theorem functionPower_eq_functionMul (m : ℕ) :
    functionPower F a (m + 1) = functionMul F a (functionPower F a m) :=
  functionPower_succ a m

/-- **Products of powers** are powers. -/
theorem map_tensorPowAdd_comp_functionMul (m j : ℕ) :
    F.map (tensorPowAdd X m j).hom ≫ functionMul F (functionPower F a m) (functionPower F a j) =
      functionPower F a (j + m) := by
  induction m with
  | zero =>
    have h {T : C} (b : F.obj T ⟶ 𝟙_ D) : F.map (λ_ T).inv ≫ functionMul F (η F) b = b := by
      rw [functionMul_η_left, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
    exact (congrArg (fun x : F.obj (𝟙_ C) ⟶ 𝟙_ D => F.map (λ_ _).inv ≫ functionMul F x _)
      functionPower_zero).trans (h _)
  | succ m ih =>
    have h {S T U : C} {s : F.obj S ⟶ 𝟙_ D} {t : F.obj T ⟶ 𝟙_ D} {p : U ⟶ S ⊗ T}
        {r : F.obj U ⟶ 𝟙_ D} (h : F.map p ≫ functionMul F s t = r) :
        F.map (X ◁ p ≫ (α_ X S T).inv) ≫ functionMul F (functionMul F a s) t =
          functionMul F a r := by
      rw [F.map_comp, Category.assoc, map_associator_inv_comp_functionMul,
        map_whiskerLeft_comp_functionMul, h]
    exact (congrArg (fun x : F.obj (X ⊗ tensorPow X m) ⟶ 𝟙_ D => F.map (X ◁ _ ≫ (α_ _ _ _).inv) ≫
      functionMul F x (functionPower F a j)) (functionPower_eq_functionMul m)).trans
        ((h ih).trans (functionPower_eq_functionMul _).symm)

/-- **Constants as products**: the product of a function with the constant that a vector of `T ⊗ E`
gives is a product with the functions of `T` and `E`. -/
theorem exists_map_comp_functionMul {L L' S T U E : C} (i : L ≅ S) (i' : L' ≅ U) (p : U ≅ S ⊗ T)
    {s : F.obj S ⟶ 𝟙_ D} {t : F.obj T ⟶ 𝟙_ D} {r : F.obj U ⟶ 𝟙_ D}
    (hr : F.map p.hom ≫ functionMul F s t = r) (κ : 𝟙_ C ⟶ T ⊗ E) (b : F.obj E ⟶ 𝟙_ D) :
    ∃ κ' : L ⟶ L' ⊗ E, F.map κ' ≫ functionMul F (F.map i'.hom ≫ r) b =
      (F.map i.hom ≫ s) ≫ ε F ≫ F.map κ ≫ functionMul F t b := by
  have h₁ : F.map (p.inv ≫ i'.inv) ≫ F.map i'.hom ≫ r = functionMul F s t := by
    rw [← hr, ← F.map_comp_assoc, ← F.map_comp_assoc]
    simp
  have h₂ : F.map κ ≫ functionMul F t b = η F ≫ ε F ≫ F.map κ ≫ functionMul F t b := by simp
  have h₃ : F.map (S ◁ κ) ≫ functionMul F s (functionMul F t b) =
      F.map (ρ_ S).hom ≫ s ≫ ε F ≫ F.map κ ≫ functionMul F t b := by
    rw [map_whiskerLeft_comp_functionMul]
    refine (congrArg _ h₂).trans ?_
    rw [functionMul_comp_right, functionMul_η_right, Category.assoc]
  refine ⟨i.hom ≫ (ρ_ S).inv ≫ S ◁ κ ≫ (α_ S T E).inv ≫ (p.inv ≫ i'.inv) ▷ E, ?_⟩
  rw [F.map_comp i.hom, F.map_comp (ρ_ S).inv, F.map_comp (S ◁ κ), F.map_comp (α_ S T E).inv]
  simp only [Category.assoc]
  rw [map_whiskerRight_comp_functionMul, h₁, map_associator_inv_comp_functionMul, h₃,
    ← F.map_comp_assoc (ρ_ S).inv, Iso.inv_hom_id, F.map_id, Category.id_comp]

end MainEquivalence

end
