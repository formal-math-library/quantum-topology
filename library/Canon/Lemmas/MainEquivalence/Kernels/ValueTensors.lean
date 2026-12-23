import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Monoidal categories of values

Let `K` be a functor on a monoidal category `C`, and let all maps between its values have products,
like the values of maps.  Then the objects of `C` with all maps between their values are a monoidal
category.

If the objects of `C` have duals, maps between values are maps from the value at the unit.  So they
are combinations of values of maps and endomorphisms of the unit as soon as the maps from the value
at the unit are.

## Main definitions

* `CategoryTheory.ValueTensor K`: products of maps between values of `K`.
* `CategoryTheory.ValueTensor.Values`: the monoidal category of values.
* `CategoryTheory.ValueTensor.toValues`: the monoidal functor to it.

## Main results

* `CategoryTheory.Functor.mem_closure_scaled`: all maps between values are combinations of values
  of maps and endomorphisms of the unit.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]

/-- **Products of the maps between values** of a functor on a monoidal category. -/
structure ValueTensor (K : C ⥤ D) where
  /-- The product of two maps between values. -/
  tensor {A B A' B' : C} (f : K.obj A ⟶ K.obj B) (g : K.obj A' ⟶ K.obj B') :
    K.obj (A ⊗ A') ⟶ K.obj (B ⊗ B')
  tensor_map {A B A' B' : C} (a : A ⟶ B) (b : A' ⟶ B') :
    tensor (K.map a) (K.map b) = K.map (a ⊗ₘ b)
  tensor_comp {A B E A' B' E' : C} (f : K.obj A ⟶ K.obj B) (g : K.obj A' ⟶ K.obj B')
    (f' : K.obj B ⟶ K.obj E) (g' : K.obj B' ⟶ K.obj E') :
    tensor f g ≫ tensor f' g' = tensor (f ≫ f') (g ≫ g')
  associator_natural {A B A' B' A'' B'' : C} (f : K.obj A ⟶ K.obj B) (g : K.obj A' ⟶ K.obj B')
    (h : K.obj A'' ⟶ K.obj B'') : tensor (tensor f g) h ≫ K.map (α_ B B' B'').hom =
      K.map (α_ A A' A'').hom ≫ tensor f (tensor g h)
  leftUnitor_natural {A B : C} (f : K.obj A ⟶ K.obj B) :
    tensor (𝟙 (K.obj (𝟙_ C))) f ≫ K.map (λ_ B).hom = K.map (λ_ A).hom ≫ f
  rightUnitor_natural {A B : C} (f : K.obj A ⟶ K.obj B) :
    tensor f (𝟙 (K.obj (𝟙_ C))) ≫ K.map (ρ_ B).hom = K.map (ρ_ A).hom ≫ f

namespace ValueTensor

variable {K : C ⥤ D} (m : ValueTensor K)

theorem tensor_id (A B : C) : m.tensor (𝟙 (K.obj A)) (𝟙 (K.obj B)) = 𝟙 _ := by
  rw [← K.map_id, ← K.map_id, m.tensor_map, id_tensorHom_id, K.map_id]

/-- The objects of `C`, with all maps between their values. -/
@[nolint unusedArguments]
structure Values (_ : ValueTensor K) where
  /-- The value at an object. -/
  value ::
  /-- The object. -/
  of : C

instance : Category m.Values where
  Hom A B := K.obj A.of ⟶ K.obj B.of
  id A := 𝟙 (K.obj A.of)
  comp f g := f ≫ g

/-- The functor from `C`. -/
@[simps]
def toValues : C ⥤ m.Values where
  obj A := ⟨A⟩
  map a := K.map a

instance : MonoidalCategoryStruct m.Values where
  tensorObj A B := ⟨A.of ⊗ B.of⟩
  tensorHom f g := m.tensor f g
  whiskerLeft A _ _ g := m.tensor (𝟙 (K.obj A.of)) g
  whiskerRight f B := m.tensor f (𝟙 (K.obj B.of))
  tensorUnit := ⟨𝟙_ C⟩
  associator A B E := m.toValues.mapIso (α_ A.of B.of E.of)
  leftUnitor A := m.toValues.mapIso (λ_ A.of)
  rightUnitor A := m.toValues.mapIso (ρ_ A.of)

/-- **The monoidal category of values.** -/
instance : MonoidalCategory m.Values := .ofTensorHom
  (id_tensorHom_id := fun A B => m.tensor_id A.of B.of)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f g f' g' => m.tensor_comp f g f' g')
  (associator_naturality := fun f g h => m.associator_natural f g h)
  (leftUnitor_naturality := fun f => m.leftUnitor_natural f)
  (rightUnitor_naturality := fun f => m.rightUnitor_natural f)
  (pentagon := fun A B E F => by
    change m.tensor (K.map _) (𝟙 _) ≫ K.map _ ≫ m.tensor (𝟙 _) (K.map _) = K.map _ ≫ K.map _
    rw [← K.map_id, ← K.map_id, m.tensor_map, m.tensor_map, ← K.map_comp, ← K.map_comp,
      ← K.map_comp, tensorHom_id, id_tensorHom]
    exact congrArg K.map (MonoidalCategory.pentagon A.of B.of E.of F.of))
  (triangle := fun A B => by
    change K.map _ ≫ m.tensor (𝟙 _) (K.map _) = m.tensor (K.map _) (𝟙 _)
    rw [← K.map_id, ← K.map_id, m.tensor_map, m.tensor_map, ← K.map_comp, tensorHom_id,
      id_tensorHom]
    exact congrArg K.map (MonoidalCategory.triangle A.of B.of))

instance : m.toValues.Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f A => by
      change m.tensor (K.map f) (𝟙 (K.obj A)) ≫ 𝟙 _ = 𝟙 _ ≫ K.map _
      rw [← K.map_id A, m.tensor_map, tensorHom_id, Category.comp_id, Category.id_comp]
    μIso_hom_natural_right := fun A f => by
      change m.tensor (𝟙 (K.obj A)) (K.map f) ≫ 𝟙 _ = 𝟙 _ ≫ K.map _
      rw [← K.map_id A, m.tensor_map, id_tensorHom, Category.comp_id, Category.id_comp]
    associativity := fun A B E => by
      change m.tensor (𝟙 (K.obj (A ⊗ B))) (𝟙 (K.obj E)) ≫ 𝟙 _ ≫ K.map (α_ A B E).hom =
        K.map (α_ A B E).hom ≫ m.tensor (𝟙 (K.obj A)) (𝟙 (K.obj (B ⊗ E))) ≫ 𝟙 _
      rw [m.tensor_id, m.tensor_id]
      simp
    left_unitality := fun A => by
      change K.map (λ_ A).hom = m.tensor (𝟙 (K.obj (𝟙_ C))) (𝟙 (K.obj A)) ≫ 𝟙 _ ≫ K.map _
      rw [m.tensor_id, Category.id_comp, Category.id_comp]
    right_unitality := fun A => by
      change K.map (ρ_ A).hom = m.tensor (𝟙 (K.obj A)) (𝟙 (K.obj (𝟙_ C))) ≫ 𝟙 _ ≫ K.map _
      rw [m.tensor_id, Category.id_comp, Category.id_comp] }

section Preadditive

variable [Preadditive D]

instance : Preadditive m.Values where
  homGroup A B := inferInstanceAs (AddCommGroup (K.obj A.of ⟶ K.obj B.of))
  add_comp A B E f f' g := Preadditive.add_comp (K.obj A.of) (K.obj B.of) (K.obj E.of) f f' g
  comp_add A B E f g g' := Preadditive.comp_add (K.obj A.of) (K.obj B.of) (K.obj E.of) f g g'

/-- Products are additive in the category of values if they are so with identities. -/
theorem monoidalPreadditive
    (hl : ∀ {A B : C} (E : C) (f g : K.obj A ⟶ K.obj B),
      m.tensor (𝟙 (K.obj E)) (f + g) = m.tensor (𝟙 _) f + m.tensor (𝟙 _) g)
    (hr : ∀ {A B : C} (E : C) (f g : K.obj A ⟶ K.obj B),
      m.tensor (f + g) (𝟙 (K.obj E)) = m.tensor f (𝟙 _) + m.tensor g (𝟙 _)) :
    MonoidalPreadditive m.Values where
  whiskerLeft_zero {E A B} := by
    have h := hl E.of (0 : K.obj A.of ⟶ K.obj B.of) 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  zero_whiskerRight {E A B} := by
    have h := hr E.of (0 : K.obj A.of ⟶ K.obj B.of) 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  whiskerLeft_add {E _ _} f g := hl E.of f g
  add_whiskerRight {E _ _} f g := hr E.of f g

end Preadditive

end ValueTensor

section Scaled

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜] [MonoidalPreadditive 𝒜]
  (G : C ⥤ 𝒜) [G.Monoidal]

/-- **All maps between values** of a monoidal functor are combinations of values of maps and
endomorphisms of the unit, if the maps from the unit are and there are duals. -/
theorem Functor.mem_closure_scaled {A A' B : C} [ExactPairing A A']
    (h : ∀ g : 𝟙_ 𝒜 ⟶ G.obj (B ⊗ A'), g ∈ AddSubgroup.closure
      {g | ∃ (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (b : 𝟙_ C ⟶ B ⊗ A'), r ≫ ε G ≫ G.map b = g})
    (f : G.obj A ⟶ G.obj B) : f ∈ AddSubgroup.closure
      {f | ∃ (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (a : A ⟶ B),
        (λ_ (G.obj A)).inv ≫ r ▷ G.obj A ≫ (λ_ (G.obj A)).hom ≫ G.map a = f} := by
  let _ := Functor.Monoidal.mapExactPairing G A A'
  let e := tensorRightHomEquiv (𝟙_ 𝒜) (G.obj A) (G.obj A') (G.obj B)
  let ψ : (𝟙_ 𝒜 ⟶ G.obj (B ⊗ A')) →+ (G.obj A ⟶ G.obj B) :=
    { toFun := fun g => (λ_ _).inv ≫ e.symm (g ≫ δ G _ _)
      map_zero' := by simp [e, tensorRightHomEquiv]
      map_add' := fun g g' => by simp [e, tensorRightHomEquiv] }
  have hf : ψ (e ((λ_ _).hom ≫ f) ≫ μ G _ _) = f := by simp [ψ]
  rw [← hf]
  refine AddSubgroup.closure_induction (p := fun g _ => ψ g ∈ _) ?_ ?_ ?_ ?_ (h _)
  · rintro _ ⟨r, b, rfl⟩
    refine AddSubgroup.subset_closure
      ⟨r, (λ_ A).inv ≫ (tensorRightHomEquiv (𝟙_ C) A A' B).symm b, ?_⟩
    change _ = (λ_ _).inv ≫ ((r ≫ ε G ≫ G.map b) ≫ δ G _ _) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (μ G A' A ≫ G.map (ε_ A A') ≫ η G) ≫ (ρ_ _).hom
    change _ ≫ _ ≫ _ ≫ G.map ((λ_ A).inv ≫ b ▷ A ≫ (α_ _ _ _).hom ≫ B ◁ ε_ A A' ≫
      (ρ_ B).hom) = _
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    simp [← Functor.LaxMonoidal.associativity_assoc, ← μ_natural_left_assoc,
      ← comp_whiskerRight_assoc, -comp_whiskerRight]
  · rw [_root_.map_zero]
    exact zero_mem _
  · exact fun x y _ _ hx hy => (_root_.map_add ψ x y).symm ▸ add_mem hx hy
  · exact fun x _ hx => (_root_.map_neg ψ x).symm ▸ neg_mem hx

end Scaled

end CategoryTheory
