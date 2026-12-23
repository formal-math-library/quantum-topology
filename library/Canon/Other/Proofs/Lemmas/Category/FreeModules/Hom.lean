import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable

/-!
# Maps between free modules

A map of free modules over an algebra `a` is the same as a map `x ⟶ a ⊗ y` of the generators;
composition multiplies the two coefficients, the first map's on the left, and tensoring from the
right with an object leaves the coefficient in front.

## Main definitions

* `Canon.freeModuleExtend`: the map of free modules given on the generators.
* `Canon.freeModuleTensorMap`: a map of free modules tensored from the right, between free modules.

## Main results

* `Canon.freeModuleExtend_comp`, `Canon.freeModuleTensorMap_extend`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The map of free modules with given values on the generators. -/
def freeModuleExtend {x y : A} (f : x ⟶ a.X ⊗ y) : (freeModule a).obj x ⟶ (freeModule a).obj y where
  f := a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y
  h := by
    show a.X ◁ (a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y) ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y =
      ((α_ _ _ _).inv ≫ μ[a.X] ▷ x) ≫ a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y
    rw [Category.assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 _ ⊗≫ a.X ◁ a.X ◁ f ⊗≫ (a.X ◁ μ[a.X] ≫ μ[a.X]) ▷ y := by monoidal
      _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

/-- The values of a map of free modules on the generators. -/
def freeModuleValue {x y : A} (g : (freeModule a).obj x ⟶ (freeModule a).obj y) : x ⟶ a.X ⊗ y :=
  (λ_ x).inv ≫ η[a.X] ▷ x ≫ g.f

@[simp]
theorem freeModuleValue_extend {x y : A} (f : x ⟶ a.X ⊗ y) :
    freeModuleValue a (freeModuleExtend a f) = f := by
  show (λ_ x).inv ≫ η[a.X] ▷ x ≫ a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y = f
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    MonObj.one_mul]
  simp

/-- A map of free modules is the extension of its values. -/
theorem freeModuleExtend_value {x y : A} (g : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleExtend a (freeModuleValue a g) = g := by
  refine Monad.Algebra.Hom.ext ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : a.X ⊗ x ⟶ a.X ⊗ y, φ = g.f := ⟨g.f, rfl⟩
  have h : a.X ◁ φ ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y = ((α_ _ _ _).inv ≫ μ[a.X] ▷ x) ≫ φ := by
    subst hφ; exact g.h
  suffices a.X ◁ ((λ_ x).inv ≫ η[a.X] ▷ x ≫ φ) ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y = φ by
    subst hφ; exact this
  simp only [whiskerLeft_comp, Category.assoc]
  rw [h]
  calc
    _ = 𝟙 _ ⊗≫ (a.X ◁ η[a.X] ≫ μ[a.X]) ▷ x ≫ φ := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- Maps of free modules agree if their values agree. -/
theorem freeModule_hom_ext {x y : A} {g g' : (freeModule a).obj x ⟶ (freeModule a).obj y}
    (h : freeModuleValue a g = freeModuleValue a g') : g = g' := by
  rw [← freeModuleExtend_value a g, h, freeModuleExtend_value]

/-- The unit gives the identity. -/
theorem freeModuleExtend_unit (x : A) :
    freeModuleExtend a ((λ_ x).inv ≫ η[a.X] ▷ x) = 𝟙 _ :=
  freeModule_hom_ext a <| by
    rw [freeModuleValue_extend]
    exact congrArg ((λ_ x).inv ≫ ·) (Category.comp_id _).symm

/-- The first coefficient is multiplied from the left. -/
theorem freeModuleExtend_comp {x y z : A} (f : x ⟶ a.X ⊗ y) (g : y ⟶ a.X ⊗ z) :
    freeModuleExtend a f ≫ freeModuleExtend a g =
      freeModuleExtend a (f ≫ a.X ◁ g ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ z) :=
  freeModule_hom_ext a <| by
    rw [freeModuleValue_extend]
    show (λ_ x).inv ≫ η[a.X] ▷ x ≫ (a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y) ≫
      a.X ◁ g ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ z = _
    conv_rhs => rw [← freeModuleValue_extend a f]
    show _ = ((λ_ x).inv ≫ η[a.X] ▷ x ≫ a.X ◁ f ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ y) ≫ _
    simp only [Category.assoc]

/-- A map of generators. -/
theorem freeModuleValue_map {x y : A} (h : x ⟶ y) :
    freeModuleValue a ((freeModule a).map h) = h ≫ (λ_ y).inv ≫ η[a.X] ▷ y := by
  show (λ_ x).inv ≫ η[a.X] ▷ x ≫ a.X ◁ h = _
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- A map of generators followed by a map of free modules. -/
theorem map_comp_freeModuleExtend {x y z : A} (h : x ⟶ y) (f : y ⟶ a.X ⊗ z) :
    (freeModule a).map h ≫ freeModuleExtend a f = freeModuleExtend a (h ≫ f) :=
  freeModule_hom_ext a <| by
    rw [freeModuleValue_extend]
    conv_rhs => rw [← freeModuleValue_extend a f]
    obtain ⟨φ, hφ⟩ : ∃ φ : a.X ⊗ y ⟶ a.X ⊗ z, φ = (freeModuleExtend a f).f := ⟨_, rfl⟩
    suffices (λ_ x).inv ≫ η[a.X] ▷ x ≫ a.X ◁ h ≫ φ = h ≫ (λ_ y).inv ≫ η[a.X] ▷ y ≫ φ by
      subst hφ; exact this
    rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- A map of free modules followed by a map of generators. -/
theorem freeModuleExtend_comp_map {x y z : A} (f : x ⟶ a.X ⊗ y) (h : y ⟶ z) :
    freeModuleExtend a f ≫ (freeModule a).map h = freeModuleExtend a (f ≫ a.X ◁ h) :=
  freeModule_hom_ext a <| by
    rw [freeModuleValue_extend]
    conv_rhs => rw [← freeModuleValue_extend a f]
    obtain ⟨φ, hφ⟩ : ∃ φ : a.X ⊗ x ⟶ a.X ⊗ y, φ = (freeModuleExtend a f).f := ⟨_, rfl⟩
    suffices (λ_ x).inv ≫ η[a.X] ▷ x ≫ φ ≫ a.X ◁ h =
        ((λ_ x).inv ≫ η[a.X] ▷ x ≫ φ) ≫ a.X ◁ h by
      subst hφ; exact this
    simp only [Category.assoc]

/-- A map of free modules tensored from the right with `z`. -/
def freeModuleTensorMap {x y : A} (g : (freeModule a).obj x ⟶ (freeModule a).obj y) (z : A) :
    (freeModule a).obj (x ⊗ z) ⟶ (freeModule a).obj (y ⊗ z) :=
  (freeModuleTensorIso a z).inv.app x ≫ ((moduleRightAction a).obj z).map g ≫
    (freeModuleTensorIso a z).hom.app y

/-- Tensoring from the right leaves the coefficient in front. -/
theorem freeModuleTensorMap_extend {x y : A} (f : x ⟶ a.X ⊗ y) (z : A) :
    freeModuleTensorMap a (freeModuleExtend a f) z =
      freeModuleExtend a (f ▷ z ≫ (α_ _ _ _).hom) :=
  freeModule_hom_ext a <| by
    rw [freeModuleValue_extend]
    conv_rhs => rw [← freeModuleValue_extend a f]
    obtain ⟨φ, hφ⟩ : ∃ φ : a.X ⊗ x ⟶ a.X ⊗ y, φ = (freeModuleExtend a f).f := ⟨_, rfl⟩
    suffices (λ_ (x ⊗ z)).inv ≫ η[a.X] ▷ (x ⊗ z) ≫ (α_ a.X x z).inv ≫
        φ ▷ z ≫ (α_ a.X y z).hom =
        ((λ_ x).inv ≫ η[a.X] ▷ x ≫ φ) ▷ z ≫ (α_ a.X y z).hom by
      subst hφ; exact this
    rw [associator_inv_naturality_left_assoc]
    monoidal

end Canon

end
