/-
First examples and consequences of the definitions of module categories: the regular
action of a linear monoidal category on itself is bilinear.
-/
import Canon.TensorCat.ModuleCategory

/-!
# Lemmas on module categories

* `TensorCat.actionLinear_self`: the action of a `k`-linear monoidal category on itself by the
  tensor product is bilinear on morphisms.
* `TensorCat.ActionLinear.actionHomRight_zero`, `TensorCat.ActionLinear.actionHomRight_neg` and
  their analogues in the other variable: a bilinear action preserves zero and negatives.
* `TensorCat.ActionLinear.actionHom_add`, `TensorCat.ActionLinear.add_actionHom`: the two-variable
  module product of morphisms is additive in each variable.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- The regular action of a `k`-linear monoidal category on itself, `c ⊙ₗ m = c ⊗ m`, is
bilinear on morphisms. -/
instance actionLinear_self (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : ActionLinear k C C where
  add_actionHomLeft f g m := MonoidalPreadditive.add_whiskerRight (f := f) (g := g) (X := m)
  actionHomRight_add c _ _ f g := MonoidalPreadditive.whiskerLeft_add (X := c) (f := f) (g := g)
  smul_actionHomLeft r _ _ f m := MonoidalLinear.smul_whiskerRight (X := m) r f
  actionHomRight_smul r c _ _ f := MonoidalLinear.whiskerLeft_smul c r f

section

variable (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- A bilinear action sends a zero morphism of the acted category to zero. -/
theorem ActionLinear.actionHomRight_zero (c : C) (m m' : M) : c ⊴ₗ (0 : m ⟶ m') = 0 := by
  have h := ActionLinear.actionHomRight_add (k := k) c (0 : m ⟶ m') 0
  rw [add_zero] at h
  exact left_eq_add.mp h

include k in
/-- A bilinear action sends a zero morphism of the acting category to zero. -/
theorem ActionLinear.zero_actionHomLeft (c c' : C) (m : M) : (0 : c ⟶ c') ⊵ₗ m = 0 := by
  have h := ActionLinear.add_actionHomLeft (k := k) (0 : c ⟶ c') 0 m
  rw [add_zero] at h
  exact left_eq_add.mp h

include k in
/-- A bilinear action commutes with negation of morphisms of the acted category. -/
theorem ActionLinear.actionHomRight_neg (c : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ (-f) = -(c ⊴ₗ f) := by
  have h := ActionLinear.actionHomRight_add (k := k) c f (-f)
  rw [add_neg_cancel, ActionLinear.actionHomRight_zero k] at h
  exact eq_neg_of_add_eq_zero_right h.symm

include k in
/-- A bilinear action commutes with negation of morphisms of the acting category. -/
theorem ActionLinear.neg_actionHomLeft {c c' : C} (f : c ⟶ c') (m : M) :
    (-f) ⊵ₗ m = -(f ⊵ₗ m) := by
  have h := ActionLinear.add_actionHomLeft (k := k) f (-f) m
  rw [add_neg_cancel, ActionLinear.zero_actionHomLeft k] at h
  exact eq_neg_of_add_eq_zero_right h.symm

include k in
/-- For a bilinear action the module product of morphisms is additive in the second variable. -/
theorem ActionLinear.actionHom_add {c c' : C} (f : c ⟶ c') {m m' : M} (g h : m ⟶ m') :
    f ⊙ₗₘ (g + h) = f ⊙ₗₘ g + f ⊙ₗₘ h := by
  rw [actionHom_def, actionHom_def, actionHom_def, ActionLinear.actionHomRight_add (k := k),
    Preadditive.comp_add]

include k in
/-- For a bilinear action the module product of morphisms is additive in the first variable. -/
theorem ActionLinear.add_actionHom {c c' : C} (f g : c ⟶ c') {m m' : M} (h : m ⟶ m') :
    (f + g) ⊙ₗₘ h = f ⊙ₗₘ h + g ⊙ₗₘ h := by
  rw [actionHom_def, actionHom_def, actionHom_def, ActionLinear.add_actionHomLeft (k := k),
    Preadditive.add_comp]

/-- For a bilinear action the module product of morphisms is `k`-linear in the second
variable. -/
theorem ActionLinear.actionHom_smul (r : k) {c c' : C} (f : c ⟶ c') {m m' : M} (g : m ⟶ m') :
    f ⊙ₗₘ (r • g) = r • (f ⊙ₗₘ g) := by
  rw [actionHom_def, actionHom_def, ActionLinear.actionHomRight_smul, Linear.comp_smul]

/-- For a bilinear action the module product of morphisms is `k`-linear in the first
variable. -/
theorem ActionLinear.smul_actionHom (r : k) {c c' : C} (f : c ⟶ c') {m m' : M} (g : m ⟶ m') :
    (r • f) ⊙ₗₘ g = r • (f ⊙ₗₘ g) := by
  rw [actionHom_def, actionHom_def, ActionLinear.smul_actionHomLeft, Linear.smul_comp]

end

end TensorCat
