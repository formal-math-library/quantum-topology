import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Natural numbers with rational 2-morphisms

The strict linear bicategory with one object, the natural numbers as 1-morphisms, composed by
addition, and the rationals as the 2-morphisms between any two of them, with the rescalings of
its category of 1-morphisms.
-/

open CategoryTheory Bicategory

namespace ShortProofs.FusionTwo.NonWhiskering

/-- The one object. -/
inductive Pt : Type
  | pt

/-- A 1-morphism: a natural number. -/
@[ext]
structure Line : Type where
  /-- The natural number. -/
  deg : ℕ

instance : Category.{0} Line where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp η θ := ((η * θ : ℚ) : ℚ)
  id_comp η := one_mul (η : ℚ)
  comp_id η := mul_one (η : ℚ)
  assoc η θ ρ := mul_assoc (η : ℚ) θ ρ

/-- The scalar of a 2-morphism. -/
def val {p q : Line} (η : p ⟶ q) : ℚ := η

/-- The 2-morphism with a given scalar. -/
def cell {p q : Line} (r : ℚ) : p ⟶ q := r

theorem val_ext {p q : Line} {η θ : p ⟶ q} (h : val η = val θ) : η = θ := h

@[simp]
theorem val_cell {p q : Line} (r : ℚ) : val (cell r : p ⟶ q) = r := rfl

@[simp]
theorem val_id (p : Line) : val (𝟙 p) = 1 := rfl

@[simp]
theorem val_comp {p q r : Line} (η : p ⟶ q) (θ : q ⟶ r) : val (η ≫ θ) = val η * val θ := rfl

@[simp]
theorem val_eqToHom {p q : Line} (h : p = q) : val (eqToHom h) = 1 := by
  subst h; rfl

instance : Bicategory.{0, 0} Pt where
  Hom _ _ := Line
  id _ := ⟨0⟩
  comp p q := ⟨p.deg + q.deg⟩
  homCategory _ _ := inferInstanceAs (Category Line)
  whiskerLeft _ _ _ η := cell (val η)
  whiskerRight η _ := cell (val η)
  associator p q r := eqToIso (Line.ext (add_assoc p.deg q.deg r.deg))
  leftUnitor p := eqToIso (Line.ext (zero_add p.deg))
  rightUnitor p := eqToIso (Line.ext (add_zero p.deg))
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := val_ext (by simp)
  comp_whiskerLeft _ _ _ _ η := val_ext (by simp)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := val_ext (by simp)
  whiskerRight_comp η _ _ := val_ext (by simp)
  whisker_assoc _ _ _ η _ := val_ext (by simp)
  whisker_exchange η θ := val_ext (mul_comm _ _)
  pentagon _ _ _ _ := val_ext (by simp)
  triangle _ _ := val_ext (by simp)

instance : Bicategory.Strict Pt where
  id_comp p := Line.ext (zero_add p.deg)
  comp_id p := Line.ext (add_zero p.deg)
  assoc p q r := Line.ext (add_assoc p.deg q.deg r.deg)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance (x y : Pt) : Preadditive (x ⟶ y) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ η η' θ := val_ext (add_mul (val η) (val η') (val θ))
  comp_add _ _ _ η θ θ' := val_ext (mul_add (val η) (val θ) (val θ'))

instance (x y : Pt) : Linear ℚ (x ⟶ y) where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r η θ := val_ext (mul_assoc r (val η) (val θ))
  comp_smul _ _ _ η r θ := val_ext (mul_left_comm (val η) r (val θ))

instance : LocallyLinear ℚ Pt where
  homFinite _ _ := ⟨fun _ _ => inferInstanceAs (FiniteDimensional ℚ ℚ)⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

section Rescale

variable (a : ℕ → ℚ) (ha : ∀ n, a n ≠ 0)

/-- Rescaling a 2-morphism from `p` to `q` by `a q / a p`. -/
def rescale : Line ⥤ Line where
  obj p := p
  map {p q} η := cell (a q.deg / a p.deg * val η)
  map_id p := val_ext (by simp [div_self (ha p.deg)])
  map_comp {p q r} η θ := val_ext (by
    simp only [val_cell, val_comp]
    field_simp [ha p.deg, ha q.deg])

end Rescale

end ShortProofs.FusionTwo.NonWhiskering
