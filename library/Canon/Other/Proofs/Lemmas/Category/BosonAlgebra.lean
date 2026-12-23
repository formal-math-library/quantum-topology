import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The algebra of a boson

An object `z` with `z ⊗ z ≅ 1` and trivial braiding with itself has an associative pairing, and
`1 ⊞ z` is then a commutative algebra.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object of order two which braids trivially with itself. -/
structure BosonData where
  /-- The object. -/
  obj : C
  /-- Its square is the unit. -/
  mulIso : obj ⊗ obj ≅ 𝟙_ C
  /-- It braids trivially with itself. -/
  braiding_self : (β_ obj obj).hom = 𝟙 _

namespace BosonData

variable {C} (b : BosonData C)

/-- The square is associative: the hexagon and naturality of the braiding force it. -/
theorem mulIso_assoc :
    b.mulIso.hom ▷ b.obj ≫ (λ_ b.obj).hom =
      (α_ b.obj b.obj b.obj).hom ≫ b.obj ◁ b.mulIso.hom ≫ (ρ_ b.obj).hom := by
  have h := BraidedCategory.braiding_naturality_right b.obj b.mulIso.hom
  rw [braiding_tensorUnit_right, braiding_tensor_right_hom, b.braiding_self] at h
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
    Iso.hom_inv_id_assoc] at h
  rw [← cancel_mono (λ_ b.obj).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, Iso.hom_inv_id_assoc]

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The underlying object `1 ⊞ z` of the algebra of a boson. -/
noncomputable def algebra : C :=
  𝟙_ C ⊞ b.obj

/-- The inclusion of the unit. -/
noncomputable def inl : 𝟙_ C ⟶ b.algebra := biprod.inl

/-- The inclusion of the boson. -/
noncomputable def inr : b.obj ⟶ b.algebra := biprod.inr

/-- The projection to the unit. -/
noncomputable def fst : b.algebra ⟶ 𝟙_ C := biprod.fst

/-- The projection to the boson. -/
noncomputable def snd : b.algebra ⟶ b.obj := biprod.snd

/-- The unit is a summand. -/
@[reassoc (attr := simp)]
theorem inl_fst : b.inl ≫ b.fst = 𝟙 _ := biprod.inl_fst

/-- The unit has no component in the boson. -/
@[reassoc (attr := simp)]
theorem inl_snd : b.inl ≫ b.snd = 0 := biprod.inl_snd

/-- The boson has no component in the unit. -/
@[reassoc (attr := simp)]
theorem inr_fst : b.inr ≫ b.fst = 0 := biprod.inr_fst

/-- The boson is a summand. -/
@[reassoc (attr := simp)]
theorem inr_snd : b.inr ≫ b.snd = 𝟙 _ := biprod.inr_snd

/-- The algebra is the sum of the unit and the boson. -/
theorem total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.algebra := biprod.total

/-- Maps into the algebra agree when their components do. -/
theorem hom_ext {X : C} {f g : X ⟶ b.algebra} (h : f ≫ b.fst = g ≫ b.fst)
    (h' : f ≫ b.snd = g ≫ b.snd) : f = g :=
  biprod.hom_ext _ _ h h'

/-- The multiplication: that of the unit, its action on the boson, and the square of the boson. -/
noncomputable def mul : b.algebra ⊗ b.algebra ⟶ b.algebra :=
  ((b.fst ⊗ₘ b.fst) ≫ (λ_ (𝟙_ C)).hom + (b.snd ⊗ₘ b.snd) ≫ b.mulIso.hom) ≫ b.inl +
    ((b.fst ⊗ₘ b.snd) ≫ (λ_ b.obj).hom + (b.snd ⊗ₘ b.fst) ≫ (ρ_ b.obj).hom) ≫ b.inr

/-- The unit component of the multiplication. -/
@[reassoc (attr := simp)]
theorem mul_fst : b.mul ≫ b.fst =
    (b.fst ⊗ₘ b.fst) ≫ (λ_ (𝟙_ C)).hom + (b.snd ⊗ₘ b.snd) ≫ b.mulIso.hom := by
  simp [mul, Preadditive.add_comp]

/-- The boson component of the multiplication. -/
@[reassoc (attr := simp)]
theorem mul_snd : b.mul ≫ b.snd =
    (b.fst ⊗ₘ b.snd) ≫ (λ_ b.obj).hom + (b.snd ⊗ₘ b.fst) ≫ (ρ_ b.obj).hom := by
  simp [mul, Preadditive.add_comp]

variable [MonoidalPreadditive C]

/-- The multiplication is associative. -/
theorem mul_assoc : b.mul ▷ b.algebra ≫ b.mul =
    (α_ b.algebra b.algebra b.algebra).hom ≫ b.algebra ◁ b.mul ≫ b.mul := by
  have ha := b.mulIso_assoc
  apply b.hom_ext
  · simp only [Category.assoc, mul_fst, mul_snd, Preadditive.comp_add,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
      ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft,
      ← associator_naturality_assoc]
    simp [unitors_equal, unitors_inv_equal]
    abel
  · simp only [Category.assoc, mul_fst, mul_snd, Preadditive.comp_add,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
      ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft,
      ← associator_naturality_assoc]
    simp [unitors_equal, ha]
    abel

noncomputable instance : MonObj b.algebra where
  one := b.inl
  mul := b.mul
  one_mul := by
    apply b.hom_ext <;>
      simp [Preadditive.comp_add, whiskerRight_comp_tensorHom_assoc]
  mul_one := by
    apply b.hom_ext <;>
      simp [Preadditive.comp_add, whiskerLeft_comp_tensorHom_assoc, unitors_equal]
  mul_assoc := b.mul_assoc

/-- The multiplication of the algebra. -/
theorem mul_def : (μ : b.algebra ⊗ b.algebra ⟶ b.algebra) = b.mul :=
  rfl

instance : IsCommMonObj b.algebra where
  mul_comm := by
    rw [mul_def]
    apply b.hom_ext
    · simp [Preadditive.comp_add, ← braiding_naturality_assoc, b.braiding_self, unitors_equal,
          unitors_inv_equal]
    · simp [Preadditive.comp_add, ← braiding_naturality_assoc, add_comm]

end BosonData

end Canon
