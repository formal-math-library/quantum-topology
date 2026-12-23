import Canon.Other.Proofs.Category.Fusion.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Objects whose endomorphisms are scalars

In a linear category over `k` an object has scalar endomorphisms if each of its endomorphisms is
`c • 𝟙` for exactly one `c : k`. The unit of a tensor category and, over an algebraically closed
field, the simple objects are examples, and there one reads endomorphisms as scalars.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object has scalar endomorphisms if the map sending a scalar to that multiple of the
identity is a bijection onto its endomorphisms; such an object is also called absolutely simple
when the category is semisimple.

-/
class HasScalarEnd_o (X : C) : Prop where
  /-- Every endomorphism is a unique multiple of the identity. -/
  bijective_smul_id : Function.Bijective fun c : k => c • 𝟙 X

/-- The scalar of an endomorphism of an object with scalar endomorphisms, which is the inverse of
`c ↦ c • 𝟙 X`.

-/
noncomputable def endScalar {X : C} [h : HasScalarEnd_o k X] (f : X ⟶ X) : k :=
  (Equiv.ofBijective _ h.bijective_smul_id).symm f

variable {k} {X : C} [HasScalarEnd_o k X]

@[simp]
theorem endScalar_smul_id (f : X ⟶ X) : endScalar k f • 𝟙 X = f :=
  (Equiv.ofBijective _ (HasScalarEnd_o.bijective_smul_id (k := k) (X := X))).apply_symm_apply f

theorem endScalar_eq_iff {f : X ⟶ X} {c : k} : endScalar k f = c ↔ f = c • 𝟙 X :=
  ⟨fun h => by rw [← h, endScalar_smul_id], fun h =>
    (HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1 (by simp [h])⟩

@[simp]
theorem endScalar_id : endScalar k (𝟙 X) = 1 :=
  endScalar_eq_iff.2 (one_smul k _).symm

@[simp]
theorem endScalar_add (f g : X ⟶ X) : endScalar k (f + g) = endScalar k f + endScalar k g :=
  endScalar_eq_iff.2 (by rw [add_smul, endScalar_smul_id, endScalar_smul_id])

@[simp]
theorem endScalar_smul (c : k) (f : X ⟶ X) : endScalar k (c • f) = c * endScalar k f :=
  endScalar_eq_iff.2 (by rw [mul_smul, endScalar_smul_id])

@[simp]
theorem endScalar_comp (f g : X ⟶ X) : endScalar k (f ≫ g) = endScalar k f * endScalar k g := by
  refine endScalar_eq_iff.2 ?_
  conv_lhs => rw [← endScalar_smul_id (k := k) f, ← endScalar_smul_id (k := k) g]
  rw [Linear.smul_comp, Category.id_comp, smul_smul]

variable (k) in
/-- An object with one-dimensional endomorphisms and non-zero identity has scalar
endomorphisms. -/
theorem HasScalarEnd_o.of_finrank {Y : C} (h : finrank k (Y ⟶ Y) = 1) : HasScalarEnd_o k Y := by
  have hne : (𝟙 Y : Y ⟶ Y) ≠ 0 := by
    intro h0
    have : Subsingleton (Y ⟶ Y) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h0, zero_comp, zero_comp]⟩
    simp [finrank_zero_of_subsingleton] at h
  refine ⟨⟨fun a b hab => smul_left_injective k hne hab, fun f => ?_⟩⟩
  exact exists_smul_eq_of_finrank_eq_one h hne f

end Canon

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- In a fusion category the endomorphisms of the tensor unit are the scalars. -/
instance hasScalarEnd_unit [IsFusionCategory k C] : HasScalarEnd_o k (𝟙_ C) :=
  HasScalarEnd_o.of_finrank k IsFusionCategory.finrank_end_unit

variable {C}

/-- Over an algebraically closed field the endomorphisms of a simple object of a fusion category
are the scalars. -/
instance hasScalarEnd_simple [IsFusionCategory k C] [IsAlgClosed k] (X : C) [Simple X] :
    HasScalarEnd_o k X :=
  HasScalarEnd_o.of_finrank k (finrank_endomorphism_simple_eq_one k X)

end Canon
