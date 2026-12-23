import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Functor
import Canon.Other.Proofs.Lemmas.Category.FourthDual
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The trace-exchanging isomorphisms form a monoidal natural isomorphism

In a fusion category the morphisms `Xᘁᘁᘁᘁ ⟶ X` turning left traces into right traces are the
components of a monoidal natural isomorphism between the identity and the double dual functor
composed with itself.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

include k

/-- The comparison of the unit with its double dual, used twice, turns left traces into right
traces. -/
theorem leftQuantumTrace_eq_unitFourthDual (h : 𝟙_ C ⟶ ((𝟙_ C)ᘁ)ᘁ) :
    leftQuantumTrace h = rightQuantumTrace
      (((((unitDoubleDualIso (C := C)).hom)ᘁ)ᘁ ≫ (unitDoubleDualIso (C := C)).hom) ≫ h) := by
  obtain ⟨c, rfl⟩ : ∃ c : k, h = c • (unitDoubleDualIso (C := C)).inv :=
    ⟨endScalar k (h ≫ (unitDoubleDualIso (C := C)).hom), by
      rw [← cancel_mono (unitDoubleDualIso (C := C)).hom, Linear.smul_comp, Iso.inv_hom_id,
        endScalar_smul_id]⟩
  rw [Linear.comp_smul, leftQuantumTrace_smul, rightQuantumTrace_smul,
    leftQuantumTrace_unitDoubleDualIso]
  congr 1
  rw [← rightQuantumTrace_unitDoubleDualIso, ← rightQuantumTrace_doubleDual]
  congr 1
  simp

/-- There is a monoidal natural isomorphism between the identity and the fourth dual which turns
left traces into right traces at every object. -/
theorem exists_fourthDual_monoidalIso :
    ∃ η : LaxMonoidalFunctor.of (𝟭 C) ≅
        LaxMonoidalFunctor.of (doubleDualFunctor C ⋙ doubleDualFunctor C),
      ∀ (X : C) (h : X ⟶ (Xᘁ)ᘁ), leftQuantumTrace h = rightQuantumTrace (η.inv.hom.app X ≫ h) := by
  choose g hg using exists_fourthDual_iso k (C := C)
  have hnat : ∀ {X Y : C} (f : X ⟶ Y),
      f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ := fun {X Y} f => by
    rw [← cancel_epi (g X).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← fourthDual_natural k (hg X) (hg Y) f]
    simp
  refine ⟨LaxMonoidalFunctor.isoOfComponents g hnat ?_ ?_, fun X => hg X⟩
  · show 𝟙 (𝟙_ C) ≫ (g (𝟙_ C)).hom =
      (unitDoubleDualIso (C := C)).inv ≫ (((unitDoubleDualIso (C := C)).inv)ᘁ)ᘁ
    have h := (existsUnique_fourthDual k (𝟙_ C)).unique (hg (𝟙_ C))
      (leftQuantumTrace_eq_unitFourthDual k)
    rw [Category.id_comp, ← cancel_mono (g (𝟙_ C)).inv, Iso.hom_inv_id, h, Category.assoc,
      ← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id, rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id]
  · intro X Y
    show 𝟙 (X ⊗ Y) ≫ (g (X ⊗ Y)).hom = ((g X).hom ⊗ₘ (g Y).hom) ≫
      (doubleDualTensorIso (Xᘁ)ᘁ (Yᘁ)ᘁ).inv ≫ ((doubleDualTensorIso X Y).invᘁ)ᘁ
    rw [Category.id_comp, ← cancel_mono (g (X ⊗ Y)).inv, Iso.hom_inv_id,
      fourthDual_tensor k (hg X) (hg Y) (hg (X ⊗ Y))]
    simp only [Category.assoc]
    rw [← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id, rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom]
    simp

end Canon
