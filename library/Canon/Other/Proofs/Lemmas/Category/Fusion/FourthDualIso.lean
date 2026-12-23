import Canon.Other.Proofs.Category.Fusion.FourthDual

/-!
# Properties of the canonical isomorphism with the fourth dual

Its components are fixed by the exchange of traces, respect tensor product and unit, and are
compatible with duals.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The defining property of the canonical isomorphism. -/
theorem leftQuantumTrace_eq_fourthDualComponent {X : C} (h : X ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace h = rightQuantumTrace ((fourthDualComponent k X).inv ≫ h) :=
  exchangesTraces_fourthDualIso k X h

/-- The defining property determines the canonical isomorphism. -/
theorem fourthDualComponent_unique {X : C} (e : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ)
    (he : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (e.inv ≫ h)) :
    e = fourthDualComponent k X :=
  Iso.ext_inv ((existsUnique_fourthDual k X).unique he
    fun h => leftQuantumTrace_eq_fourthDualComponent k h)

/-- The canonical isomorphism is monoidal. -/
theorem fourthDualComponent_tensor (X Y : C) :
    (fourthDualComponent k (X ⊗ Y)).hom ≫ ((doubleDualTensorIso X Y).homᘁ)ᘁ ≫
        (doubleDualTensorIso (Xᘁ)ᘁ (Yᘁ)ᘁ).hom =
      (fourthDualComponent k X).hom ⊗ₘ (fourthDualComponent k Y).hom := by
  have h := fourthDual_tensor k (fun h => leftQuantumTrace_eq_fourthDualComponent k h)
    (fun h => leftQuantumTrace_eq_fourthDualComponent k (X := Y) h)
    (fun h => leftQuantumTrace_eq_fourthDualComponent k (X := X ⊗ Y) h)
  rw [← cancel_mono ((fourthDualComponent k X).inv ⊗ₘ (fourthDualComponent k Y).inv),
    Category.assoc,
    Category.assoc, ← h, Iso.hom_inv_id, tensorHom_comp_tensorHom]
  simp

/-- The comparison of the unit with its double dual is a square root of the isomorphism with the
fourth dual. -/
theorem fourthDualComponent_unit :
    (unitDoubleDualIso (C := C)).inv ≫ (((unitDoubleDualIso (C := C)).inv)ᘁ)ᘁ =
      (fourthDualComponent k (𝟙_ C)).hom := by
  let e : 𝟙_ C ≅ ((((𝟙_ C)ᘁ)ᘁ)ᘁ)ᘁ := (unitDoubleDualIso (C := C)).symm ≪≫
    rightDualMapIso (rightDualMapIso (unitDoubleDualIso (C := C)).symm)
  have he : e = fourthDualComponent k (𝟙_ C) := fourthDualComponent_unique k e fun h =>
    (leftQuantumTrace_eq_unitFourthDual k h).trans (congrArg (fun m => rightQuantumTrace (m ≫ h))
      (by simp [e, rightDualMapIso]))
  rw [← he]
  simp [e, rightDualMapIso]

/-- The canonical isomorphism at a dual is the transpose of the inverse canonical isomorphism. -/
theorem fourthDualComponent_rightDual (X : C) :
    (fourthDualComponent k Xᘁ).inv = (fourthDualComponent k X).homᘁ :=
  fourthDual_rightDual k (fourthDualComponent k X)
    (fun h => leftQuantumTrace_eq_fourthDualComponent k h)
    fun h => leftQuantumTrace_eq_fourthDualComponent k h

end Canon
