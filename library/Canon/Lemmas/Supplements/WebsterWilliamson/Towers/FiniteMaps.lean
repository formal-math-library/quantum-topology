import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.GroupTheory.Index

/-!
# Finite groups of maps in a triangulated category

If there are finitely many maps between the shifts of the generators of a triangulated category,
then there are finitely many maps between all its objects.

## Main result

* `Supplements.Towers.finite_of_triangEnvelope`
-/

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace Supplements.Towers

theorem finite_of_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] [Finite A] [Finite C]
    {f : A → B} {g : B →+ C} (h : ∀ b, g b = 0 → ∃ a, f a = b) : Finite B :=
  g.finite_iff_finite_ker_range.2 ⟨((Set.finite_range f).subset h).to_subtype, inferInstance⟩

section Maps

variable {D : Type*} [Category* D] [HasShift D ℤ]

/-- The maps between the shifts of two objects. -/
theorem forall_finite_shift_iff {X Y : D} :
    (∀ i : ℤ, Finite (X⟦i⟧ ⟶ Y)) ↔ ∀ i : ℤ, Finite (X ⟶ Y⟦i⟧) := by
  have h (i : ℤ) : (X⟦-i⟧ ⟶ Y) ≃ (X ⟶ Y⟦i⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D i)).homEquiv.trans
      ((shiftNegShift X i).homCongr (Iso.refl _))
  exact ⟨fun H i ↦ (h i).finite_iff.1 (H _), fun H i ↦ by
    have := (h (-i)).finite_iff.2 (H _)
    rwa [neg_neg] at this⟩

variable [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- The objects with finitely many maps to the shifts of `Y`. -/
def finiteSource (Y : D) : ObjectProperty D := fun X ↦ ∀ i : ℤ, Finite (X ⟶ Y⟦i⟧)

/-- The objects with finitely many maps from the shifts of `X`. -/
def finiteTarget (X : D) : ObjectProperty D := fun Y ↦ ∀ i : ℤ, Finite (X⟦i⟧ ⟶ Y)

variable {X Y : D}

instance : (finiteSource Y).IsStableUnderRetracts where
  of_retract r h i := have := h i; .of_injective (fun f ↦ r.r ≫ f) fun f g hfg ↦ by
    simpa using congr(r.i ≫ $hfg)

instance : (finiteTarget X).IsStableUnderRetracts where
  of_retract r h i := have := h i; .of_injective (fun f ↦ f ≫ r.i) fun f g hfg ↦ by
    simpa using congr($hfg ≫ r.r)

instance : (finiteSource Y).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, fun _ ↦ ⟨Equiv.ofUnique _ (Fin 1)⟩⟩
  isStableUnderShiftBy n := ⟨fun X h ↦ forall_finite_shift_iff.1 fun i ↦
    have := forall_finite_shift_iff.2 h (n + i)
    .of_equiv _ (((shiftFunctorAdd D n i).app X).homCongr (Iso.refl Y))⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun i ↦
    have := h₁ i
    have := h₃ i
    finite_of_exact (f := fun f : T.obj₃ ⟶ Y⟦i⟧ ↦ T.mor₂ ≫ f)
      (g := (AddMonoidHom.mk' (fun f ↦ T.mor₁ ≫ f) fun _ _ ↦ Preadditive.comp_add ..))
        fun f hf ↦ (Triangle.yoneda_exact₂ T hT f hf).imp fun _ h ↦ h.symm

instance : (finiteTarget X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, fun _ ↦ ⟨Equiv.ofUnique _ (Fin 1)⟩⟩
  isStableUnderShiftBy n := ⟨fun Y h ↦ forall_finite_shift_iff.2 fun i ↦
    have := forall_finite_shift_iff.1 h (n + i)
    .of_equiv _ ((Iso.refl X).homCongr ((shiftFunctorAdd D n i).app Y))⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun i ↦
    have := h₁ i
    have := h₃ i
    finite_of_exact (f := fun f : X⟦i⟧ ⟶ T.obj₁ ↦ f ≫ T.mor₁)
      (g := (AddMonoidHom.mk' (fun f ↦ f ≫ T.mor₂) fun _ _ ↦ Preadditive.add_comp ..))
        fun f hf ↦ (Triangle.coyoneda_exact₂ T hT f hf).imp fun _ h ↦ h.symm

end Maps

section Envelope

variable {T D : Type*} [Category* T] [Category* D] [Preadditive T] [Preadditive D] [HasZeroObject T]
  [HasZeroObject D] [HasShift T ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated T] [Pretriangulated D] (M : T ⥤ D)
  [M.CommShift ℤ] [M.IsTriangulated] {P : ObjectProperty T}

instance (Q : ObjectProperty D) [Q.IsStableUnderRetracts] :
    (Q.inverseImage M).IsStableUnderRetracts :=
  ⟨fun r h ↦ Q.prop_of_retract (r.map M) h⟩

/-- If there are finitely many maps between the shifts of the images of the generators, then there
are finitely many maps between the images of all objects. -/
theorem finite_of_triangEnvelope
    (hP : ∀ ⦃X Y⦄, P X → P Y → ∀ i : ℤ, Finite (M.obj X ⟶ (M.obj Y)⟦i⟧)) {X Y : T}
    (hX : P.triangEnvelope X) (hY : P.triangEnvelope Y) (i : ℤ) :
    Finite (M.obj X ⟶ (M.obj Y)⟦i⟧) := by
  have h₁ {Y : T} (hY : P Y) : P.triangEnvelope ≤ (finiteSource (M.obj Y)).inverseImage M :=
    (ObjectProperty.triangEnvelope_le_iff _).2 fun X hX ↦ hP hX hY
  have h₂ : P.triangEnvelope ≤ (finiteTarget (M.obj X)).inverseImage M :=
    (ObjectProperty.triangEnvelope_le_iff _).2 fun Y hY ↦ forall_finite_shift_iff.2 (h₁ hY X hX)
  exact forall_finite_shift_iff.1 (h₂ Y hY) i

end Envelope

end Supplements.Towers
