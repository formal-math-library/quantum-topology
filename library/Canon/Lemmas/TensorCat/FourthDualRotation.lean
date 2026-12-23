/-
Rotation of morphisms from and to the unit object of a monoidal category with right duals, and
isomorphisms of an object of a fusion category with its fourth dual.
-/
import Canon.Lemmas.TensorCat.FourthDual
import Canon.Lemmas.TensorCat.FourthDualExistence

/-!
# Rotation and the fourth dual

In a monoidal category with right duals a morphism `f : 𝟙 ⟶ X ⊗ Y` is rotated to a morphism
`𝟙 ⟶ Y ⊗ Xᘁᘁ`, and a morphism `h : Y ⊗ X ⟶ 𝟙` to a morphism `Xᘁᘁ ⊗ Y ⟶ 𝟙`. The composites of rotated
morphisms are quantum traces: `f : 𝟙 ⟶ X ⊗ Y` and `h : Y ⊗ Xᘁᘁ ⟶ 𝟙` define a morphism
`c : Xᘁ ⟶ Xᘁᘁᘁ`, the rotation of `f` followed by `h` is the quantum trace of `c`, and `f` followed by
a morphism `g : X ⟶ Xᘁᘁᘁᘁ` and the rotation of `h` is the quantum trace of `g ≫ cᘁ`.

## Main results

* `TensorCat.rotateFromUnit`, `TensorCat.rotateToUnit`: the rotations.
* `TensorCat.rotateFromUnit_comp`, `TensorCat.comp_rotateToUnit`: their composites.
* `TensorCat.quantumTrace_eq_quantumTrace_comp_mate`: in a fusion category over an algebraically
  closed field, the isomorphisms `X ≅ Xᘁᘁᘁᘁ` that are natural and normalised on simple objects
  preserve the quantum traces.
* `TensorCat.eq_of_quantumTrace_comp_mate_eq`: the quantum traces determine a morphism
  `X ⟶ Xᘁᘁᘁᘁ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Rotation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem tensorRightHomEquiv_unit_comp {X Y : C} (a : (Xᘁ : C) ⟶ Y) :
    tensorRightHomEquiv (𝟙_ C) (Xᘁ : C) ((Xᘁ : C)ᘁ : C) Y ((λ_ (Xᘁ : C)).hom ≫ a) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ a ▷ ((Xᘁ : C)ᘁ : C) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

theorem coevaluation_comp_tensorLeftHomEquiv_symm {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    η_ X (Xᘁ : C) ≫ X ◁ ((ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm f) =
      f := by
  apply (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm.injective
  generalize (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm f = a
  rw [Equiv.symm_apply_eq]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

theorem tensorRightHomEquiv_whiskerRight_comp_evaluation_unit {Y Z : C} (h : Y ⊗ Z ⟶ 𝟙_ C) :
    (tensorRightHomEquiv Y Z (Zᘁ : C) (𝟙_ C) h ≫ (λ_ (Zᘁ : C)).hom) ▷ Z ≫ ε_ Z (Zᘁ : C) = h := by
  apply (tensorRightHomEquiv Y Z (Zᘁ : C) (𝟙_ C)).injective
  generalize tensorRightHomEquiv Y Z (Zᘁ : C) (𝟙_ C) h = b
  rw [← Equiv.eq_symm_apply]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

theorem tensorLeftHomEquiv_symm_comp_unit {Y Z : C} (b : Y ⟶ Z) :
    (tensorLeftHomEquiv Y Z (Zᘁ : C) (𝟙_ C)).symm (b ≫ (ρ_ Z).inv) =
      (Zᘁ : C) ◁ b ≫ ε_ Z (Zᘁ : C) := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- The morphism `Xᘁ ⟶ Xᘁᘁᘁ` that two morphisms `f : 𝟙 ⟶ X ⊗ Y` and `h : Y ⊗ Xᘁᘁ ⟶ 𝟙` define:
`f` is bent to `Xᘁ ⟶ Y`, `h` is bent to `Y ⟶ Xᘁᘁᘁ`. -/
def bendComp {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (h : Y ⊗ ((Xᘁ : C)ᘁ : C) ⟶ 𝟙_ C) :
    (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C) :=
  ((ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm f) ≫
    (tensorRightHomEquiv Y ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) (𝟙_ C) h ≫ (λ_ _).hom)

/-- The rotation of a morphism from the unit object: a morphism `f : 𝟙 ⟶ X ⊗ Y` goes to the
morphism `𝟙 ⟶ Y ⊗ Xᘁᘁ` that corresponds to it under the bijections
`Hom(𝟙, X ⊗ Y) ≃ Hom(Xᘁ, Y) ≃ Hom(𝟙, Y ⊗ Xᘁᘁ)` given by the dualities of `X` and of `Xᘁ`. -/
def rotateFromUnit {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ Y ⊗ ((Xᘁ : C)ᘁ : C) :=
  tensorRightHomEquiv (𝟙_ C) (Xᘁ : C) ((Xᘁ : C)ᘁ : C) Y
    ((λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm f)

/-- The rotation of a morphism to the unit object: a morphism `h : Y ⊗ X ⟶ 𝟙` goes to the
morphism `Xᘁᘁ ⊗ Y ⟶ 𝟙` that corresponds to it under the bijections
`Hom(Y ⊗ X, 𝟙) ≃ Hom(Y, Xᘁ) ≃ Hom(Xᘁᘁ ⊗ Y, 𝟙)` given by the dualities of `X` and of `Xᘁ`. -/
def rotateToUnit {X Y : C} (h : Y ⊗ X ⟶ 𝟙_ C) : ((Xᘁ : C)ᘁ : C) ⊗ Y ⟶ 𝟙_ C :=
  (tensorLeftHomEquiv Y (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙_ C)).symm
    (tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C) h ≫ (λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv)

/-- The rotation of `f : 𝟙 ⟶ X ⊗ Y` followed by `h : Y ⊗ Xᘁᘁ ⟶ 𝟙` is the quantum trace of the
morphism `Xᘁ ⟶ Xᘁᘁᘁ` that `f` and `h` define. -/
theorem rotateFromUnit_comp {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (h : Y ⊗ ((Xᘁ : C)ᘁ : C) ⟶ 𝟙_ C) :
    rotateFromUnit f ≫ h = quantumTraceB (bendComp f h) := by
  have hb := tensorRightHomEquiv_whiskerRight_comp_evaluation_unit h
  rw [rotateFromUnit, tensorRightHomEquiv_unit_comp, quantumTraceB, bendComp]
  conv_lhs => rw [← hb]
  rw [comp_whiskerRight (_ ≫ _) (_ ≫ _), Category.assoc, Category.assoc]

/-- A morphism `f : 𝟙 ⟶ X ⊗ Y` followed by `g : X ⟶ Xᘁᘁᘁᘁ` and the rotation of
`h : Y ⊗ Xᘁᘁ ⟶ 𝟙` is the quantum trace of `g` followed by the dual of the morphism
`Xᘁ ⟶ Xᘁᘁᘁ` that `f` and `h` define. -/
theorem comp_rotateToUnit {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (h : Y ⊗ ((Xᘁ : C)ᘁ : C) ⟶ 𝟙_ C)
    (g : X ⟶ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) :
    f ≫ g ▷ Y ≫ rotateToUnit h = quantumTraceB (g ≫ (bendComp f h)ᘁ) := by
  have ha := coevaluation_comp_tensorLeftHomEquiv_symm f
  rw [rotateToUnit, ← Category.assoc (tensorRightHomEquiv _ _ _ _ h),
    tensorLeftHomEquiv_symm_comp_unit, quantumTraceB, comp_whiskerRight, Category.assoc]
  conv_rhs => rw [rightAdjointMate_comp_evaluation, bendComp, whiskerLeft_comp _ (_ ≫ _) (_ ≫ _)]
  conv_lhs => rw [← ha]
  rw [Category.assoc, whisker_exchange_assoc, Category.assoc]

/-- Every morphism `c : Xᘁ ⟶ Xᘁᘁᘁ` is the one that two morphisms `𝟙 ⟶ X ⊗ Xᘁ` and
`Xᘁ ⊗ Xᘁᘁ ⟶ 𝟙` define. -/
theorem bendComp_coevaluation {X : C} (c : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C)) :
    bendComp (η_ X (Xᘁ : C)) (c ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ ((Xᘁ : C)ᘁ : C) _) = c := by
  have h1 : (ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) (Xᘁ : C)).symm
      (η_ X (Xᘁ : C)) = 𝟙 _ := by
    rw [Iso.inv_comp_eq, Equiv.symm_apply_eq, Category.comp_id]
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
    monoidal
  have h2 : tensorRightHomEquiv (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) (𝟙_ C)
      (c ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ ((Xᘁ : C)ᘁ : C) _) ≫ (λ_ _).hom = c := by
    rw [← Iso.eq_comp_inv, ← Equiv.eq_symm_apply]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  rw [bendComp, h1, h2, Category.id_comp]

end Rotation

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]
  {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}

include k in
theorem quantumTrace_eq_quantumTrace_comp_mate
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {X : C} (c : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C)) :
    quantumTraceB c = quantumTraceB ((g X).hom ≫ cᘁ) := by
  have hd := fun Y : C => comp_rightAdjointMate_eq_id k hnat hsimple Y
  have h1 : ((g X).inv)ᘁ = (g (Xᘁ : C)).hom := by
    have h : ((g X).hom)ᘁ ≫ ((g X).inv)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.comp_id (g (Xᘁ : C)).hom, ← h, ← Category.assoc, hd, Category.id_comp]
  have h2 : (((g X).hom)ᘁ)ᘁ = (g ((Xᘁ : C)ᘁ : C)).hom := by
    have h : (((g X).hom)ᘁ)ᘁ ≫ ((g (Xᘁ : C)).hom)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, hd, rightAdjointMate_id]
    have h' : ((g (Xᘁ : C)).hom)ᘁ ≫ ((g (Xᘁ : C)).inv)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.comp_id (rightAdjointMate (rightAdjointMate (g X).hom)), ← h',
      ← Category.assoc, h, ← hd (Xᘁ : C), Category.assoc, h', Category.comp_id]
  rw [← loop_eq_quantumTrace k hnat hsimple X, ← quantumTrace_mate_eq_loop]
  congr 1
  rw [comp_rightAdjointMate, h1, comp_rightAdjointMate, comp_rightAdjointMate,
    comp_rightAdjointMate, h2, ← Category.assoc, ← hnat, Category.assoc, hd, Category.comp_id]

include k in
/-- Two morphisms `e`, `e'` from an object `V` of a fusion category over an algebraically closed
field to its fourth dual are equal if the quantum traces of `e ≫ cᘁ` and of `e' ≫ cᘁ` are equal for
every `c : Vᘁ ⟶ Vᘁᘁᘁ`. -/
theorem eq_of_quantumTrace_comp_mate_eq {V : C} (e e' : V ⟶ ((((Vᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C))
    (h : ∀ c : (Vᘁ : C) ⟶ (((Vᘁ : C)ᘁ : C)ᘁ : C),
      quantumTraceB (e ≫ cᘁ) = quantumTraceB (e' ≫ cᘁ)) : e = e' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C) := fun c =>
    (exists_iso_quantumTrace_eq k c.out).choose
  let s := stdIso k a V
  have ht : ((s.invᘁ)ᘁ ≫ s.inv) ≫ s.hom ≫ (s.homᘁ)ᘁ = 𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Iso.inv_hom_id, rightAdjointMate_id, rightAdjointMate_id]
  have key : (e - e') ≫ (s.invᘁ)ᘁ ≫ s.inv = 0 := by
    refine eq_zero_of_quantumTrace_comp_stdIso k a _ fun f => ?_
    have h1 : ((e - e') ≫ (s.invᘁ)ᘁ ≫ s.inv) ≫ (stdIso k a V).hom = (e - e') ≫ (s.invᘁ)ᘁ := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 := h ((s.inv ≫ f)ᘁ)
    have h3 : ∀ x y : V ⟶ ((Vᘁ : C)ᘁ : C), (x - y) ▷ (Vᘁ : C) = x ▷ (Vᘁ : C) - y ▷ (Vᘁ : C) :=
      fun x y => (tensorRight (Vᘁ : C)).map_sub
    rw [h1, quantumTrace_comp, Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Preadditive.sub_comp]
    unfold quantumTraceB at h2 ⊢
    rw [h3, Preadditive.sub_comp, Preadditive.comp_sub, h2, sub_self]
  rw [← sub_eq_zero, ← Category.comp_id (e - e'), ← ht, ← Category.assoc, key, Limits.zero_comp]

end Fusion

end TensorCat
