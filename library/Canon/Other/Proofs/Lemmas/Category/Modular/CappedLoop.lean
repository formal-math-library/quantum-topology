import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.Category.Strand

/-!
# The loop in the Kirby colour round a capped bundle

A morphism `g : Y ⟶ X` is a functional on `Xᘁ ⊗ Y`, and `Xᘁ ⊗ Y` is closed with its mirror
`Yᘁ ⊗ X` by two nested caps. With the loop in the Kirby colour round the first of the two, the
caps are the dimension times the sum over a basis of the morphisms from `X` to `Y` of the
functional of the dual vector beside that of the vector.

## Main definitions

* `Canon.leftBentFunctional`: a morphism as a functional.
* `Canon.leftNestedCap`: the two nested caps.

## Main result

* `Canon.kirbyLoop_leftNestedCap`
-/

open CategoryTheory MonoidalCategory

namespace Canon

open StateSum

universe w v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- A morphism from `Y` to `X` as a functional on `Xᘁ ⊗ Y`. -/
noncomputable def leftBentFunctional {X Y : C} (g : Y ⟶ X) : Xᘁ ⊗ Y ⟶ 𝟙_ C :=
  Xᘁ ◁ g ≫ ε_ X Xᘁ

/-- The two nested caps that close `Xᘁ ⊗ Y` with its mirror `Yᘁ ⊗ X`. -/
noncomputable def leftNestedCap (X Y : C) : (Xᘁ ⊗ Y) ⊗ (Yᘁ ⊗ X) ⟶ 𝟙_ C :=
  (α_ (Xᘁ : C) Y ((Yᘁ : C) ⊗ X)).hom ≫
    (Xᘁ : C) ◁ ((α_ Y (Yᘁ : C) X).inv ≫ pivotalEvaluation Y ▷ X ≫ (λ_ X).hom) ≫ ε_ X Xᘁ

/-- A morphism bent up on the left and capped is its functional on the mirror. -/
theorem bendL'_leftNestedCap {X Y : C} (f : X ⟶ Y) :
    (λ_ ((Yᘁ : C) ⊗ X)).inv ≫ bendL' (Iso.refl (Xᘁ : C)) ((ρ_ X).hom ≫ f) ▷
        ((Yᘁ : C) ⊗ X) ≫ leftNestedCap X Y =
      leftBentFunctional f := by
  rw [bendL', cupL, leftNestedCap, leftBentFunctional, ← rightAdjointMate_comp_evaluation f]
  simp only [Iso.refl_inv, id_whiskerRight, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation X ▷ ((Yᘁ : C) ⊗ X) ⊗≫
          (Xᘁ : C) ◁ (f ▷ (Yᘁ : C) ≫ pivotalEvaluation Y) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫
        (pivotalCoevaluation X ▷ (Yᘁ : C) ≫ ((Xᘁ : C) ⊗ X) ◁ (fᘁ : (Yᘁ : C) ⟶ (Xᘁ : C))) ▷ X ⊗≫
          (Xᘁ : C) ◁ pivotalEvaluation X ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
      rw [pivotalEvaluation_naturality]; monoidal
    _ = 𝟙 _ ⊗≫ fᘁ ▷ X ⊗≫ (pivotalCoevaluation X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ pivotalEvaluation X) ▷ X ⊗≫
          ε_ X (Xᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      have h : pivotalCoevaluation X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ pivotalEvaluation X = ⊗𝟙.hom := by
        simpa [cupL, capR] using cupL_capR' (Iso.refl (Xᘁ : C))
      rw [h]; monoidal

omit [PivotalCategory C] in
/-- Bending down on the left along the dual is the functional. -/
theorem bendL_eq_leftBentFunctional {X Y : C} (g : Y ⟶ X) :
    bendL (Iso.refl (Xᘁ : C)) (g ≫ (ρ_ X).inv) = leftBentFunctional g := by
  simp only [bendL, capL, leftBentFunctional, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  monoidal

end Monoidal

section Modular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

/-- The loop in the Kirby colour round `Xᘁ ⊗ Y`, capped with the mirror, is the dimension times
the sum over dual bases of the functionals. -/
theorem kirbyLoop_leftNestedCap {X Y : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      Module.Basis κ k (X ⟶ Y)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    kirbyLoop k ((Xᘁ : C) ⊗ Y) ▷ ((Yᘁ : C) ⊗ X) ≫ leftNestedCap X Y =
      sphericalDim k C • ∑ i,
        (leftBentFunctional (traceDual b i) ⊗ₘ leftBentFunctional (b i)) ≫
          (λ_ (𝟙_ C)).hom := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let E : (X ⟶ Y) ≃ₗ[k] (𝟙_ C ⟶ (Xᘁ : C) ⊗ Y) :=
    (Linear.homCongr k (ρ_ X).symm (Iso.refl Y)).trans (bendL'Equiv k (Iso.refl _))
  have hE : ∀ f, E f = bendL' (Iso.refl _) ((ρ_ X).hom ≫ f) := fun f => by
    simp [E, bendL'Equiv_apply, Linear.homCongr_apply]
  have hdual : ∀ i, traceDual (b.map E) i = leftBentFunctional (traceDual b i) := fun i => by
    refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
    rw [← pairing_pairingDualBasis (homTracePairing k X Y) (homTracePairing_flip_bijective k X Y)
      b l i, Module.Basis.map_apply, hE, ← bendL_eq_leftBentFunctional]
    refine congrArg (endScalar k) ?_
    rw [catTrace_bendL'_comp_bendL]
    show catTrace ((traceDual b i ≫ (ρ_ X).inv) ≫ (ρ_ X).hom ≫ b l) = catTrace (b l ≫ _)
    rw [Category.assoc, Iso.inv_hom_id_assoc, catTrace_comp_comm]
  rw [kirbyLoop_eq _ (b.map E), MonoidalLinear.smul_whiskerRight, sum_whiskerRight,
    Linear.smul_comp, Preadditive.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hdual, Module.Basis.map_apply, hE, comp_whiskerRight, Category.assoc,
    ← bendL'_leftNestedCap (b i), tensorHom_def, Category.assoc]
  simp

end Modular

end Canon
