import Canon.Other.Proofs.Category.CoendAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Coend algebras: uniqueness, and the unit as a coend

Maps out of a coend are fixed on its components, so two coend algebras are isomorphic as algebras by
exactly one isomorphism compatible with the components. The evaluations always form a family of the
kind whose universal member is the coend; if they are universal the unit object is the coend
algebra.
-/

open CategoryTheory MonoidalCategory ExactPairing MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The family followed by a map out of its target. -/
@[simps pt]
def CoendCowedge.map (c : CoendCowedge C) {X : C} (f : c.pt ⟶ X) : CoendCowedge C where
  pt := X
  ι V := c.ι V ≫ f
  dinatural g := by rw [← Category.assoc, c.dinatural g, Category.assoc]

/-- Maps out of a universal target are fixed on the components. -/
theorem CoendCowedge.IsUniversal.hom_ext {c : CoendCowedge C} (hc : c.IsUniversal) {X : C}
    {f g : c.pt ⟶ X} (h : ∀ (V : C) [HasRightDual V], c.ι V ≫ f = c.ι V ≫ g) : f = g :=
  (hc (c.map g)).unique (fun V _ => h V) fun _ _ => rfl

variable (C) in
/-- The evaluations form a family on the pairs. -/
@[simps pt]
def CoendCowedge.evaluations : CoendCowedge C where
  pt := 𝟙_ C
  ι V := ε_ V (Vᘁ : C)
  dinatural f := (rightAdjointMate_comp_evaluation f).symm

/-- If maps out of every pair are fixed by their composites with the maps from the unit to the
object, the evaluations are universal. -/
theorem CoendCowedge.evaluations_isUniversal
    (hgen : ∀ (V : C) [HasRightDual V] {Z : C} (g h : (Vᘁ : C) ⊗ V ⟶ Z),
      (∀ f : 𝟙_ C ⟶ V, (Vᘁ : C) ◁ f ≫ g = (Vᘁ : C) ◁ f ≫ h) → g = h) :
    (CoendCowedge.evaluations C).IsUniversal := fun d => by
  have h₁ : ε_ (𝟙_ C) (𝟙_ C)ᘁ = (ρ_ (𝟙_ C)).hom := rfl
  refine ⟨(ρ_ (𝟙_ C)).inv ≫ d.ι (𝟙_ C), fun V _ => hgen V _ _ fun f => ?_, fun φ hφ => ?_⟩
  · show (Vᘁ : C) ◁ f ≫ ε_ V (Vᘁ : C) ≫ (ρ_ (𝟙_ C)).inv ≫ d.ι (𝟙_ C) = _
    rw [← rightAdjointMate_comp_evaluation_assoc f, h₁, Iso.hom_inv_id_assoc, d.dinatural f]
  · rw [← hφ (𝟙_ C)]
    exact (Iso.inv_hom_id_assoc _ _).symm

variable [BraidedCategory C]

/-- The product component followed by the evaluation of the tensor product is the product of the
evaluations. -/
theorem coendMulComponent_evaluation (V W : C) [HasRightDual V] [HasRightDual W] :
    coendMulComponent V W ≫
        @evaluation C _ _ (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) ExactPairing.tensor =
      (ε_ V (Vᘁ : C) ⊗ₘ ε_ W (Wᘁ : C)) ≫ (λ_ (𝟙_ C)).hom := by
  rw [ExactPairing.tensor_evaluation, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ ((Vᘁ : C) ⊗ V) (Wᘁ : C)).hom ≫ (Wᘁ : C) ◁ ε_ V (Vᘁ : C)) ▷ W ⊗≫
        ε_ W (Wᘁ : C) := by
      simp [coendMulComponent]; monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
      monoidal

variable (C) in
/-- When the evaluations are universal the unit object is the coend algebra. -/
@[simps toCoendCowedge monObj]
def unitCoendAlgebra (h : (CoendCowedge.evaluations C).IsUniversal) : CoendAlgebra C where
  toCoendCowedge := CoendCowedge.evaluations C
  isUniversal := h
  tensor_hom_ext f g hfg := by
    have h₁ : ε_ (𝟙_ C) (𝟙_ C)ᘁ = (ρ_ (𝟙_ C)).hom := rfl
    have := hfg (𝟙_ C) (𝟙_ C)
    simp only [CoendCowedge.evaluations, h₁] at this
    exact (cancel_epi ((ρ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom)).1 this
  monObj := (Mon.trivial C).mon
  mul_ι V W _ _ := (coendMulComponent_evaluation V W).symm
  one_ι := by
    show 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
    rw [← unitors_equal, Iso.inv_hom_id]

namespace CoendAlgebra

variable (F G : CoendAlgebra C)

/-- The comparison of two coend algebras. -/
def comparison : F.pt ⟶ G.pt :=
  (F.isUniversal G.toCoendCowedge).choose

theorem ι_comparison (V : C) [HasRightDual V] : F.ι V ≫ comparison F G = G.ι V :=
  (F.isUniversal G.toCoendCowedge).choose_spec.1 V

theorem comparison_comp : comparison F G ≫ comparison G F = 𝟙 F.pt :=
  F.isUniversal.hom_ext fun V _ => by
    rw [← Category.assoc, ι_comparison, ι_comparison, Category.comp_id]

/-- Two coend algebras are isomorphic as algebras. -/
def monIso : F.toMon ≅ G.toMon where
  hom :=
    { hom := comparison F G
      isMonHom_hom := letI := F.monObj; letI := G.monObj
        { one_hom := by
            show F.monObj.one ≫ comparison F G = G.monObj.one
            rw [F.one_ι, G.one_ι, Category.assoc, ι_comparison]
          mul_hom := by
            refine F.tensor_hom_ext _ _ fun V W _ _ => ?_
            show (F.ι V ⊗ₘ F.ι W) ≫ F.monObj.mul ≫ comparison F G =
              (F.ι V ⊗ₘ F.ι W) ≫ (comparison F G ⊗ₘ comparison F G) ≫ G.monObj.mul
            rw [← Category.assoc, F.mul_ι, tensorHom_comp_tensorHom_assoc, ι_comparison,
              ι_comparison, G.mul_ι]
            exact (Category.assoc _ _ _).trans (congrArg (coendMulComponent V W ≫ ·)
              (@ι_comparison C _ _ _ F G (V ⊗ W) hasRightDualTensor)) } }
  inv :=
    { hom := comparison G F
      isMonHom_hom := letI := F.monObj; letI := G.monObj
        { one_hom := by
            show G.monObj.one ≫ comparison G F = F.monObj.one
            rw [F.one_ι, G.one_ι, Category.assoc, ι_comparison]
          mul_hom := by
            refine G.tensor_hom_ext _ _ fun V W _ _ => ?_
            show (G.ι V ⊗ₘ G.ι W) ≫ G.monObj.mul ≫ comparison G F =
              (G.ι V ⊗ₘ G.ι W) ≫ (comparison G F ⊗ₘ comparison G F) ≫ F.monObj.mul
            rw [← Category.assoc, G.mul_ι, tensorHom_comp_tensorHom_assoc, ι_comparison,
              ι_comparison, F.mul_ι]
            exact (Category.assoc _ _ _).trans (congrArg (coendMulComponent V W ≫ ·)
              (@ι_comparison C _ _ _ G F (V ⊗ W) hasRightDualTensor)) } }
  hom_inv_id := Mon.Hom.ext (comparison_comp F G)
  inv_hom_id := Mon.Hom.ext (comparison_comp G F)

end CoendAlgebra

end Canon

end
