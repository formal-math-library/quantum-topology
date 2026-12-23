import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualPairing
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Coends tensored with an object

When tensoring with an object is a left adjoint it carries a universal family on the pairs to a
universal one: maps out of `X ⊗ pt`, and in a braided category out of `pt ⊗ X`, are given by
families on the components which identify a map with its mate.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.CoendCowedge

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {c : CoendCowedge C}

/-- A map adjoint to `f` under the evaluations is identified with it. -/
theorem dinatural_of_comp_evaluation (c : CoendCowedge C) {V W : C} [HasRightDual V]
    [HasRightDual W] (f : V ⟶ W) (h : (Wᘁ : C) ⟶ (Vᘁ : C))
    (he : h ▷ V ≫ ε_ V (Vᘁ : C) = (Wᘁ : C) ◁ f ≫ ε_ W (Wᘁ : C)) :
    (Wᘁ : C) ◁ f ≫ c.ι W = h ▷ V ≫ c.ι V := by
  have : h = fᘁ := hom_rightDual_ext (he.trans (rightAdjointMate_comp_evaluation f).symm)
  rw [this, c.dinatural]

/-- Maps out of `X ⊗ pt` are fixed on the components. -/
theorem IsUniversal.whiskerLeft_hom_ext (hc : c.IsUniversal) (X : C)
    [(tensorLeft X).IsLeftAdjoint] {Y : C} {f g : X ⊗ c.pt ⟶ Y}
    (h : ∀ (V : C) [HasRightDual V], X ◁ c.ι V ≫ f = X ◁ c.ι V ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft X)
  refine (adj.homEquiv _ _).injective (hc.hom_ext fun V _ => ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg _ (h V)

/-- A family on the components, tensored with `X`, which identifies a map with its mate gives a map
out of `X ⊗ pt`. -/
theorem IsUniversal.exists_desc_whiskerLeft (hc : c.IsUniversal) (X : C)
    [(tensorLeft X).IsLeftAdjoint] {Y : C}
    (g : ∀ (V : C) [HasRightDual V], X ⊗ ((Vᘁ : C) ⊗ V) ⟶ Y)
    (hg : ∀ {V W : C} [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      X ◁ ((Wᘁ : C) ◁ f) ≫ g W = X ◁ (fᘁ ▷ V) ≫ g V) :
    ∃ φ : X ⊗ c.pt ⟶ Y, ∀ (V : C) [HasRightDual V], X ◁ c.ι V ≫ φ = g V := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft X)
  let d : CoendCowedge C :=
    { pt := (tensorLeft X).rightAdjoint.obj Y
      ι := fun V _ => adj.homEquiv _ _ (g V)
      dinatural := fun {V W} _ _ f => by
        rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
        exact congrArg _ (hg f) }
  obtain ⟨φ, hφ, -⟩ := hc d
  refine ⟨(adj.homEquiv _ _).symm φ, fun V _ => (adj.homEquiv _ _).injective ?_⟩
  refine (adj.homEquiv_naturality_left (c.ι V) _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact hφ V

variable [BraidedCategory C]

/-- Maps out of `pt ⊗ X` are fixed on the components. -/
theorem IsUniversal.whiskerRight_hom_ext (hc : c.IsUniversal) (X : C)
    [(tensorLeft X).IsLeftAdjoint] {Y : C} {f g : c.pt ⊗ X ⟶ Y}
    (h : ∀ (V : C) [HasRightDual V], c.ι V ▷ X ≫ f = c.ι V ▷ X ≫ g) : f = g := by
  rw [← cancel_epi (β_ X c.pt).hom]
  refine hc.whiskerLeft_hom_ext X fun V _ => ?_
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, h]

/-- A family on the components, tensored with `X` on the right, which identifies a map with its
mate gives a map out of `pt ⊗ X`. -/
theorem IsUniversal.exists_desc_whiskerRight (hc : c.IsUniversal) (X : C)
    [(tensorLeft X).IsLeftAdjoint] {Y : C}
    (g : ∀ (V : C) [HasRightDual V], ((Vᘁ : C) ⊗ V) ⊗ X ⟶ Y)
    (hg : ∀ {V W : C} [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      ((Wᘁ : C) ◁ f) ▷ X ≫ g W = (fᘁ ▷ V) ▷ X ≫ g V) :
    ∃ φ : c.pt ⊗ X ⟶ Y, ∀ (V : C) [HasRightDual V], c.ι V ▷ X ≫ φ = g V := by
  obtain ⟨φ, hφ⟩ := hc.exists_desc_whiskerLeft X (fun V _ => (β_ X _).hom ≫ g V)
    fun f => by
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hg f]
  refine ⟨(β_ X c.pt).inv ≫ φ, fun V _ => ?_⟩
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, hφ V, Iso.inv_hom_id_assoc]

end Canon.CoendCowedge

end
