import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The pairings given by the quantum traces

In a semisimple abelian rigid category whose unit is simple, `(a, u) ↦ rightQuantumTrace (a ≫ u)`
is a non-degenerate pairing between the morphisms `Xᘁᘁ ⟶ Z` and the morphisms `Z ⟶ X`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right trace does not change under the double dual. -/
theorem rightQuantumTrace_doubleDual {X : C} (b : (Xᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (X := (Xᘁ)ᘁ) ((bᘁ)ᘁ) = rightQuantumTrace b := by
  rw [rightQuantumTrace_rightAdjointMate (X := Xᘁ), leftQuantumTrace_rightAdjointMate]

section Additive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : C}

theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

theorem leftQuantumTrace_add (a b : X ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace (a + b) = leftQuantumTrace a + leftQuantumTrace b := by
  simp [leftQuantumTrace]

theorem leftQuantumTrace_smul (c : k) (a : X ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace (c • a) = c • leftQuantumTrace a := by
  simp [leftQuantumTrace]

theorem rightQuantumTrace_add (a b : (Xᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (a + b) = rightQuantumTrace a + rightQuantumTrace b := by
  simp [rightQuantumTrace]

theorem rightQuantumTrace_smul (c : k) (a : (Xᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (c • a) = c • rightQuantumTrace a := by
  simp [rightQuantumTrace]

end Additive

section Nondegenerate

variable [Abelian C] [MonoidalPreadditive C] [IsSemisimpleCategory C] [Simple (𝟙_ C)]

/-- A non-zero morphism pairs non-trivially under the right trace. -/
theorem exists_rightQuantumTrace_comp_ne_zero {Z X : C} {u : Z ⟶ X} (hu : u ≠ 0) :
    ∃ a : (Xᘁ)ᘁ ⟶ Z, rightQuantumTrace (a ≫ u) ≠ 0 := by
  have hp : (Xᘁ : C) ◁ u ≫ ε_ X Xᘁ ≠ 0 := fun h => hu <| by
    have hq : ∀ v : Z ⟶ X, (tensorLeftHomEquiv Z X (Xᘁ : C) (𝟙_ C)).symm (v ≫ (ρ_ X).inv) =
        (Xᘁ : C) ◁ v ≫ ε_ X Xᘁ := by
      intro v
      dsimp [tensorLeftHomEquiv]
      monoidal
    have h0 : (Xᘁ : C) ◁ (0 : Z ⟶ X) ≫ ε_ X Xᘁ = 0 := by
      simp
    have := (tensorLeftHomEquiv Z X (Xᘁ : C) (𝟙_ C)).symm.injective
      ((hq u).trans ((h.trans h0.symm).trans (hq 0).symm))
    simpa using this
  have := epi_of_nonzero_to_simple hp
  obtain ⟨s, hs⟩ := exists_section_of_simple ((Xᘁ : C) ◁ u ≫ ε_ X Xᘁ)
  let e := tensorLeftHomEquiv (𝟙_ C) (Xᘁ : C) ((Xᘁ)ᘁ : C) Z
  refine ⟨(ρ_ _).inv ≫ e.symm s, fun h => id_nonzero (𝟙_ C) ?_⟩
  have he : η_ Xᘁ (Xᘁ)ᘁ ≫ (Xᘁ : C) ◁ ((ρ_ _).inv ≫ e.symm s) = s := by
    conv_rhs => rw [← e.apply_symm_apply s]
    generalize e.symm s = f
    dsimp [e, tensorLeftHomEquiv]
    monoidal
  rw [rightQuantumTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% he, hs] at h
  exact h

/-- A non-zero morphism pairs non-trivially under the left trace. -/
theorem exists_leftQuantumTrace_comp_ne_zero {X Z : C} {v : X ⟶ Z}
    (hv : v ≠ 0) : ∃ a : Z ⟶ (Xᘁ)ᘁ, leftQuantumTrace (v ≫ a) ≠ 0 := by
  have hv' : vᘁ ≠ 0 := fun h => hv <| by
    rw [← untranspose_rightAdjointMate v, h]
    simp [untranspose]
  obtain ⟨a, ha⟩ := exists_rightQuantumTrace_comp_ne_zero hv'
  refine ⟨untranspose a, fun h => ha ?_⟩
  rw [← h, ← rightQuantumTrace_rightAdjointMate, comp_rightAdjointMate,
    rightAdjointMate_untranspose]

end Nondegenerate

end Canon
