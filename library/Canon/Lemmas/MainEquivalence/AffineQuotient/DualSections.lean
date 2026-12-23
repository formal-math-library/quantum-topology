import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Sections of objects with duals

Sections of an object with a dual are maps from the dual to the unit.  Let `P` be a monoidal
functor.  If one map from the value of `P` at a dual to the unit factors through another one, the
mate carries the one section to the other.

## Main results

* `CategoryTheory.sectionEquiv`: sections are maps from the dual to the unit.
* `CategoryTheory.Functor.Monoidal.exists_sectionEquiv_map_comp`: maps of duals.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Sections of an object with a dual are maps from the dual to the unit. -/
def sectionEquiv (E E' : D) [ExactPairing E E'] : (E' ⟶ 𝟙_ D) ≃ (𝟙_ D ⟶ E) :=
  (ρ_ E').homFromEquiv.symm.trans ((tensorLeftHomEquiv _ E E' _).trans (ρ_ E).homToEquiv)

theorem sectionEquiv_apply {E E' : D} [ExactPairing E E'] (f : E' ⟶ 𝟙_ D) :
    sectionEquiv E E' f = η_ E E' ≫ E ◁ f ≫ (ρ_ E).hom := by
  simp [sectionEquiv, tensorLeftHomEquiv, unitors_inv_equal]

theorem sectionEquiv_ne_zero [Preadditive D] [MonoidalPreadditive D] {E E' : D} [ExactPairing E E']
    {f : E' ⟶ 𝟙_ D} : sectionEquiv E E' f ≠ 0 ↔ f ≠ 0 := by
  have h : sectionEquiv E E' 0 = 0 := by simp [sectionEquiv_apply]
  rw [ne_eq, ← h, (sectionEquiv E E').injective.eq_iff]

/-- **Maps of duals and sections.** -/
theorem Functor.Monoidal.exists_sectionEquiv_map_comp (P : C ⥤ D) [P.Monoidal] {O O' E E' : C}
    [ExactPairing O O'] [ExactPairing E E'] (θ : E' ⟶ O') :
    let _ := mapExactPairing P O O'
    let _ := mapExactPairing P E E'
    ∃ i : O ⟶ E, ∀ f : P.obj O' ⟶ 𝟙_ D, sectionEquiv (P.obj E) (P.obj E') (P.map θ ≫ f) =
      sectionEquiv (P.obj O) (P.obj O') f ≫ P.map i := by
  intro _ _
  let _ : HasLeftDual O' := ⟨O⟩
  let _ : HasLeftDual E' := ⟨E⟩
  let i : O ⟶ E := ᘁθ
  have h : η_ O O' ≫ i ▷ O' = η_ E E' ≫ E ◁ θ := coevaluation_comp_leftAdjointMate θ
  have h' : η_ (P.obj O) (P.obj O') ≫ P.map i ▷ P.obj O' =
      η_ (P.obj E) (P.obj E') ≫ P.obj E ◁ P.map θ := by
    change (ε P ≫ P.map (η_ O O') ≫ δ P O O') ≫ _ = (ε P ≫ P.map (η_ E E') ≫ δ P E E') ≫ _
    simp only [Category.assoc, δ_natural_left, δ_natural_right, ← P.map_comp_assoc, h]
  refine ⟨i, fun f => ?_⟩
  simp only [sectionEquiv_apply, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← reassoc_of% h', ← whisker_exchange_assoc]
  simp

end CategoryTheory
