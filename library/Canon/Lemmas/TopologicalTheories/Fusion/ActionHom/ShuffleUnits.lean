/-
Units transported along a pentagon and its conjugate.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Units along a pentagon and its conjugate

A cell between two composites of left adjoints and its conjugate carry one composite unit to the
other. A mate of the cell, whiskered by a unit, is then the conjugate between units.

* `FarTopology.Fusion.core_unit_conjugate`: the units correspond.
* `FarTopology.Fusion.core_mate_unit`: the mate.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cell and its conjugate carry the unit of the first composite to that of the second. -/
theorem core_unit_conjugate {o p : B} {Q A : p ⟶ o} {R E : o ⟶ p} (π : Q ≅ A)
    (ηQ : 𝟙 p ⟶ Q ≫ R) (εQ : R ≫ Q ⟶ 𝟙 o) (u : 𝟙 p ⟶ A ≫ E)
    (hQ : ηQ ▷ Q ⊗≫ Q ◁ εQ = (λ_ Q).hom ≫ (ρ_ Q).inv) (c : R ⟶ E)
    (hc : c = 𝟙 R ⊗≫ R ◁ u ⊗≫ (R ◁ π.inv ≫ εQ) ▷ E ⊗≫ 𝟙 E) :
    ηQ ≫ π.hom ▷ R ≫ A ◁ c = u := by
  subst hc
  calc
    _ = 𝟙 _ ⊗≫ ((ηQ ≫ π.hom ▷ R) ▷ 𝟙 p ≫ (A ≫ R) ◁ u) ⊗≫ A ◁ (R ◁ π.inv ≫ εQ) ▷ E ⊗≫
          𝟙 (A ≫ E) := by bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ ηQ ▷ (A ≫ E) ⊗≫ (π.hom ▷ (R ≫ A) ≫ A ◁ R ◁ π.inv) ▷ E ⊗≫
          A ◁ εQ ▷ E ⊗≫ 𝟙 (A ≫ E) := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ ηQ ▷ (A ≫ E) ⊗≫ ((Q ◁ R ◁ π.inv) ⊗≫ (π.hom ▷ (R ≫ Q) ≫
          A ◁ εQ)) ▷ E ⊗≫ 𝟙 (A ≫ E) := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ (ηQ ▷ A ≫ (Q ≫ R) ◁ π.inv) ▷ E ⊗≫ Q ◁ εQ ▷ E ⊗≫ π.hom ▷ E ⊗≫
          𝟙 (A ≫ E) := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ π.inv ▷ E ⊗≫ (ηQ ▷ Q ⊗≫ Q ◁ εQ) ▷ E ⊗≫ π.hom ▷ E ⊗≫ 𝟙 (A ≫ E) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ (π.inv ≫ π.hom) ▷ E ⊗≫ 𝟙 (A ≫ E) := by rw [hQ]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A mate of a cell after a unit is the conjugate between units. -/
theorem core_mate_unit {o s q p m : B} {Q₁ : p ⟶ q} {Q₂ : q ⟶ s} {Q₃ : s ⟶ o} {P : o ⟶ s}
    {r : s ⟶ q} {qq : q ⟶ p} {a₁ : p ⟶ m} {a₂ : m ⟶ o} {E : o ⟶ m} {i₁ : m ⟶ p}
    (π : Q₁ ≫ Q₂ ≫ Q₃ ≅ a₁ ≫ a₂) (u₁ : 𝟙 p ⟶ a₁ ≫ i₁) (u₂ : 𝟙 m ⟶ a₂ ≫ E)
    (ηR : 𝟙 p ⟶ Q₁ ≫ qq) (εR : qq ≫ Q₁ ⟶ 𝟙 q) (ηM : 𝟙 q ⟶ Q₂ ≫ r) (ηL : 𝟙 s ⟶ Q₃ ≫ P)
    (hR : qq ◁ ηR ⊗≫ εR ▷ qq = (ρ_ qq).hom ≫ (λ_ qq).inv)
    (c : (P ≫ r) ≫ qq ⟶ E ≫ i₁)
    (hc : (ηR ⊗≫ Q₁ ◁ (ηM ⊗≫ Q₂ ◁ ηL ▷ r ⊗≫ 𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫
        𝟙 ((Q₁ ≫ Q₂ ≫ Q₃) ≫ (P ≫ r) ≫ qq)) ≫ π.hom ▷ ((P ≫ r) ≫ qq) ≫ (a₁ ≫ a₂) ◁ c =
      u₁ ⊗≫ a₁ ◁ u₂ ▷ i₁ ⊗≫ 𝟙 ((a₁ ≫ a₂) ≫ E ≫ i₁)) :
    𝟙 qq ⊗≫ qq ◁ u₁ ⊗≫ (𝟙 (qq ≫ a₁) ⊗≫ (qq ≫ a₁) ◁ u₂ ⊗≫ (qq ◁ π.inv) ▷ E ⊗≫
        εR ▷ (Q₂ ≫ Q₃ ≫ E) ⊗≫ 𝟙 (Q₂ ≫ Q₃ ≫ E)) ▷ i₁ ⊗≫ 𝟙 (Q₂ ≫ Q₃ ≫ E ≫ i₁) =
      𝟙 qq ⊗≫ ηM ▷ qq ⊗≫ Q₂ ◁ ηL ▷ (r ≫ qq) ⊗≫ (Q₂ ≫ Q₃) ◁ c ⊗≫
        𝟙 (Q₂ ≫ Q₃ ≫ E ≫ i₁) := by
  calc
    _ = 𝟙 qq ⊗≫ qq ◁ ((u₁ ⊗≫ a₁ ◁ u₂ ▷ i₁ ⊗≫ 𝟙 ((a₁ ≫ a₂) ≫ E ≫ i₁)) ≫
          π.inv ▷ (E ≫ i₁)) ⊗≫ εR ▷ (Q₂ ≫ Q₃ ≫ E ≫ i₁) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 qq ⊗≫ qq ◁ ((ηR ⊗≫ Q₁ ◁ (ηM ⊗≫ Q₂ ◁ ηL ▷ r ⊗≫ 𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫
          𝟙 ((Q₁ ≫ Q₂ ≫ Q₃) ≫ (P ≫ r) ≫ qq)) ≫ π.hom ▷ ((P ≫ r) ≫ qq) ≫
          ((a₁ ≫ a₂) ◁ c ≫ π.inv ▷ (E ≫ i₁))) ⊗≫ εR ▷ (Q₂ ≫ Q₃ ≫ E ≫ i₁) ⊗≫ 𝟙 _ := by
      rw [← hc]; bicategory
    _ = 𝟙 qq ⊗≫ qq ◁ ((ηR ⊗≫ Q₁ ◁ (ηM ⊗≫ Q₂ ◁ ηL ▷ r ⊗≫ 𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫
          𝟙 ((Q₁ ≫ Q₂ ≫ Q₃) ≫ (P ≫ r) ≫ qq)) ≫ (π.hom ≫ π.inv) ▷ ((P ≫ r) ≫ qq) ≫
          (Q₁ ≫ Q₂ ≫ Q₃) ◁ c) ⊗≫ εR ▷ (Q₂ ≫ Q₃ ≫ E ≫ i₁) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 qq ⊗≫ qq ◁ ηR ⊗≫ ((qq ≫ Q₁) ◁ ((ηM ⊗≫ Q₂ ◁ ηL ▷ r ⊗≫
          𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫ (Q₂ ≫ Q₃) ◁ c ⊗≫ 𝟙 (Q₂ ≫ Q₃ ≫ E ≫ i₁)) ≫
          εR ▷ (Q₂ ≫ Q₃ ≫ E ≫ i₁)) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 qq ⊗≫ (qq ◁ ηR ⊗≫ εR ▷ qq) ⊗≫ (ηM ⊗≫ Q₂ ◁ ηL ▷ r ⊗≫
          𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫ (Q₂ ≫ Q₃) ◁ c ⊗≫ 𝟙 (Q₂ ≫ Q₃ ≫ E ≫ i₁) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hR]; bicategory

end FarTopology.Fusion
