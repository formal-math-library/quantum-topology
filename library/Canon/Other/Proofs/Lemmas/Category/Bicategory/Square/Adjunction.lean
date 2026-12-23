import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Squares between adjunctions

A square between two left adjoints and one between their right adjoints commute with the units
exactly when they commute with the counits, and exactly when the second is the mate of the first.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {C : Type u} [Bicategory.{w, v} C] {a b a' b' : C} {l : a ⟶ b} {r : b ⟶ a}
  {l' : a' ⟶ b'} {r' : b' ⟶ a'} {f : a ⟶ a'} {g : b ⟶ b'} (adjL : l ⊣ r) (adjR : l' ⊣ r')
  (s : BicatSquare l l' f g) (t : BicatSquare r r' g f)

/-- If the units make pasted squares compatible with an identity square, the square on the right
adjoints is the mate of the square on the left adjoints. -/
theorem inv_eq_mateEquiv
    (h : f ◁ adjR.unit ≫ (BicatSquare.paste s t).hom =
      (BicatSquare.id f).hom ≫ adjL.unit ▷ f) :
    t.inv = mateEquiv adjL adjR s.hom := by
  rw [mateEquiv_apply']
  symm
  calc
    _ = 𝟙 _ ⊗≫ r ◁ f ◁ adjR.unit ⊗≫ r ◁ s.hom ▷ r' ⊗≫ r ◁ l ◁ (t.hom ≫ t.inv) ⊗≫
          adjL.counit ▷ (g ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ (f ◁ adjR.unit ≫ (BicatSquare.paste s t).hom) ⊗≫
          ((r ≫ l) ◁ t.inv ≫ adjL.counit ▷ (g ≫ r')) ⊗≫ 𝟙 _ := by
      dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adjL.unit adjL.counit ▷ f ⊗≫ t.inv ⊗≫ 𝟙 _ := by
      rw [h, whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adjL.right_triangle]; bicategory

/-- If the counits make pasted squares compatible with an identity square, the square on the right
adjoints is the mate of the square on the left adjoints. -/
theorem inv_eq_mateEquiv_of_counit
    (h : g ◁ adjR.counit ≫ (BicatSquare.id g).hom =
      (BicatSquare.paste t s).hom ≫ adjL.counit ▷ g) :
    t.inv = mateEquiv adjL adjR s.hom := by
  rw [mateEquiv_apply']
  symm
  calc
    _ = 𝟙 _ ⊗≫ r ◁ f ◁ adjR.unit ⊗≫ (t.inv ≫ t.hom) ▷ (l' ≫ r') ⊗≫ r ◁ s.hom ▷ r' ⊗≫
          adjL.counit ▷ (g ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((r ≫ f) ◁ adjR.unit ≫ t.inv ▷ (l' ≫ r')) ⊗≫
          ((BicatSquare.paste t s).hom ≫ adjL.counit ▷ g) ▷ r' ⊗≫ 𝟙 _ := by
      dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ t.inv ⊗≫ g ◁ rightZigzag adjR.unit adjR.counit ⊗≫ 𝟙 _ := by
      rw [← h, whisker_exchange]; dsimp [rightZigzag, whiskerLeftIso, whiskerRightIso]; bicategory
    _ = _ := by rw [adjR.right_triangle]; bicategory

variable {adjL adjR s t}

/-- A square and its mate commute with the units. -/
theorem unit_of_mateEquiv (h : t.inv = mateEquiv adjL adjR s.hom) :
    f ◁ adjR.unit ≫ (BicatSquare.paste s t).hom =
      (BicatSquare.id f).hom ≫ adjL.unit ▷ f := by
  rw [mateEquiv_apply'] at h
  symm
  calc
    _ = 𝟙 _ ⊗≫ adjL.unit ▷ f ⊗≫ l ◁ (t.inv ≫ t.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; dsimp; bicategory
    _ = 𝟙 _ ⊗≫ (adjL.unit ▷ (f ≫ 𝟙 a') ≫ (l ≫ r) ◁ (f ◁ adjR.unit)) ⊗≫ l ◁ r ◁ s.hom ▷ r' ⊗≫
          l ◁ adjL.counit ▷ (g ≫ r') ⊗≫ l ◁ t.hom ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ adjR.unit ⊗≫ (adjL.unit ▷ ((f ≫ l') ≫ r') ≫ (l ≫ r) ◁ (s.hom ▷ r')) ⊗≫
          l ◁ adjL.counit ▷ (g ≫ r') ⊗≫ l ◁ t.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ adjR.unit ⊗≫ s.hom ▷ r' ⊗≫
          leftZigzag adjL.unit adjL.counit ▷ (g ≫ r') ⊗≫ l ◁ t.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = _ := by rw [adjL.left_triangle]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A square and its mate commute with the counits. -/
theorem counit_of_mateEquiv (h : t.inv = mateEquiv adjL adjR s.hom) :
    g ◁ adjR.counit ≫ (BicatSquare.id g).hom =
      (BicatSquare.paste t s).hom ≫ adjL.counit ▷ g := by
  rw [mateEquiv_apply'] at h
  calc
    _ = 𝟙 _ ⊗≫ (t.hom ≫ t.inv) ▷ l' ⊗≫ g ◁ adjR.counit ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; dsimp; bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ l' ⊗≫ r ◁ f ◁ adjR.unit ▷ l' ⊗≫ r ◁ s.hom ▷ (r' ≫ l') ⊗≫
          (adjL.counit ▷ (g ≫ r' ≫ l') ≫ 𝟙 b ◁ g ◁ adjR.counit) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ l' ⊗≫ r ◁ f ◁ adjR.unit ▷ l' ⊗≫
          r ◁ (s.hom ▷ (r' ≫ l') ≫ (l ≫ g) ◁ adjR.counit) ⊗≫ adjL.counit ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ l' ⊗≫ r ◁ f ◁ leftZigzag adjR.unit adjR.counit ⊗≫ r ◁ s.hom ⊗≫
          adjL.counit ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = _ := by rw [adjR.left_triangle]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

end Canon.BicatSquare
