/-
The interchange of two squares side by side, one of them an identity square.
-/
import Canon.Lemmas.StatementNotions.Interchange
import Canon.Lemmas.StatementNotions.Tricategory.StackedSquares

/-!
# The interchange of squares

A square beside an identity square is, up to the interchange, that square stacked on a square of the
interchange.

## Main results

* `StatementNotions.interchange_square_right`, `StatementNotions.interchange_square_left`: an identity
  square on the right and on the left.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B]

/-- The interchange of two squares side by side, the right one an identity square. -/
theorem interchange_square_right {a₀ a₁ a₂ a₃ b₁ b₂ : B} {p : a₀ ⟶ a₁} {q : a₁ ⟶ a₂} {r : a₀ ⟶ a₃}
    {s : a₃ ⟶ a₂} {w w' : a₀ ⟶ a₂} (c : w ≅ p ≫ q) (c' : w' ≅ r ≫ s) (N : w ≅ w') {g : a₂ ⟶ b₂}
    {g' : a₁ ⟶ b₁} {q' : b₁ ⟶ b₂} {j : b₂ ⟶ b₂} {i : a₂ ⟶ a₂} {k : a₃ ⟶ a₃} (ej : j ≅ 𝟙 b₂)
    (ei : i ≅ 𝟙 a₂) (ek : k ≅ 𝟙 a₃) {v v' : a₂ ⟶ b₂} (d : v ≅ g ≫ j) (d' : v' ≅ i ≫ g) (T : v ⟶ v')
    (hT : T ≫ d'.hom ≫ ei.hom ▷ g ≫ (λ_ g).hom = d.hom ≫ g ◁ ej.hom ≫ (ρ_ g).hom)
    (S : q ≫ g ≅ g' ≫ q') (S' : s ≫ i ≅ k ≫ s)
    (hS : S'.hom ≫ ek.hom ▷ s ≫ (λ_ s).hom = s ◁ ei.hom ≫ (ρ_ s).hom) :
    (interchange c d S).hom ≫ (p ≫ g') ◁ (q' ◁ ej.hom ≫ (ρ_ q').hom) ≫
        (stackNat (c.symm ≪≫ N ≪≫ c') S.symm).hom =
      (N.hom ▷ v ≫ w' ◁ T) ≫ (interchange c' d' S').hom ≫
        (r ◁ ek.hom ≫ (ρ_ r).hom) ▷ (s ≫ g) := by
  simp only [interchange_hom, stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = c.hom ▷ v ≫ (p ≫ q) ◁ d.hom ⊗≫ p ◁ (S.hom ▷ j ≫ (g' ≫ q') ◁ ej.hom) ⊗≫ p ◁ S.inv ⊗≫
          (c.inv ≫ N.hom ≫ c'.hom) ▷ g ⊗≫ 𝟙 _ := by
        bicategory
    _ = c.hom ▷ v ≫ (p ≫ q) ◁ (d.hom ≫ g ◁ ej.hom ≫ (ρ_ g).hom) ⊗≫ p ◁ (S.hom ≫ S.inv) ⊗≫
          (c.inv ≫ N.hom ≫ c'.hom) ▷ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = c.hom ▷ v ≫ ((p ≫ q) ◁ (d.hom ≫ g ◁ ej.hom ≫ (ρ_ g).hom) ≫
          (c.inv ≫ N.hom ≫ c'.hom) ▷ g) ⊗≫ 𝟙 _ := by
        rw [S.hom_inv_id]
        bicategory
    _ = (c.hom ≫ c.inv) ▷ v ≫ (N.hom ▷ v ≫ c'.hom ▷ v ≫
          (r ≫ s) ◁ (d.hom ≫ g ◁ ej.hom ≫ (ρ_ g).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = N.hom ▷ v ≫ (c'.hom ▷ v ≫ (r ≫ s) ◁ T) ⊗≫ (r ≫ s) ◁ d'.hom ⊗≫
          r ◁ (s ◁ ei.hom ≫ (ρ_ s).hom) ▷ g ⊗≫ 𝟙 _ := by
        rw [c.hom_inv_id, ← hT]
        bicategory
    _ = _ := by
        rw [← hS, ← whisker_exchange]
        bicategory

/-- The interchange of two squares side by side, the left one an identity square. -/
theorem interchange_square_left {a₀ a₁ a₂ a₃ b₁ b₂ : B} {g : a₀ ⟶ a₁} {g' : a₃ ⟶ a₂} {i : a₁ ⟶ a₁}
    {j : b₁ ⟶ b₁} {k : a₀ ⟶ a₀} (ei : i ≅ 𝟙 a₁) (ej : j ≅ 𝟙 b₁) (ek : k ≅ 𝟙 a₀) {v v' : a₀ ⟶ a₁}
    (c : v ≅ g ≫ i) (c' : v' ≅ k ≫ g) (T : v ⟶ v')
    (hT : T ≫ c'.hom ≫ ek.hom ▷ g ≫ (λ_ g).hom = c.hom ≫ g ◁ ei.hom ≫ (ρ_ g).hom)
    {p : a₁ ⟶ b₁} {q : b₁ ⟶ b₂} {r : a₁ ⟶ a₂} {s : a₂ ⟶ b₂} {w w' : a₁ ⟶ b₂} (d : w ≅ p ≫ q)
    (d' : w' ≅ r ≫ s) (N : w ≅ w') {r' : a₀ ⟶ a₃} (S : i ≫ p ≅ p ≫ j) (S' : g ≫ r ≅ r' ≫ g')
    (hS : S.hom ≫ p ◁ ej.hom ≫ (ρ_ p).hom = ei.hom ▷ p ≫ (λ_ p).hom) :
    (interchange c d S).hom ≫ (g ≫ p) ◁ (ej.hom ▷ q ≫ (λ_ q).hom) ≫
        (stackNat S' (d.symm ≪≫ N ≪≫ d')).hom =
      (T ▷ w ≫ v' ◁ N.hom) ≫ (interchange c' d' S').hom ≫
        (ek.hom ▷ r' ≫ (λ_ r').hom) ▷ (g' ≫ s) := by
  simp only [interchange_hom, stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = c.hom ▷ w ≫ (g ≫ i) ◁ d.hom ⊗≫ g ◁ (S.hom ≫ p ◁ ej.hom ≫ (ρ_ p).hom) ▷ q ⊗≫
          g ◁ (d.inv ≫ N.hom ≫ d'.hom) ⊗≫ S'.hom ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = c.hom ▷ w ⊗≫ g ◁ (i ◁ d.hom ≫ ei.hom ▷ (p ≫ q)) ⊗≫ g ◁ (d.inv ≫ N.hom ≫ d'.hom) ⊗≫
          S'.hom ▷ s ⊗≫ 𝟙 _ := by
        rw [hS]
        bicategory
    _ = (c.hom ≫ g ◁ ei.hom ≫ (ρ_ g).hom) ▷ w ≫ g ◁ ((d.hom ≫ d.inv) ≫ N.hom ≫ d'.hom) ⊗≫
          S'.hom ▷ s ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = T ▷ w ≫ ((c'.hom ≫ ek.hom ▷ g ≫ (λ_ g).hom) ▷ w ≫ g ◁ (N.hom ≫ d'.hom)) ⊗≫
          S'.hom ▷ s ⊗≫ 𝟙 _ := by
        rw [← hT, d.hom_inv_id]
        bicategory
    _ = T ▷ w ≫ v' ◁ (N.hom ≫ d'.hom) ≫ c'.hom ▷ (r ≫ s) ⊗≫
          (ek.hom ▷ (g ≫ r) ≫ 𝟙 a₀ ◁ S'.hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = T ▷ w ≫ v' ◁ N.hom ≫ (v' ◁ d'.hom ≫ c'.hom ▷ (r ≫ s)) ⊗≫ k ◁ S'.hom ▷ s ⊗≫
          ek.hom ▷ (r' ≫ g' ≫ s) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ek.hom]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end StatementNotions
