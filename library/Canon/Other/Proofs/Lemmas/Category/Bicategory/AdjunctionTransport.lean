import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# 2-cells between a right and a left adjoint

Let `f` have a left adjoint `L` and `g` a right adjoint `G`, with `L ≫ g` and `G ≫ f` isomorphic to
identities. Then each of the two adjunctions gives a 2-cell `f ⟶ g`, and these two differ by an
automorphism of an identity.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f g : a ⟶ b} {L G : b ⟶ a}
  (adjL : L ⊣ f) (adjG : g ⊣ G) (w₁ : L ≫ g ≅ 𝟙 b) (w₂ : G ≫ f ≅ 𝟙 b)

/-- The 2-cell from a right adjoint `f` to `g` given by a section of `g` that is left adjoint
to `f`. -/
abbrev cellOfLeftAdjoint : f ⟶ g :=
  (ρ_ f).inv ≫ f ◁ w₁.inv ⊗≫ adjL.counit ▷ g ⊗≫ 𝟙 g

/-- The 2-cell to a left adjoint `g` given by a section of `f` that is right adjoint to `g`. -/
abbrev cellOfRightAdjoint : f ⟶ g :=
  (λ_ f).inv ≫ adjG.unit ▷ f ⊗≫ g ◁ w₂.hom ≫ (ρ_ g).hom

/-- The two cells differ by an automorphism of the identity. -/
theorem exists_cellOfRightAdjoint_eq : ∃ s : 𝟙 b ≅ 𝟙 b,
    cellOfRightAdjoint adjG w₂ =
      cellOfLeftAdjoint adjL w₁ ≫ (ρ_ g).inv ≫ g ◁ s.hom ≫ (ρ_ g).hom := by
  let φ := cellOfRightAdjoint adjG w₂
  let φ₀ := cellOfLeftAdjoint adjL w₁
  let χ (ψ : f ⟶ g) : 𝟙 b ⟶ 𝟙 b := w₂.inv ≫ G ◁ ψ ≫ adjG.counit
  let ψ₀ (ψ : f ⟶ g) : 𝟙 b ⟶ 𝟙 b := adjL.unit ≫ L ◁ ψ ≫ w₁.hom
  have hχ (ψ : f ⟶ g) : φ ⊗≫ g ◁ χ ψ ≫ (ρ_ g).hom = ψ := by
    calc _ = 𝟙 _ ⊗≫ adjG.unit ▷ f ⊗≫ g ◁ (w₂.hom ≫ w₂.inv) ⊗≫ g ◁ (G ◁ ψ) ⊗≫
          g ◁ adjG.counit ⊗≫ 𝟙 _ := by simp only [φ, χ]; bicategory
      _ = 𝟙 _ ⊗≫ (adjG.unit ▷ f ≫ (g ≫ G) ◁ ψ) ⊗≫ g ◁ adjG.counit ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = ψ ⊗≫ leftZigzag adjG.unit adjG.counit ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
      _ = ψ := by rw [adjG.left_triangle]; bicategory
  have hψ (ψ : f ⟶ g) : φ₀ ⊗≫ g ◁ ψ₀ ψ ≫ (ρ_ g).hom = ψ := by
    calc _ = 𝟙 _ ⊗≫ f ◁ w₁.inv ⊗≫ (adjL.counit ▷ g ▷ 𝟙 b ≫ (𝟙 a ≫ g) ◁ ψ₀ ψ) ⊗≫ 𝟙 _ := by
          simp only [φ₀]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ (w₁.inv ▷ 𝟙 b ≫ (L ≫ g) ◁ ψ₀ ψ) ⊗≫ adjL.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ adjL.unit ⊗≫ f ◁ L ◁ ψ ⊗≫ f ◁ (w₁.hom ≫ w₁.inv) ⊗≫
            adjL.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [ψ₀]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ adjL.unit ⊗≫ ((f ≫ L) ◁ ψ ≫ adjL.counit ▷ g) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adjL.unit adjL.counit ⊗≫ ψ := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = ψ := by rw [adjL.right_triangle]; bicategory
  have cχ (ψ : f ⟶ g) (x : 𝟙 b ⟶ 𝟙 b) : χ (ψ ⊗≫ g ◁ x ≫ (ρ_ g).hom) = χ ψ ≫ x := by
    calc _ = 𝟙 _ ⊗≫ w₂.inv ⊗≫ G ◁ ψ ⊗≫ ((G ≫ g) ◁ x ≫ adjG.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          simp only [χ]; bicategory
      _ = _ := by rw [whisker_exchange]; simp only [χ]; bicategory
  have cψ (ψ : f ⟶ g) (x : 𝟙 b ⟶ 𝟙 b) : ψ₀ (ψ ⊗≫ g ◁ x ≫ (ρ_ g).hom) = ψ₀ ψ ≫ x := by
    calc _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ L ◁ ψ ⊗≫ ((L ≫ g) ◁ x ≫ w₁.hom ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          simp only [ψ₀]; bicategory
      _ = _ := by rw [whisker_exchange]; simp only [ψ₀]; bicategory
  have χφ : χ φ = 𝟙 _ := by
    calc _ = w₂.inv ⊗≫ rightZigzag adjG.unit adjG.counit ▷ f ⊗≫ w₂.hom := by
          simp only [χ, φ]
          calc _ = 𝟙 _ ⊗≫ w₂.inv ⊗≫ G ◁ adjG.unit ▷ f ⊗≫
                ((G ≫ g) ◁ w₂.hom ≫ adjG.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by bicategory
            _ = _ := by rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = w₂.inv ≫ w₂.hom := by rw [adjG.right_triangle]; bicategory
      _ = _ := w₂.inv_hom_id
  have ψφ : ψ₀ φ₀ = 𝟙 _ := by
    calc _ = w₁.inv ⊗≫ leftZigzag adjL.unit adjL.counit ▷ g ⊗≫ w₁.hom := by
          simp only [ψ₀, φ₀]
          calc _ = 𝟙 _ ⊗≫ (adjL.unit ▷ 𝟙 b ≫ (L ≫ f) ◁ w₁.inv) ⊗≫
                L ◁ adjL.counit ▷ g ⊗≫ w₁.hom := by bicategory
            _ = _ := by rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
      _ = w₁.inv ≫ w₁.hom := by rw [adjL.left_triangle]; bicategory
      _ = _ := w₁.inv_hom_id
  refine ⟨⟨ψ₀ φ, χ φ₀, ?_, ?_⟩, (hψ φ).symm.trans (by simp only [φ₀]; bicategory)⟩
  · rw [← cψ φ (χ φ₀), hχ, ψφ]
  · rw [← cχ φ₀ (ψ₀ φ), hψ, χφ]

end Canon
