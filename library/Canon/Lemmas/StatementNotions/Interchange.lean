/-
Laws of the interchange of two composites along a square in a bicategory.
-/
import Canon.StatementNotions.Interchange
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Laws of the interchange

The interchange of two composites along a square is natural, has units and is associative. These
are the laws of a pseudofunctor in two variables.

## Main results

* `StatementNotions.interchange_naturality_left`, `StatementNotions.interchange_naturality_right`.
* `StatementNotions.interchange_leftUnitor`, `StatementNotions.interchange_rightUnitor`.
* `StatementNotions.interchange_associator`.
* `StatementNotions.interchange_id_left`, `StatementNotions.interchange_id_right`: units on one side.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B]

/-- The interchange as a composite of 2-morphisms. -/
theorem interchange_hom {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂}
    {r : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v : x₂ ⟶ z} {t : x₁ ⟶ y₁} {u : y₁ ⟶ y₂} (c : w ≅ p ≫ q)
    (d : v ≅ r ≫ s) (S : q ≫ r ≅ t ≫ u) :
    (interchange c d S).hom = c.hom ▷ v ≫ (p ≫ q) ◁ d.hom ≫ (α_ p q (r ≫ s)).hom ≫
      p ◁ ((α_ q r s).inv ≫ S.hom ▷ s ≫ (α_ t u s).hom) ≫ (α_ p t (u ≫ s)).inv :=
  rfl

/-- The interchange is natural in the second members of both composites. -/
theorem interchange_naturality_left {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q q' : x₁ ⟶ x₂}
    {w w' : x₀ ⟶ x₂} {r : x₂ ⟶ y₂} {s s' : y₂ ⟶ z} {v v' : x₂ ⟶ z} {r' : x₁ ⟶ y₁} {t t' : y₁ ⟶ y₂}
    (A : w ⟶ w') (c : w ≅ p ≫ q) (c' : w' ≅ p ≫ q') (φ : q ⟶ q')
    (hA : A ≫ c'.hom = c.hom ≫ p ◁ φ) (E : v ⟶ v') (d : v ≅ r ≫ s) (d' : v' ≅ r ≫ s') (ψ : s ⟶ s')
    (hE : E ≫ d'.hom = d.hom ≫ r ◁ ψ) (S : q ≫ r ≅ r' ≫ t) (S' : q' ≫ r ≅ r' ≫ t') (φ' : t ⟶ t')
    (hS : φ ▷ r ≫ S'.hom = S.hom ≫ r' ◁ φ') :
    (A ▷ v ≫ w' ◁ E) ≫ (interchange c' d' S').hom =
      (interchange c d S).hom ≫ (p ≫ r') ◁ (φ' ▷ s ≫ t' ◁ ψ) := by
  simp only [interchange_hom]
  calc
    _ = (A ≫ c'.hom) ▷ v ≫ (p ≫ q') ◁ (E ≫ d'.hom) ⊗≫ p ◁ S'.hom ▷ s' ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
        rw [whisker_exchange_assoc]
        bicategory
    _ = c.hom ▷ v ≫ (p ≫ q) ◁ d.hom ⊗≫ p ◁ (φ ▷ r ≫ S'.hom) ▷ s ⊗≫
          (p ≫ r' ≫ t') ◁ ψ ⊗≫ 𝟙 _ := by
        rw [hA, hE]
        calc
          _ = c.hom ▷ v ≫ ((p ◁ φ) ▷ v ≫ (p ≫ q') ◁ d.hom) ⊗≫
                p ◁ ((q' ≫ r) ◁ ψ ≫ S'.hom ▷ s') ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by
            rw [← whisker_exchange (p ◁ φ) d.hom, whisker_exchange S'.hom ψ]
            bicategory
    _ = _ := by
        rw [hS]
        bicategory

/-- The interchange is natural in the first members of both composites. -/
theorem interchange_naturality_right {x₀ x₁ x₂ y₁ y₂ z : B} {p p' : x₀ ⟶ x₁} {q : x₁ ⟶ x₂}
    {w w' : x₀ ⟶ x₂} {r r' : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v v' : x₂ ⟶ z} {t t' : x₁ ⟶ y₁} {u : y₁ ⟶ y₂}
    (A : w ⟶ w') (c : w ≅ p ≫ q) (c' : w' ≅ p' ≫ q) (φ : p ⟶ p')
    (hA : A ≫ c'.hom = c.hom ≫ φ ▷ q) (E : v ⟶ v') (d : v ≅ r ≫ s) (d' : v' ≅ r' ≫ s) (ψ : r ⟶ r')
    (hE : E ≫ d'.hom = d.hom ≫ ψ ▷ s) (S : q ≫ r ≅ t ≫ u) (S' : q ≫ r' ≅ t' ≫ u) (ψ' : t ⟶ t')
    (hS : q ◁ ψ ≫ S'.hom = S.hom ≫ ψ' ▷ u) :
    (A ▷ v ≫ w' ◁ E) ≫ (interchange c' d' S').hom =
      (interchange c d S).hom ≫ (φ ▷ t ≫ p' ◁ ψ') ▷ (u ≫ s) := by
  simp only [interchange_hom]
  calc
    _ = (A ≫ c'.hom) ▷ v ≫ (p' ≫ q) ◁ (E ≫ d'.hom) ⊗≫ p' ◁ S'.hom ▷ s ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
        rw [whisker_exchange_assoc]
        bicategory
    _ = c.hom ▷ v ≫ ((φ ▷ q) ▷ v ≫ (p' ≫ q) ◁ d.hom) ⊗≫
          p' ◁ (q ◁ ψ ≫ S'.hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [hA, hE]
        bicategory
    _ = c.hom ▷ v ≫ (p ≫ q) ◁ d.hom ⊗≫ (φ ▷ (q ≫ r) ≫ p' ◁ S.hom) ▷ s ⊗≫
          p' ◁ ψ' ▷ u ▷ s ⊗≫ 𝟙 _ := by
        rw [hS, ← whisker_exchange (φ ▷ q) d.hom]
        bicategory
    _ = _ := by
        rw [← whisker_exchange φ S.hom]
        bicategory

/-- The interchange with identities as first composite. -/
theorem interchange_leftUnitor {x₀ x₁ y : B} {i j₀ : x₀ ⟶ x₀} {j₁ : x₁ ⟶ x₁} {q w : x₀ ⟶ x₁}
    {s v : x₁ ⟶ y} (e : i ≅ 𝟙 x₀) (e₀ : j₀ ≅ 𝟙 x₀) (e₁ : j₁ ≅ 𝟙 x₁) (A : w ⟶ q) (c : w ≅ i ≫ q)
    (hA : c.hom ≫ e.hom ▷ q ≫ (λ_ q).hom = A) (E : v ⟶ s) (d : v ≅ j₁ ≫ s)
    (hE : d.hom ≫ e₁.hom ▷ s ≫ (λ_ s).hom = E) (S : q ≫ j₁ ≅ j₀ ≫ q)
    (hS : S.hom ≫ e₀.hom ▷ q ≫ (λ_ q).hom = q ◁ e₁.hom ≫ (ρ_ q).hom) :
    A ▷ v ≫ q ◁ E = (interchange c d S).hom ≫
      (e.hom ▷ j₀ ≫ (λ_ j₀).hom ≫ e₀.hom) ▷ (q ≫ s) ≫ (λ_ (q ≫ s)).hom := by
  simp only [interchange_hom]
  symm
  calc
    _ = c.hom ▷ v ≫ (i ≫ q) ◁ d.hom ⊗≫ (i ◁ S.hom ≫ e.hom ▷ (j₀ ≫ q)) ▷ s ⊗≫
          (e₀.hom ▷ q ≫ (λ_ q).hom) ▷ s := by
        bicategory
    _ = c.hom ▷ v ≫ ((i ≫ q) ◁ d.hom ≫ (e.hom ▷ q) ▷ (j₁ ≫ s)) ⊗≫
          (S.hom ≫ e₀.hom ▷ q ≫ (λ_ q).hom) ▷ s := by
        rw [whisker_exchange e.hom S.hom]
        bicategory
    _ = (c.hom ≫ e.hom ▷ q ≫ (λ_ q).hom) ▷ v ≫ q ◁ (d.hom ≫ e₁.hom ▷ s ≫ (λ_ s).hom) := by
        rw [hS, whisker_exchange (e.hom ▷ q) d.hom]
        bicategory
    _ = _ := by rw [hA, hE]

/-- The interchange with identities as second composite. -/
theorem interchange_rightUnitor {x₀ x₁ y : B} {i₀ : x₁ ⟶ x₁} {i₁ j : y ⟶ y} {p w : x₀ ⟶ x₁}
    {r v : x₁ ⟶ y} (e₀ : i₀ ≅ 𝟙 x₁) (e₁ : i₁ ≅ 𝟙 y) (e : j ≅ 𝟙 y) (A : w ⟶ p) (c : w ≅ p ≫ i₀)
    (hA : c.hom ≫ p ◁ e₀.hom ≫ (ρ_ p).hom = A) (E : v ⟶ r) (d : v ≅ r ≫ j)
    (hE : d.hom ≫ r ◁ e.hom ≫ (ρ_ r).hom = E) (S : i₀ ≫ r ≅ r ≫ i₁)
    (hS : S.hom ≫ r ◁ e₁.hom ≫ (ρ_ r).hom = e₀.hom ▷ r ≫ (λ_ r).hom) :
    A ▷ v ≫ p ◁ E = (interchange c d S).hom ≫
      (p ≫ r) ◁ (e₁.hom ▷ j ≫ (λ_ j).hom ≫ e.hom) ≫ (ρ_ (p ≫ r)).hom := by
  simp only [interchange_hom]
  symm
  calc
    _ = c.hom ▷ v ≫ (p ≫ i₀) ◁ d.hom ⊗≫ p ◁ S.hom ▷ j ⊗≫
          (p ≫ r) ◁ (e₁.hom ▷ j ≫ 𝟙 y ◁ e.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = c.hom ▷ v ≫ (p ≫ i₀) ◁ d.hom ⊗≫ p ◁ (S.hom ▷ j ≫ (r ≫ i₁) ◁ e.hom) ⊗≫
          (p ≫ r) ◁ e₁.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange e₁.hom e.hom]
        bicategory
    _ = c.hom ▷ v ≫ (p ≫ i₀) ◁ d.hom ⊗≫ p ◁ (i₀ ≫ r) ◁ e.hom ⊗≫
          p ◁ (S.hom ≫ r ◁ e₁.hom ≫ (ρ_ r).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange S.hom e.hom]
        bicategory
    _ = c.hom ▷ v ≫ ((p ≫ i₀) ◁ (d.hom ≫ r ◁ e.hom ≫ (ρ_ r).hom) ≫ (p ◁ e₀.hom) ▷ r) ⊗≫
          𝟙 _ := by
        rw [hS]
        bicategory
    _ = (c.hom ≫ p ◁ e₀.hom ≫ (ρ_ p).hom) ▷ v ≫ p ◁ (d.hom ≫ r ◁ e.hom ≫ (ρ_ r).hom) := by
        rw [whisker_exchange (p ◁ e₀.hom)]
        bicategory
    _ = _ := by rw [hA, hE]

/-- The interchange of three composites, in both orders. -/
theorem interchange_associator {x₀₀ x₁₀ x₂₀ x₃₀ x₁₁ x₂₁ x₃₁ x₂₂ x₃₂ x₃₃ : B} {p₁ : x₀₀ ⟶ x₁₀}
    {p₂ : x₁₀ ⟶ x₂₀} {p₃ : x₂₀ ⟶ x₃₀} {l₁ : x₃₀ ⟶ x₃₁} {l₂ : x₃₁ ⟶ x₃₂} {l₃ : x₃₂ ⟶ x₃₃}
    {m₁ : x₂₀ ⟶ x₂₁} {m₂ : x₂₁ ⟶ x₂₂} {n₁ : x₁₀ ⟶ x₁₁} {q₂ : x₁₁ ⟶ x₂₁} {q₃ : x₂₁ ⟶ x₃₁}
    {r₃ : x₂₂ ⟶ x₃₂} (S₂₁ : p₂ ≫ m₁ ≅ n₁ ≫ q₂) (S₃₁ : p₃ ≫ l₁ ≅ m₁ ≫ q₃) (S₃₂ : q₃ ≫ l₂ ≅ m₂ ≫ r₃)
    {w w' : x₀₀ ⟶ x₃₀} {w₁₂ : x₀₀ ⟶ x₂₀} {w₂₃ : x₁₀ ⟶ x₃₀} (a₁ : w ≅ w₁₂ ≫ p₃)
    (a₂ : w₁₂ ≅ p₁ ≫ p₂) (a₃ : w' ≅ p₁ ≫ w₂₃) (a₄ : w₂₃ ≅ p₂ ≫ p₃) (A : w ⟶ w')
    (hA : A ≫ a₃.hom ≫ p₁ ◁ a₄.hom = a₁.hom ≫ a₂.hom ▷ p₃ ≫ (α_ _ _ _).hom)
    {v v' : x₃₀ ⟶ x₃₃} {v₁₂ : x₃₀ ⟶ x₃₂} {v₂₃ : x₃₁ ⟶ x₃₃} (b₁ : v ≅ v₁₂ ≫ l₃)
    (b₂ : v₁₂ ≅ l₁ ≫ l₂) (b₃ : v' ≅ l₁ ≫ v₂₃) (b₄ : v₂₃ ≅ l₂ ≫ l₃) (E : v ⟶ v')
    (hE : E ≫ b₃.hom ≫ l₁ ◁ b₄.hom = b₁.hom ≫ b₂.hom ▷ l₃ ≫ (α_ _ _ _).hom)
    {u₁₂ : x₂₀ ⟶ x₂₂} (d : u₁₂ ≅ m₁ ≫ m₂) {z₂₃ : x₁₁ ⟶ x₃₁} (f : z₂₃ ≅ q₂ ≫ q₃)
    (S₃ : p₃ ≫ v₁₂ ≅ u₁₂ ≫ r₃) (S₁ : w₂₃ ≫ l₁ ≅ n₁ ≫ z₂₃)
    (h₃ : p₃ ◁ b₂.hom ≫ (α_ _ _ _).inv ≫ S₃₁.hom ▷ l₂ ≫ (α_ _ _ _).hom ≫ m₁ ◁ S₃₂.hom =
      S₃.hom ≫ d.hom ▷ r₃ ≫ (α_ _ _ _).hom)
    (h₁ : a₄.hom ▷ l₁ ≫ (α_ _ _ _).hom ≫ p₂ ◁ S₃₁.hom ≫ (α_ _ _ _).inv ≫ S₂₁.hom ▷ q₃ ≫
      (α_ _ _ _).hom = S₁.hom ≫ n₁ ◁ f.hom) :
    (A ▷ v ≫ w' ◁ E) ≫ (interchange a₃ b₃ S₁).hom ≫ (p₁ ≫ n₁) ◁ (interchange f b₄ S₃₂).hom =
      (interchange a₁ b₁ S₃).hom ≫ (interchange a₂ d S₂₁).hom ▷ (r₃ ≫ l₃) ≫ (α_ _ _ _).hom := by
  simp only [interchange_hom]
  calc
    _ = A ▷ v ≫ (w' ◁ E ≫ a₃.hom ▷ v') ≫ (p₁ ≫ w₂₃) ◁ b₃.hom ⊗≫
          p₁ ◁ (S₁.hom ≫ n₁ ◁ f.hom) ▷ v₂₃ ⊗≫ (p₁ ≫ n₁ ≫ q₂ ≫ q₃) ◁ b₄.hom ⊗≫
            (p₁ ≫ n₁ ≫ q₂) ◁ S₃₂.hom ▷ l₃ ⊗≫ 𝟙 _ := by
        bicategory
    _ = A ▷ v ≫ a₃.hom ▷ v ≫ ((p₁ ≫ w₂₃) ◁ (E ≫ b₃.hom) ≫ (p₁ ◁ a₄.hom) ▷ (l₁ ≫ v₂₃)) ⊗≫
          ((p₁ ◁ (p₂ ◁ S₃₁.hom ⊗≫ S₂₁.hom ▷ q₃)) ▷ v₂₃ ≫
            (p₁ ≫ (n₁ ≫ q₂) ≫ q₃) ◁ b₄.hom) ⊗≫
            (p₁ ≫ n₁ ≫ q₂) ◁ S₃₂.hom ▷ l₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange a₃.hom E, ← h₁]
        bicategory
    _ = (A ≫ a₃.hom ≫ p₁ ◁ a₄.hom) ▷ v ≫ (p₁ ≫ p₂ ≫ p₃) ◁ (E ≫ b₃.hom ≫ l₁ ◁ b₄.hom) ⊗≫
          p₁ ◁ (p₂ ◁ S₃₁.hom ⊗≫ S₂₁.hom ▷ q₃) ▷ (l₂ ≫ l₃) ⊗≫
            (p₁ ≫ n₁ ≫ q₂) ◁ S₃₂.hom ▷ l₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (p₁ ◁ a₄.hom), ← whisker_exchange (p₁ ◁ _) b₄.hom]
        bicategory
    _ = a₁.hom ▷ v ≫ ((a₂.hom ▷ p₃) ▷ v ≫ ((p₁ ≫ p₂) ≫ p₃) ◁ b₁.hom) ⊗≫
          (p₁ ≫ p₂) ◁ (p₃ ◁ b₂.hom ⊗≫ S₃₁.hom ▷ l₂) ▷ l₃ ⊗≫
            p₁ ◁ (S₂₁.hom ▷ (q₃ ≫ l₂) ≫ (n₁ ≫ q₂) ◁ S₃₂.hom) ▷ l₃ ⊗≫ 𝟙 _ := by
        rw [hA, hE]
        bicategory
    _ = a₁.hom ▷ v ≫ (w₁₂ ≫ p₃) ◁ b₁.hom ⊗≫ a₂.hom ▷ (p₃ ≫ v₁₂) ▷ l₃ ⊗≫
          (p₁ ≫ p₂) ◁ (p₃ ◁ b₂.hom ≫ (α_ _ _ _).inv ≫ S₃₁.hom ▷ l₂ ≫ (α_ _ _ _).hom ≫
            m₁ ◁ S₃₂.hom) ▷ l₃ ⊗≫ p₁ ◁ S₂₁.hom ▷ (m₂ ≫ r₃) ▷ l₃ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (a₂.hom ▷ p₃) b₁.hom, ← whisker_exchange S₂₁.hom S₃₂.hom]
        bicategory
    _ = a₁.hom ▷ v ≫ (w₁₂ ≫ p₃) ◁ b₁.hom ⊗≫ (a₂.hom ▷ (p₃ ≫ v₁₂) ≫ (p₁ ≫ p₂) ◁ S₃.hom) ▷ l₃ ⊗≫
          (p₁ ≫ p₂) ◁ d.hom ▷ r₃ ▷ l₃ ⊗≫ p₁ ◁ S₂₁.hom ▷ (m₂ ≫ r₃) ▷ l₃ ⊗≫ 𝟙 _ := by
        rw [h₃]
        bicategory
    _ = _ := by
        rw [← whisker_exchange a₂.hom S₃.hom]
        bicategory

/-- The interchange with identities on the left. -/
theorem interchange_id_left {x₀ x₁ x₂ : B} {i i' : x₀ ⟶ x₀} {j : x₁ ⟶ x₁} {p : x₀ ⟶ x₁}
    {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂} (e₀ : i ≅ 𝟙 x₀) (e₁ : j ≅ 𝟙 x₁) (A : i' ⟶ i) (c : i' ≅ i ≫ i)
    (hA : c.hom ≫ e₀.hom ▷ i ≫ (λ_ i).hom = A) (d : w ≅ p ≫ q) (S : i ≫ p ≅ p ≫ j)
    (hS : S.hom ≫ p ◁ e₁.hom ≫ (ρ_ p).hom = e₀.hom ▷ p ≫ (λ_ p).hom) :
    (interchange c d S).hom ≫ (e₀.hom ▷ p ≫ (λ_ p).hom) ▷ (j ≫ q) ≫
        p ◁ (e₁.hom ▷ q ≫ (λ_ q).hom) =
      A ▷ w ≫ (e₀.hom ▷ w ≫ (λ_ w).hom) ≫ d.hom := by
  simp only [interchange_hom]
  calc
    _ = c.hom ▷ w ≫ (i ≫ i) ◁ d.hom ⊗≫ (i ◁ S.hom ≫ e₀.hom ▷ (p ≫ j)) ▷ q ⊗≫
          (p ◁ e₁.hom ≫ (ρ_ p).hom) ▷ q := by
        bicategory
    _ = c.hom ▷ w ≫ (i ≫ i) ◁ d.hom ⊗≫ e₀.hom ▷ i ▷ (p ≫ q) ⊗≫
          (S.hom ≫ p ◁ e₁.hom ≫ (ρ_ p).hom) ▷ q := by
        rw [whisker_exchange e₀.hom S.hom]
        bicategory
    _ = c.hom ▷ w ≫ ((i ≫ i) ◁ d.hom ≫ (e₀.hom ▷ i) ▷ (p ≫ q)) ⊗≫ e₀.hom ▷ (p ≫ q) ⊗≫ 𝟙 _ := by
        rw [hS]
        bicategory
    _ = (c.hom ≫ e₀.hom ▷ i ≫ (λ_ i).hom) ▷ w ≫ (i ◁ d.hom ≫ e₀.hom ▷ (p ≫ q)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (e₀.hom ▷ i) d.hom]
        bicategory
    _ = _ := by
        rw [hA, whisker_exchange e₀.hom d.hom]
        bicategory

/-- The interchange with identities on the right. -/
theorem interchange_id_right {x₀ x₁ x₂ : B} {i : x₁ ⟶ x₁} {j j' : x₂ ⟶ x₂} {p : x₀ ⟶ x₁}
    {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂} (e₀ : i ≅ 𝟙 x₁) (e₁ : j ≅ 𝟙 x₂) (A : j' ⟶ j) (c : w ≅ p ≫ q)
    (d : j' ≅ j ≫ j) (hA : d.hom ≫ j ◁ e₁.hom ≫ (ρ_ j).hom = A) (S : q ≫ j ≅ i ≫ q)
    (hS : S.hom ≫ e₀.hom ▷ q ≫ (λ_ q).hom = q ◁ e₁.hom ≫ (ρ_ q).hom) :
    (interchange c d S).hom ≫ (p ◁ e₀.hom ≫ (ρ_ p).hom) ▷ (q ≫ j) ≫
        p ◁ (q ◁ e₁.hom ≫ (ρ_ q).hom) =
      w ◁ A ≫ (w ◁ e₁.hom ≫ (ρ_ w).hom) ≫ c.hom := by
  simp only [interchange_hom]
  calc
    _ = c.hom ▷ j' ≫ (p ≫ q) ◁ d.hom ⊗≫ p ◁ (S.hom ≫ e₀.hom ▷ q ≫ (λ_ q).hom) ▷ j ⊗≫
          (p ≫ q) ◁ e₁.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = c.hom ▷ j' ≫ (p ≫ q) ◁ d.hom ⊗≫ (p ≫ q) ◁ (e₁.hom ▷ j ≫ 𝟙 _ ◁ e₁.hom) ⊗≫ 𝟙 _ := by
        rw [hS]
        bicategory
    _ = c.hom ▷ j' ≫ (p ≫ q) ◁ (d.hom ≫ j ◁ e₁.hom ≫ (ρ_ j).hom) ⊗≫ (p ≫ q) ◁ e₁.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange e₁.hom e₁.hom]
        bicategory
    _ = (c.hom ▷ j' ≫ (p ≫ q) ◁ (A ≫ e₁.hom)) ⊗≫ 𝟙 _ := by
        rw [hA]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- Two squares side by side, for isomorphic upper sides. -/
theorem squares_side_by_side {x₀ x₁ x₂ y₀ y₁ y₂ : B} {m₁ p : x₀ ⟶ x₁} {m₂ q : x₁ ⟶ x₂}
    {m w : x₀ ⟶ x₂} {l₀ : x₀ ⟶ y₀} {l₁ : x₁ ⟶ y₁} {l₂ : x₂ ⟶ y₂} {f : y₀ ⟶ y₁} {g : y₁ ⟶ y₂}
    {M : m ⟶ m₁ ≫ m₂} {N₁ : m₁ ⟶ p} {N₂ : m₂ ⟶ q} {N : m ⟶ w} {d : w ⟶ p ≫ q}
    (h : M ≫ N₁ ▷ m₂ ≫ p ◁ N₂ = N ≫ d) (P₁ : p ≫ l₁ ⟶ l₀ ≫ f) (P₂ : q ≫ l₂ ⟶ l₁ ≫ g) :
    N ▷ l₂ ≫ d ▷ l₂ ≫ (α_ _ _ _).hom ≫ p ◁ P₂ ≫ (α_ _ _ _).inv ≫ P₁ ▷ g ≫ (α_ _ _ _).hom =
      M ▷ l₂ ≫ (α_ _ _ _).hom ≫ m₁ ◁ (N₂ ▷ l₂ ≫ P₂) ≫ (α_ _ _ _).inv ≫ (N₁ ▷ l₁ ≫ P₁) ▷ g ≫
        (α_ _ _ _).hom := by
  calc
    _ = (N ≫ d) ▷ l₂ ⊗≫ p ◁ P₂ ⊗≫ P₁ ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = M ▷ l₂ ⊗≫ (N₁ ▷ (m₂ ≫ l₂) ≫ p ◁ (N₂ ▷ l₂ ≫ P₂)) ⊗≫ P₁ ▷ g ⊗≫ 𝟙 _ := by
        rw [← h]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

end StatementNotions
