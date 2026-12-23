/-
Two zigzags spliced: a zigzag whose first strand is itself bent into a zigzag.
-/
import Canon.Lemmas.Pivotal.Zigzag

/-!
# Splicing zigzags

Bending the first strand of a zigzag with `j` bends into a zigzag with `K` bends gives the zigzag
with `K + j` bends. So an endomorphism of the strand `X` that closes a morphism on the zigzag
with `j` bends, followed by one that closes a morphism on the zigzag with `K` bends, closes a
morphism on the zigzag with `K + j` bends (`Pivotal.zigzag_closure_comp_closure`).

## Main definitions and results

* `Pivotal.zigzagIns X Y K j`, `Pivotal.zigzagOut X Y K j`: the lower and the upper arcs of the
  zigzag with `K` bends, on the first strand of the zigzag with `j` bends.
* `Pivotal.zigzagStab X Y d j`: a morphism on the zigzag with `K` bends, beside the last `2j`
  strands of the zigzag with `K + j` bends.
* `Pivotal.zigzagCups_add`, `Pivotal.zigzagCaps_add`: the arcs of the zigzag with `K + j` bends.
-/

open CategoryTheory MonoidalCategory

namespace Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]

/-- The lower arcs of the zigzag with `K` bends, drawn on the first strand of the zigzag with
`j` bends beside its other strands: a morphism to the zigzag with `K + j` bends. -/
def zigzagIns (K : ℕ) : (j : ℕ) → (zigzagObj X Y j ⟶ zigzagObj X Y (K + j))
  | 0 => zigzagCups X Y K
  | j + 1 => zigzagIns K j ▷ (Y ⊗ X)

/-- The upper arcs of the zigzag with `K` bends, drawn on the first `2K + 1` strands of the
zigzag with `K + j` bends beside its other strands: a morphism to the zigzag with `j` bends. -/
def zigzagOut (K : ℕ) : (j : ℕ) → (zigzagObj X Y (K + j) ⟶ zigzagObj X Y j)
  | 0 => zigzagCaps X Y K
  | j + 1 => zigzagOut K j ▷ (Y ⊗ X)

/-- A morphism `d` on the zigzag with `K` bends, drawn on the first `2K + 1` strands of the
zigzag with `K + j` bends beside its other strands. -/
def zigzagStab {K : ℕ} (d : zigzagObj X Y K ⟶ zigzagObj X Y K) :
    (j : ℕ) → (zigzagObj X Y (K + j) ⟶ zigzagObj X Y (K + j))
  | 0 => d
  | j + 1 => zigzagStab d j ▷ (Y ⊗ X)

/-- The lower arcs of the zigzag with `K + j` bends are those of the zigzag with `j` bends
followed by those of the zigzag with `K` bends on its first strand. -/
theorem zigzagCups_add (K : ℕ) : ∀ j : ℕ,
    zigzagCups X Y (K + j) = zigzagCups X Y j ≫ zigzagIns X Y K j
  | 0 => (Category.id_comp _).symm
  | j + 1 => by
    show (λ_ X).inv ≫ (η_ X Y ≫ zigzagCups X Y (K + j) ▷ Y) ▷ X ≫
        (α_ (zigzagObj X Y (K + j)) Y X).hom =
      ((λ_ X).inv ≫ (η_ X Y ≫ zigzagCups X Y j ▷ Y) ▷ X ≫ (α_ (zigzagObj X Y j) Y X).hom) ≫
        zigzagIns X Y K j ▷ (Y ⊗ X)
    rw [zigzagCups_add K j]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_left,
      associator_naturality_left_assoc]

/-- The upper arcs of the zigzag with `K + j` bends are those of the zigzag with `K` bends on
its first `2K + 1` strands followed by those of the zigzag with `j` bends. -/
theorem zigzagCaps_add (K : ℕ) : ∀ j : ℕ,
    zigzagCaps X Y (K + j) = zigzagOut X Y K j ≫ zigzagCaps X Y j
  | 0 => (Category.comp_id _).symm
  | j + 1 => by
    show (zigzagCaps X Y (K + j) ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom =
      zigzagOut X Y K j ▷ (Y ⊗ X) ≫ (zigzagCaps X Y j ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom
    rw [zigzagCaps_add K j]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]

/-- The upper arcs of a zigzag with `j` bends followed by the closure of a morphism `d` on the
zigzag with `K` bends: the closure slides down the first strand, below the arcs. -/
theorem zigzagCaps_comp_closure {K : ℕ} (d : zigzagObj X Y K ⟶ zigzagObj X Y K) : ∀ j : ℕ,
    zigzagCaps X Y j ≫ zigzagCups X Y K ≫ d ≫ zigzagCaps X Y K =
      zigzagIns X Y K j ≫ zigzagStab X Y d j ≫ zigzagOut X Y K j ≫ zigzagCaps X Y j
  | 0 => by
    show 𝟙 X ≫ zigzagCups X Y K ≫ d ≫ zigzagCaps X Y K =
      zigzagCups X Y K ≫ d ≫ zigzagCaps X Y K ≫ 𝟙 X
    rw [Category.id_comp, Category.comp_id]
  | j + 1 => by
    show ((zigzagCaps X Y j ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom) ≫ zigzagCups X Y K ≫ d ≫ zigzagCaps X Y K =
      zigzagIns X Y K j ▷ (Y ⊗ X) ≫ zigzagStab X Y d j ▷ (Y ⊗ X) ≫
        zigzagOut X Y K j ▷ (Y ⊗ X) ≫ (zigzagCaps X Y j ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom
    have ih := zigzagCaps_comp_closure d j
    rw [Category.assoc, ← rightUnitor_naturality, tensorHom_def, Category.assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ih]
    simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]

/-- The closure of a morphism `d₂` on the zigzag with `j` bends followed by the closure of a
morphism `d₁` on the zigzag with `K` bends is the closure of a morphism on the zigzag with
`K + j` bends: of `d₁` on the first `2K + 1` strands after `s`, whenever `s` is `d₂` moved
through the lower arcs of the zigzag with `K` bends on its first strand. -/
theorem zigzag_closure_comp_closure {K j : ℕ} (d₁ : zigzagObj X Y K ⟶ zigzagObj X Y K)
    (d₂ : zigzagObj X Y j ⟶ zigzagObj X Y j)
    (s : zigzagObj X Y (K + j) ⟶ zigzagObj X Y (K + j))
    (H : d₂ ≫ zigzagIns X Y K j = zigzagIns X Y K j ≫ s) :
    (zigzagCups X Y j ≫ d₂ ≫ zigzagCaps X Y j) ≫ zigzagCups X Y K ≫ d₁ ≫ zigzagCaps X Y K =
      zigzagCups X Y (K + j) ≫ (s ≫ zigzagStab X Y d₁ j) ≫ zigzagCaps X Y (K + j) := by
  rw [zigzagCups_add, zigzagCaps_add]
  simp only [Category.assoc]
  rw [zigzagCaps_comp_closure X Y d₁ j, reassoc_of% H]

end Pivotal
