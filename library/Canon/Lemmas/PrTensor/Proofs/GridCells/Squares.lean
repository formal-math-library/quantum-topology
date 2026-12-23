import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneParts
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Pairs

/-!
# The sides of a square

Two sides of a square are disjoint, equal or meet in a vertex.

## Main definitions and results

* `PrTensor.side`: the four sides.
* `PrTensor.isOverlap_vertex`: two sides in different directions.
* `PrTensor.areParts_side`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams

namespace PrTensor

/-- The shape of a square. -/
abbrev squareShape : Fin 2 → SimplexCategory := fun _ => ⦋1⦌

/-- The shapes of the sides of a square in the two directions. -/
def sideShape (i : Fin 2) : Fin 2 → SimplexCategory := match i with
  | 0 => pairShape 0 1
  | 1 => pairShape 1 0

/-- The four sides of a square: the first entry is the direction in which the side is a point. -/
def side (t : Fin 2 × Fin 2) : sideShape t.1 ⟶ squareShape := match t with
  | (0, p) => fun j => match j with
    | 0 => SimplexCategory.δ p
    | 1 => 𝟙 ⦋1⦌
  | (1, p) => fun j => match j with
    | 0 => 𝟙 ⦋1⦌
    | 1 => SimplexCategory.δ p

/-- Two ends of an edge are different. -/
theorem δ_apply_ne {p q : Fin 2} (h : p ≠ q) (a b : Fin 1) :
    (SimplexCategory.δ (n := 0) p).toOrderHom a ≠ (SimplexCategory.δ q).toOrderHom b := by
  revert p q a b
  decide

section Overlaps

variable {n : ℕ} {I I₁ I₂ J : Fin n → SimplexCategory} {f : I₁ ⟶ I} {f' : I₂ ⟶ I} {r : J ⟶ I₁}
  {r' : J ⟶ I₂}

/-- The common part of two maps, with the maps exchanged. -/
theorem IsOverlap.symm (h : IsOverlap f f' r r')
    (hr : ∀ i {c d}, (r' i).toOrderHom c ≤ (r' i).toOrderHom d → c ≤ d) : IsOverlap f' f r' r where
  comp_eq := h.comp_eq.symm
  exists_eq i _ _ e := (h.exists_eq i e.symm).imp fun _ h => h.symm
  le_of_le := hr

/-- An injective map meets itself in all of its source. -/
theorem isOverlap_self (hf : ∀ i, Function.Injective (f i).toOrderHom) :
    IsOverlap f f (𝟙 I₁) (𝟙 I₁) where
  comp_eq := rfl
  exists_eq i {a _} h := ⟨a, rfl, hf i h⟩
  le_of_le _ {_ _} h := h

end Overlaps

/-- The vertices of the sides of a square. -/
def vertex (i p : Fin 2) : (fun _ => ⦋0⦌ : Fin 2 → SimplexCategory) ⟶ sideShape i := match i with
  | 0 => fun j => match j with
    | 0 => 𝟙 ⦋0⦌
    | 1 => SimplexCategory.δ p
  | 1 => fun j => match j with
    | 0 => SimplexCategory.δ p
    | 1 => 𝟙 ⦋0⦌

/-- Two sides of a square in different directions meet in a vertex. -/
theorem isOverlap_vertex (p q : Fin 2) :
    IsOverlap (side (0, p)) (side (1, q)) (vertex 0 q) (vertex 1 p) where
  comp_eq := funext fun j => match j with
    | 0 => rfl
    | 1 => rfl
  exists_eq i {a a'} h := match i with
    | 0 => ⟨0, Subsingleton.elim (α := Fin 1) _ _, by
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h⟩
    | 1 => ⟨0, by
      obtain rfl : a' = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h.symm, Subsingleton.elim (α := Fin 1) _ _⟩
  le_of_le i {c d} _ := (Subsingleton.elim (α := Fin 1) c d).le

/-- The sides of a square are injective. -/
theorem side_injective (t : Fin 2 × Fin 2) (i : Fin 2) : Function.Injective (side t i).toOrderHom :=
  match t, i with
  | (0, _), 0 => fun a b _ => Subsingleton.elim (α := Fin 1) a b
  | (0, _), 1 => Function.injective_id
  | (1, _), 0 => Function.injective_id
  | (1, _), 1 => fun a b _ => Subsingleton.elim (α := Fin 1) a b

/-- The four sides of a square are disjoint or meet in a vertex. -/
theorem areParts_side : AreParts side := by
  rintro ⟨i, p⟩ ⟨j, q⟩
  match i, j with
  | 0, 0 =>
    obtain rfl | h := eq_or_ne p q
    · exact .inr ⟨_, _, _, isOverlap_self (side_injective _)⟩
    · exact .inl ⟨0, δ_apply_ne h⟩
  | 1, 1 =>
    obtain rfl | h := eq_or_ne p q
    · exact .inr ⟨_, _, _, isOverlap_self (side_injective _)⟩
    · exact .inl ⟨1, δ_apply_ne h⟩
  | 0, 1 => exact .inr ⟨_, _, _, isOverlap_vertex p q⟩
  | 1, 0 => exact .inr ⟨_, _, _, (isOverlap_vertex q p).symm
      fun _ {c d} _ => (Subsingleton.elim (α := Fin 1) c d).le⟩

end PrTensor
