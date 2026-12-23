import Canon.Other.Proofs.HigherCategory.StrictNCategory.Chain
import Canon.Other.Proofs.HigherCategory.StrictNCategory.Limits
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.Data.Fin.VecNotation

/-!
# Cells, ordinals and grids

The suspension of a strict `n`-category has two objects and that `n`-category as the hom from
the first to the second. The cells are the iterated suspensions of the point, and the grid of
shape `(k₁, …, kₙ)` is the free composite of a `k₁ × ⋯ × kₙ` array of `n`-cells.
-/

open CategoryTheory

namespace Canon

namespace StrictNCat

variable {n m : ℕ}

/-- The suspension: two objects `0`, `1`, with the given strict `n`-category as hom from `0` to
`1`, only identities otherwise.

-/
abbrev suspension (C : StrictNCat n) : StrictNCat (n + 1) :=
  chain fun _ : Fin 1 ↦ C

/-- The suspension of a functor. -/
def suspensionMap {C D : StrictNCat n} (f : C ⟶ D) : suspension C ⟶ suspension D :=
  chainMap OrderHom.id fun _ _ _ ↦ f

/-- The `k`-cell `C_k`, the free strict `n`-category on one `k`-morphism: the point for `k = 0`,
and the suspension of the cell one dimension lower otherwise.

-/
def cell : ∀ n : ℕ, Fin (n + 1) → StrictNCat n
  | 0, _ => point 0
  | n + 1, k => Fin.cases (point (n + 1)) (fun k ↦ suspension (cell n k)) k

/-- An object of a chain, as a functor from the point. -/
def chainObject (X : Fin m → StrictNCat n) (a : Fin (m + 1)) : point (n + 1) ⟶ chain X where
  toFun _ := ChainCell.ofObject X a
  map_src k _ := by induction k using Fin.cases <;> rfl
  map_tgt k _ := by induction k using Fin.cases <;> rfl
  map_comp k _ _ _ := by
    induction k using Fin.cases <;> exact ChainCell.ext rfl rfl (funext fun _ ↦ rfl)

/-- The ordinal `[m]` as a strict `(n + 1)`-category: a chain of points.

-/
abbrev ordinal (n m : ℕ) : StrictNCat (n + 1) :=
  chain fun _ : Fin m ↦ point n

/-- The cell of an ordinal from one object to a later one. -/
def ordinalCell (a b : Fin (m + 1)) (hab : a ≤ b) : (ordinal n m).Cell :=
  { source := a
    target := b
    label := fun l ↦ if a.val ≤ l.val ∧ l.val < b.val then some PUnit.unit else none
    source_le_target := hab
    isSome_iff := fun l ↦ by
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false Bool.false_ne_true h }

/-- A cell of an ordinal is determined by its source and target objects. -/
lemma ordinal_ext {c d : (ordinal n m).Cell} (h₁ : c.source = d.source)
    (h₂ : c.target = d.target) : c = d := by
  refine ChainCell.ext h₁ h₂ (funext fun l ↦ ?_)
  have hc := c.isSome_iff l
  rw [h₁, h₂, ← d.isSome_iff l] at hc
  revert hc
  rcases c.label l with _ | ⟨⟨⟩⟩ <;> rcases d.label l with _ | ⟨⟨⟩⟩ <;> simp

/-- The grid of shape `k`: a chain of `k₁` copies of the grid of shape `(k₂, …, kₙ)`.


-/
def grid : ∀ {n : ℕ}, MultiSimplex n → StrictNCat n
  | 0, _ => point 0
  | _ + 1, k => chain fun _ : Fin (k 0).len ↦ grid fun i ↦ k i.succ

/-- The functor of grids induced by monotone maps in each direction. -/
def gridMap : ∀ {n : ℕ} {k k' : MultiSimplex n}, (k ⟶ k') → (grid k ⟶ grid k')
  | 0, _, _, _ => 𝟙 (point 0)
  | _ + 1, _, _, g => chainMap (g 0).toOrderHom fun _ _ _ ↦ gridMap fun i ↦ g i.succ

lemma gridMap_id : ∀ {n : ℕ} (k : MultiSimplex n), gridMap (𝟙 k) = 𝟙 (grid k)
  | 0, _ => rfl
  | _ + 1, k => chainMap_id _ fun _ _ ↦ gridMap_id fun i ↦ k i.succ

lemma gridMap_comp : ∀ {n : ℕ} {k k' k'' : MultiSimplex n} (g : k ⟶ k') (g' : k' ⟶ k''),
    gridMap (g ≫ g') = gridMap g ≫ gridMap g'
  | 0, _, _, _, _, _ => rfl
  | _ + 1, k, k', k'', g, g' =>
    (chainMap_comp _ _ _ _ _ fun _ _ _ _ _ _ ↦
      gridMap_comp (k := fun i ↦ k i.succ) (k' := fun i ↦ k' i.succ) (k'' := fun i ↦ k'' i.succ)
        (fun i ↦ g i.succ) fun i ↦ g' i.succ).symm

/-- The grids, as a functor from multi-simplices to strict `n`-categories: monotone maps act one
direction at a time, that of the first index on objects.

-/
def gridFunctor (n : ℕ) : MultiSimplex n ⥤ StrictNCat n where
  obj := grid
  map := gridMap
  map_id := gridMap_id
  map_comp := gridMap_comp

end StrictNCat

end Canon
