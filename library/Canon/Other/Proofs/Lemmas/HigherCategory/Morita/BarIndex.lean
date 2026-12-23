import Canon.Other.Proofs.HigherCategory.Morita.Composite

/-!
# An index of the bar construction

Between any two end points there is a cellular map, so the bar index is never empty.
-/

open CategoryTheory Simplicial

namespace Canon.MultiSimplex

variable {n : ℕ} {k : MultiSimplex n}

/-- The cellular map with given end points whose source has an edge in every direction. -/
def thickBox (φ : one n ⟶ k) :
    (fun i ↦ ⦋max (((φ i).toOrderHom 1 : ℕ) - ((φ i).toOrderHom 0 : ℕ)) 1⦌ : MultiSimplex n) ⟶
      k :=
  fun i ↦ SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨min (((φ i).toOrderHom 0 : ℕ) + j) ((φ i).toOrderHom 1),
      (min_le_right _ _).trans_lt ((φ i).toOrderHom 1).isLt⟩,
      fun _ _ h ↦ Fin.mk_le_mk.2 (min_le_min_right _ (Nat.add_le_add_left h _))⟩

/-- The index of the bar construction given by `thickBox`. -/
def thickIndex (φ : one n ⟶ k) : BarIndex φ :=
  ⟨⟨Over.mk (thickBox φ)⟩, fun i j ↦ by
    show min (((φ i).toOrderHom 0 : ℕ) + ((j : ℕ) + 1)) ((φ i).toOrderHom 1) ≤
      min (((φ i).toOrderHom 0 : ℕ) + j) ((φ i).toOrderHom 1) + 1
    omega, by
    funext i
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))
    have h₀ : ((φ i).toOrderHom 0 : ℕ) ≤ ((φ i).toOrderHom 1 : ℕ) :=
      (φ i).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    match x with
    | 0 => exact min_eq_left h₀
    | 1 =>
      show min (((φ i).toOrderHom 0 : ℕ) +
        max (((φ i).toOrderHom 1 : ℕ) - ((φ i).toOrderHom 0 : ℕ)) 1) ((φ i).toOrderHom 1) = _
      omega⟩

instance (φ : one n ⟶ k) : Nonempty (BarIndex φ) := ⟨thickIndex φ⟩

end Canon.MultiSimplex
