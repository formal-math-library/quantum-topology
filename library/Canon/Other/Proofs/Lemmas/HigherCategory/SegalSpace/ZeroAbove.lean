import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold

/-!
# Multi-indices vanishing above a direction

Setting the entries above a direction to zero is a functor of the multi-index, and the projection
onto the result is natural.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- The maps of the multi-indices vanishing above `i`. -/
def zeroAboveMap {k k' : MultiSimplex n} (u : k ⟶ k') : zeroAbove i k ⟶ zeroAbove i k' :=
  fun j ↦ if h : i < j then eqToHom ((if_pos h).trans (if_pos h).symm)
    else eqToHom (if_neg h) ≫ u j ≫ eqToHom (if_neg h).symm

/-- The projection to the multi-index vanishing above `i` is natural. -/
theorem comp_toZeroAbove {k k' : MultiSimplex n} (u : k ⟶ k') :
    u ≫ toZeroAbove i k' = toZeroAbove i k ≫ zeroAboveMap i u := by
  funext j
  change u j ≫ toZeroAbove i k' j = toZeroAbove i k j ≫ zeroAboveMap i u j
  by_cases h : i < j
  · have : Subsingleton (k j ⟶ zeroAbove i k' j) := by
      rw [show zeroAbove i k' j = ⦋0⦌ from if_pos h]
      infer_instance
    exact Subsingleton.elim _ _
  · rw [toZeroAbove, toZeroAbove, zeroAboveMap, dif_neg h, dif_neg h, dif_neg h]
    exact (eqToHom_trans_assoc _ _ _).trans ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans
      (Category.id_comp _)) |>.symm

/-- The projection to the multi-index vanishing above `i`, as a functor. -/
def zeroAboveFunctor : MultiSimplex n ⥤ MultiSimplex n where
  obj := zeroAbove i
  map u := zeroAboveMap i u
  map_id k := funext fun l ↦ by
    change zeroAboveMap i (𝟙 k) l = 𝟙 _
    by_cases h : i < l
    · rw [zeroAboveMap, dif_pos h]
      exact eqToHom_refl _ _
    · rw [zeroAboveMap, dif_neg h]
      change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = _
      rw [Category.id_comp]
      exact eqToHom_trans _ _
  map_comp u v := funext fun l ↦ by
    change zeroAboveMap i (u ≫ v) l = zeroAboveMap i u l ≫ zeroAboveMap i v l
    by_cases h : i < l
    · rw [zeroAboveMap, zeroAboveMap, zeroAboveMap, dif_pos h, dif_pos h, dif_pos h]
      exact (eqToHom_trans _ _).symm
    · rw [zeroAboveMap, zeroAboveMap, zeroAboveMap, dif_neg h, dif_neg h, dif_neg h]
      change eqToHom _ ≫ (u l ≫ v l) ≫ eqToHom _ = _
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc]
      simp

end Canon.MultiSimplicialSpace
