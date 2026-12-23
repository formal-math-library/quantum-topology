import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GradedSquare

/-!
# Eigenvector sums on the shapes of a square

The weights of the two shapes of a graded square are eigenvectors for `d` as soon as the four
sums over the edges of the square are `d` times the weights.

## Main results

* `SmallIndexSubfactors.GradedSquare.sum_weight_topShape`,
  `SmallIndexSubfactors.GradedSquare.sum_weight_bottomShape`.
-/

noncomputable section

namespace SmallIndexSubfactors.GradedSquare

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U] (S : GradedSquare X Y Z U) {d : ℝ}

omit [Fintype Z] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- The sums over the edges of the row `0`. -/
theorem sum_weight_topShape (hX : ∀ x, ∑ y, (if S.top x y then S.wY y else 0) = d * S.wX x)
    (hY : ∀ y, ∑ x, (if S.top x y then S.wX x else 0) = d * S.wY y) (a : S.topShape.V) :
    ∑ b, (if S.topShape.adj a b then S.topShape.weight b else 0) = d * S.topShape.weight a := by
  rcases a with x | y
  · simp only [crossRel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, zero_add]
    convert hX x
    exact if_congr Iff.rfl rfl rfl
  · simp only [crossRel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
    convert hY y
    exact if_congr Iff.rfl rfl rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The sums over the edges of the row `1`. -/
theorem sum_weight_bottomShape
    (hU : ∀ u, ∑ z, (if S.bottom z u then S.wZ z else 0) = d * S.wU u)
    (hZ : ∀ z, ∑ u, (if S.bottom z u then S.wU u else 0) = d * S.wZ z) (a : S.bottomShape.V) :
    ∑ b, (if S.bottomShape.adj a b then S.bottomShape.weight b else 0) =
      d * S.bottomShape.weight a := by
  rcases a with u | z
  · simp only [crossRel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, zero_add]
    convert hU u
    exact if_congr Iff.rfl rfl rfl
  · simp only [crossRel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
    convert hZ z
    exact if_congr Iff.rfl rfl rfl

end SmallIndexSubfactors.GradedSquare
