/-
The designed grid with a set of blocks deleted, over the field with two elements.
-/
import Canon.Lemmas.Dowlin.DesignedMerge
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DesignedKernel
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DesignedWeights
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.VertexField

/-!
# The vertices of the unoriented cube of the designed grid

Deleting blocks of the designed grid of the oriented smoothing, the centres weighted by one,
leaves a crossingless grid (`FarTopology.KH.IsSkewVertex`).  If the deleted blocks are those
smoothed against the orientation in a state, the pairs of the deleted blocks and the relations of
the grid generate the kernel of the algebra of the circles of the state
(`FarTopology.KH.IsSkewVertex.span_sup_relationIdeal`), and this algebra is the homology
(`FarTopology.KH.IsSkewVertex.exists_hasPairsHomology`).

## Main declarations

* `FarTopology.KH.skewPairs`, `FarTopology.KH.IsSkewVertex`, `FarTopology.KH.isSkewVertex_nil`,
  `FarTopology.KH.IsSkewVertex.delete`.

## Main results

* `FarTopology.KH.IsSkewVertex.span_sup_relationIdeal`,
  `FarTopology.KH.IsSkewVertex.exists_hasPairsHomology`.
-/

open Finset Function Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)

noncomputable section

namespace FarTopology.KH

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (f : Fin (size w) → DesignedRing w)
  (a : Fin w.length → DesignedRing w)

/-- The pairs of the deleted blocks. -/
def skewPairs (ts : List (Fin w.length)) : List (DesignedRing w × DesignedRing w × ℤ) :=
  ts.map fun t => (a t, blockSum w t, 1)

/-- The designed grid of the oriented smoothing with the blocks of `ts` deleted, the centres
weighted by one: weights and degrees of a smaller grid and the lines into which those of the
designed grid are merged. -/
structure IsSkewVertex (ts : List (Fin w.length)) {n : ℕ}
    (W : Fin n × Fin n → DesignedRing w) (d : Fin n × Fin n → ℕ)
    (col row : Fin (size w) → Fin n) : Prop where
  /-- The degrees are crossingless. -/
  crossingless : IsCrossingless d
  /-- The weights have the degrees of their cells. -/
  isHomogeneous : ∀ p, (W p).IsHomogeneous (d p)
  /-- The weights of degree zero are units. -/
  isUnit : ∀ p, d p = 0 → IsUnit (W p)
  /-- Every deleted block takes one row and one column. -/
  add_length : n + ts.length = size w
  /-- No block is deleted twice. -/
  nodup : ts.Nodup
  /-- Every column comes from one of the designed grid. -/
  col_surjective : Surjective col
  /-- Every row comes from one of the designed grid. -/
  row_surjective : Surjective row
  /-- Columns away from the deleted blocks are not merged. -/
  col_inj : ∀ x x', (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) → col x' = col x → x' = x
  /-- Rows away from the deleted blocks are not merged. -/
  row_inj : ∀ y y', (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) → row y' = row y → y' = y
  /-- The other blocks turn. -/
  turn : ∀ t, t ∉ ts →
    IsTurn d (col (colW w t)) (col (colE w t)) (row (rowS w t)) (row (rowN w t))
  /-- Cells away from the deleted blocks keep their weights. -/
  weight_eq : ∀ x y, (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) →
    (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) →
    W (col x, row y) = xWeight (diagram w (oriented w)) X (markForm w f a) (x, y)
  /-- Rows away from the deleted blocks keep their products. -/
  row_prod : ∀ y, (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) →
    ∏ x, W (x, row y) = ∏ x, xWeight (diagram w (oriented w)) X (markForm w f a) (x, y)
  /-- Columns away from the deleted blocks keep their products. -/
  col_prod : ∀ x, (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) →
    ∏ y, W (col x, y) = ∏ y, xWeight (diagram w (oriented w)) X (markForm w f a) (x, y)
  /-- The row merged from those of a deleted block. -/
  row_prod_deleted : ∀ t ∈ ts, ∀ u, ∏ x, W (x, row (rowIdx w (.block t u))) =
    X (colIdx w (.step t (lo w t))) * X (colIdx w (.step t (hi w t)))
  /-- The column merged from those of a deleted block. -/
  col_prod_deleted : ∀ t ∈ ts, ∀ e, ∏ y, W (col (colIdx w (.exit t e)), y) =
    X (colW w t) * X (colE w t)
  /-- The potential and the products of the pairs add up to zero. -/
  potential_add : potential W + ((skewPairs w a ts).map fun p => p.1 * p.2.1).sum = 0

variable {w f a} (hw : IsSkewWeights w f a)

include hw in
/-- **Nothing deleted**: the oriented smoothing. -/
theorem isSkewVertex_nil : IsSkewVertex w f a []
    (xWeight (diagram w (oriented w)) X (markForm w f a))
    (diagram w (oriented w)).markDegree id id where
  crossingless := isCrossingless_markDegree w
  isHomogeneous p := by
    simp only [Diagram.markDegree, xWeight, eq_comm (a := p.2)]
    split_ifs with hO hX hX
    · exact absurd (hO.trans hX.symm) ((diagram w (oriented w)).O_ne_X p.1)
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact hw.isHomogeneous_markForm _
    · exact MvPolynomial.isHomogeneous_one _ _
  isUnit p hp := by
    simp only [Diagram.markDegree, add_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false] at hp
    rw [xWeight_of_ne _ _ _ (Ne.symm hp.1) (Ne.symm hp.2)]
    exact isUnit_one
  add_length := rfl
  nodup := List.nodup_nil
  col_surjective := surjective_id
  row_surjective := surjective_id
  col_inj _ _ _ h := h
  row_inj _ _ _ h := h
  turn t _ := isTurn_markDegree w _ t
  weight_eq _ _ _ _ := rfl
  row_prod _ _ := rfl
  col_prod _ _ := rfl
  row_prod_deleted := by simp
  col_prod_deleted := by simp
  potential_add := by simp [skewPairs, potential_markForm hw]

/-- The weights in an oriented block. -/
theorem xWeight_block (t : Fin w.length) (e u : Bool) :
    xWeight (diagram w (oriented w)) X (markForm w f a)
        (colIdx w (.exit t e), rowIdx w (.block t u)) =
      if u = !(sgn w t ^^ e) then markForm w f a (colIdx w (.exit t e)) else 1 := by
  have hO : rowIdx w (.block t u) ≠ (diagram w (oriented w)).O (colIdx w (.exit t e)) := fun h =>
    diagram_O_exit_notMem w _ t e ((mem_pointRows_blockPoint w).2 ⟨u, h.symm⟩)
  have hX : (diagram w (oriented w)).X (colIdx w (.exit t e)) =
      rowIdx w (.block t (!(sgn w t ^^ e))) := by
    rw [diagram_X]
    simp [rowX, oriented]
  split_ifs with hu
  · rw [hu, ← hX]
    exact xWeight_X _ _ _ _
  · refine xWeight_of_ne _ _ _ hO fun h => hu ?_
    rw [hX] at h
    exact (Row.block.inj ((rowIdx w).injective h)).2

/-- The product of the weights in a row of an oriented block: the `O` and the `X`. -/
theorem prod_xWeight_block_row (t : Fin w.length) (u : Bool) :
    ∏ x, xWeight (diagram w (oriented w)) X (markForm w f a) (x, rowIdx w (.block t u)) =
      X (colIdx w (.step t (side w t u))) *
        (xWeight (diagram w (oriented w)) X (markForm w f a) (colW w t, rowIdx w (.block t u)) *
          xWeight (diagram w (oriented w)) X (markForm w f a)
            (colE w t, rowIdx w (.block t u))) := by
  set D := diagram w (oriented w) with hD
  have hO : rowIdx w (.block t u) = D.O (colIdx w (.step t (side w t u))) :=
    (Equiv.symm_apply_eq _).1 (symm_O_block w (oriented w) t u)
  have hX : D.X.symm (rowIdx w (.block t u)) = colIdx w (.exit t (!(sgn w t ^^ u))) := by
    rw [hD, Equiv.symm_apply_eq, diagram_X]
    simp [rowX, oriented]
  rw [show ∏ x, xWeight D X (markForm w f a) (x, rowIdx w (.block t u)) =
    X (colIdx w (.step t (side w t u))) * markForm w f a (colIdx w (.exit t (!(sgn w t ^^ u)))) by
      rw [hO, prod_xWeight_row, ← hO, hX]]
  simp only [hD, colW, colE, xWeight_block]
  cases sgn w t <;> cases u <;> simp

/-- The product of the weights in a column of an oriented block. -/
theorem prod_xWeight_block_col (t : Fin w.length) (e : Bool) :
    ∏ y, xWeight (diagram w (oriented w)) X (markForm w f a) (colIdx w (.exit t e), y) =
      X (colIdx w (.exit t e)) *
        (xWeight (diagram w (oriented w)) X (markForm w f a) (colIdx w (.exit t e), rowS w t) *
          xWeight (diagram w (oriented w)) X (markForm w f a)
            (colIdx w (.exit t e), rowN w t)) := by
  rw [prod_xWeight_col]
  simp only [rowS, rowN, xWeight_block]
  cases sgn w t <;> cases e <;> simp

/-- The lines of an oriented block give the pair of the block when it is deleted. -/
theorem sum_prod_xWeight_block (t : Fin w.length) :
    ∏ x, xWeight (diagram w (oriented w)) X (markForm w f a) (x, rowS w t) +
        ∏ x, xWeight (diagram w (oriented w)) X (markForm w f a) (x, rowN w t) +
        ∏ y, xWeight (diagram w (oriented w)) X (markForm w f a) (colW w t, y) +
        ∏ y, xWeight (diagram w (oriented w)) X (markForm w f a) (colE w t, y) =
      a t * blockSum w t + (X (colIdx w (.step t (hi w t))) * X (colIdx w (.step t (lo w t))) +
        X (colW w t) * X (colE w t)) := by
  have hr : ∀ u, ∏ x, xWeight (diagram w (oriented w)) X (markForm w f a)
      (x, rowIdx w (.block t u)) = X (colIdx w (.step t (side w t u))) *
        markForm w f a (colIdx w (.exit t (!(sgn w t ^^ u)))) := fun u => by
    rw [(Equiv.symm_apply_eq _).1 (symm_O_block w (oriented w) t u), prod_xWeight_row,
      show (diagram w (oriented w)).X.symm ((diagram w (oriented w)).O
        (colIdx w (.step t (side w t u)))) = colIdx w (.exit t (!(sgn w t ^^ u))) by
        rw [Equiv.symm_apply_eq, ← (Equiv.symm_apply_eq _).1 (symm_O_block w (oriented w) t u),
          diagram_X]
        simp [rowX, oriented]]
  rw [rowS, rowN, hr, hr, prod_xWeight_col, prod_xWeight_col, ← sum_markForm_block t, colW, colE,
    prevColumn_exit, prevColumn_exit]
  cases sgn w t <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, side, if_true,
      if_false, Bool.false_eq_true] <;>
    ring

namespace IsSkewVertex

section Delete

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin (n + 1) × Fin (n + 1) → DesignedRing w}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ} {col row : Fin (size w) → Fin (n + 1)}
  (h : IsSkewVertex w f a ts W d col row) {t : Fin w.length} (ht : t ∉ ts) {i j : Fin n}
  (hi' : col (colE w t) = i.succ) (hj' : row (rowN w t) = j.succ)

include h ht hi' hj'

/-- The four lines of the block to be deleted. -/
theorem lines_eq : col (colW w t) = i.castSucc ∧ row (rowS w t) = j.castSucc := by
  have h1 := (h.turn t ht).west
  have h2 := (h.turn t ht).south
  rw [hi'] at h1
  rw [hj'] at h2
  simp only [Fin.val_succ, Nat.add_right_cancel_iff] at h1 h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- The rows of the designed grid over the merged ones are those of the block. -/
theorem row_away {y : Fin (size w)} (hy : y ∉ pointRows (blockPoint w t)) :
    row y ≠ j.castSucc ∧ row y ≠ j.succ := by
  obtain ⟨-, hS⟩ := h.lines_eq ht hi' hj'
  constructor <;> intro e
  · exact hy (h.row_inj _ y (rowIdx_block_notMem_of_notMem ht false) (e.trans hS.symm) ▸
      (mem_pointRows_blockPoint w).2 ⟨false, rfl⟩)
  · exact hy (h.row_inj _ y (rowIdx_block_notMem_of_notMem ht true) (e.trans hj'.symm) ▸
      (mem_pointRows_blockPoint w).2 ⟨true, rfl⟩)

/-- The columns of the designed grid over the merged ones are those of the block. -/
theorem col_away {x : Fin (size w)} (hx : x ∉ pointCols (blockPoint w t)) :
    col x ≠ i.castSucc ∧ col x ≠ i.succ := by
  obtain ⟨hW, -⟩ := h.lines_eq ht hi' hj'
  constructor <;> intro e
  · exact hx (h.col_inj _ x (colIdx_exit_notMem_of_notMem ht false) (e.trans hW.symm) ▸
      (mem_pointCols_blockPoint w).2 ⟨false, rfl⟩)
  · exact hx (h.col_inj _ x (colIdx_exit_notMem_of_notMem ht true) (e.trans hi'.symm) ▸
      (mem_pointCols_blockPoint w).2 ⟨true, rfl⟩)

include hw in
/-- The products of the four lines outside the block. -/
theorem rowProd_colProd_block : rowProd (i.succ, j.succ) W j.castSucc =
      X (colIdx w (.step t (lo w t))) ∧
    rowProd (i.succ, j.succ) W j.succ = X (colIdx w (.step t (hi w t))) ∧
    colProd (i.succ, j.succ) W i.castSucc = X (colW w t) ∧
    colProd (i.succ, j.succ) W i.succ = X (colE w t) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht hi' hj'
  have hrow : ∀ u, rowProd (i.succ, j.succ) W (row (rowIdx w (.block t u))) =
      X (colIdx w (.step t (side w t u))) := fun u => by
    have hu : row (rowIdx w (.block t u)) = j.castSucc ∨ row (rowIdx w (.block t u)) = j.succ := by
      cases u <;> [exact Or.inl hS; exact Or.inr hj']
    have key := rowProd_mul_block (a := i) W hu
    rw [← hW, ← hi', h.weight_eq (colW w t) _ (colIdx_exit_notMem_of_notMem ht false)
        (rowIdx_block_notMem_of_notMem ht u), h.weight_eq (colE w t) _
        (colIdx_exit_notMem_of_notMem ht true) (rowIdx_block_notMem_of_notMem ht u),
      h.row_prod _
        (rowIdx_block_notMem_of_notMem ht u), prod_xWeight_block_row] at key
    rw [← hi']
    exact mul_right_cancel₀
      (mul_ne_zero (xWeight_markForm_ne_zero hw _) (xWeight_markForm_ne_zero hw _)) key
  have hcol : ∀ e, colProd (i.succ, j.succ) W (col (colIdx w (.exit t e))) =
      X (colIdx w (.exit t e)) := fun e => by
    have he : col (colIdx w (.exit t e)) = i.castSucc ∨ col (colIdx w (.exit t e)) = i.succ := by
      cases e <;> [exact Or.inl hW; exact Or.inr hi']
    have key := colProd_mul_block (b := j) W he
    rw [← hS, ← hj', h.weight_eq _ (rowS w t) (colIdx_exit_notMem_of_notMem ht e)
        (rowIdx_block_notMem_of_notMem ht false), h.weight_eq _ (rowN w t)
        (colIdx_exit_notMem_of_notMem ht e) (rowIdx_block_notMem_of_notMem ht true),
      h.col_prod _ (colIdx_exit_notMem_of_notMem ht e), prod_xWeight_block_col] at key
    rw [← hj']
    exact mul_right_cancel₀
      (mul_ne_zero (xWeight_markForm_ne_zero hw _) (xWeight_markForm_ne_zero hw _)) key
  have h1 := hrow false
  have h2 := hrow true
  have h3 := hcol false
  have h4 := hcol true
  rw [← rowS, hS, side, if_neg Bool.false_ne_true] at h1
  rw [← rowN, hj', side, if_pos rfl] at h2
  rw [← colW, hW] at h3
  rw [← colE, hi'] at h4
  exact ⟨h1, h2, h3, h4⟩

include hw in
/-- **Deleting one more block.** -/
theorem delete : IsSkewVertex w f a (t :: ts) (update (mergeWeight i j W) (i, j) 1)
    (mergeDegree i j d) (i.predAbove ∘ col) (j.predAbove ∘ row) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht hi' hj'
  obtain ⟨pS, pN, pW, pE⟩ := h.rowProd_colProd_block hw ht hi' hj'
  have hturn : IsTurn d i.castSucc i.succ j.castSucc j.succ := by
    have := h.turn t ht
    rwa [hW, hS, hi', hj'] at this
  have hcentre : mergeDegree i j d (i, j) = 0 := sum_eq_zero fun p hp => if_pos
    ⟨(predAbove_eq_self_iff i _).1 (congrArg Prod.fst (mem_filter.1 hp).2),
      (predAbove_eq_self_iff j _).1 (congrArg Prod.snd (mem_filter.1 hp).2)⟩
  refine
    { crossingless := h.crossingless.mergeDegree hturn
      isHomogeneous := fun q => ?_
      isUnit := fun q hq => ?_
      add_length := by have := h.add_length; rw [List.length_cons]; omega
      nodup := List.nodup_cons.2 ⟨ht, h.nodup⟩
      col_surjective := (Fin.predAbove_surjective i).comp h.col_surjective
      row_surjective := (Fin.predAbove_surjective j).comp h.row_surjective
      col_inj := fun x x' hx e => h.col_inj x x' (fun s hs => hx s (List.mem_cons_of_mem _ hs))
        (eq_of_predAbove_eq_of_ne e (e.trans_ne
          (predAbove_ne_of_ne (h.col_away ht hi' hj' (hx t List.mem_cons_self)))))
      row_inj := fun y y' hy e => h.row_inj y y' (fun s hs => hy s (List.mem_cons_of_mem _ hs))
        (eq_of_predAbove_eq_of_ne e (e.trans_ne
          (predAbove_ne_of_ne (h.row_away ht hi' hj' (hy t List.mem_cons_self)))))
      turn := fun s hs => ?_
      weight_eq := fun x y hx hy => ?_
      row_prod := fun y hy => ?_
      col_prod := fun x hx => ?_
      row_prod_deleted := fun s hs u => ?_
      col_prod_deleted := fun s hs e => ?_
      potential_add := ?_ }
  · by_cases hq : q = (i, j)
    · subst hq
      rw [update_self, hcentre]
      exact MvPolynomial.isHomogeneous_one _ _
    · rw [update_of_ne hq]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun p _ => ?_
      rw [offBlock_succ_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact h.isHomogeneous p
  · by_cases hab : q = (i, j)
    · subst hab
      rw [update_self]
      exact isUnit_one
    · rw [update_of_ne hab]
      refine IsUnit.prod_iff.2 fun p hp => ?_
      have hp0 := sum_eq_zero_iff.1 hq p hp
      rw [offBlock_succ_apply]
      split_ifs at hp0 ⊢
      · exact isUnit_one
      · exact h.isUnit p hp0
  · have hne : s ≠ t := fun e => hs (by simp [e])
    have hs' : s ∉ ts := fun e => hs (List.mem_cons_of_mem _ e)
    have hm : s ∉ [t] := by simpa using hne
    exact (h.turn s hs').mergeDegree
      (h.col_away ht hi' hj' (colIdx_exit_notMem_of_notMem hm false t List.mem_cons_self))
      (h.col_away ht hi' hj' (colIdx_exit_notMem_of_notMem hm true t List.mem_cons_self))
      (h.row_away ht hi' hj' (rowIdx_block_notMem_of_notMem hm false t List.mem_cons_self))
      (h.row_away ht hi' hj' (rowIdx_block_notMem_of_notMem hm true t List.mem_cons_self))
  · rw [Function.comp_apply, Function.comp_apply,
      update_mergeWeight_of_ne W 1 (p := (col x, row y))
        (h.col_away ht hi' hj' (hx t List.mem_cons_self))
        (h.row_away ht hi' hj' (hy t List.mem_cons_self))]
    exact h.weight_eq x y (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      fun s hs => hy s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply, prod_update_mergeWeight_row W 1
      (h.row_away ht hi' hj' (hy t List.mem_cons_self))]
    exact h.row_prod y fun s hs => hy s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply, prod_update_mergeWeight_col W 1
      (h.col_away ht hi' hj' (hx t List.mem_cons_self))]
    exact h.col_prod x fun s hs => hx s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply]
    by_cases hst : s = t
    · subst hst
      have hu : j.predAbove (row (rowIdx w (.block s u))) = j := by
        refine (predAbove_eq_self_iff j _).2 ?_
        cases u <;> [exact Or.inl hS; exact Or.inr hj']
      rw [hu, prod_update_mergeWeight_row_self, pS, pN, one_mul]
    · rw [prod_update_mergeWeight_row W 1 (h.row_away ht hi' hj'
        (rowIdx_block_notMem_of_notMem (ts := [t]) (by simpa using hst) u t List.mem_cons_self))]
      exact h.row_prod_deleted s ((List.mem_cons.1 hs).resolve_left hst) u
  · rw [Function.comp_apply]
    by_cases hst : s = t
    · subst hst
      have hu : i.predAbove (col (colIdx w (.exit s e))) = i := by
        refine (predAbove_eq_self_iff i _).2 ?_
        cases e <;> [exact Or.inl hW; exact Or.inr hi']
      rw [hu, prod_update_mergeWeight_col_self, pW, pE, one_mul]
    · rw [prod_update_mergeWeight_col W 1 (h.col_away ht hi' hj'
        (colIdx_exit_notMem_of_notMem (ts := [t]) (by simpa using hst) e t List.mem_cons_self))]
      exact h.col_prod_deleted s ((List.mem_cons.1 hs).resolve_left hst) e
  · have hpot := potential_update_mergeWeight (a := i) (b := j) W 1
    rw [pS, pN, pW, pE, ← hW, ← hS, ← hi', ← hj'] at hpot
    rw [h.row_prod (rowS w t) (rowIdx_block_notMem_of_notMem ht false),
      h.row_prod (rowN w t) (rowIdx_block_notMem_of_notMem ht true),
      h.col_prod (colW w t) (colIdx_exit_notMem_of_notMem ht false),
      h.col_prod (colE w t) (colIdx_exit_notMem_of_notMem ht true)] at hpot
    have hbl := sum_prod_xWeight_block (f := f) (a := a) t
    have hold := h.potential_add
    simp only [skewPairs, List.map_cons, List.sum_cons, CharTwo.sub_eq_add, one_mul] at hold hpot ⊢
    linear_combination hold - hpot - hbl -
      CharTwo.add_self_eq_zero (X (colW w t) * X (colE w t) : DesignedRing w) -
      CharTwo.add_self_eq_zero
        (X (colIdx w (.step t (hi w t))) * X (colIdx w (.step t (lo w t))) : DesignedRing w)

end Delete

section Relations

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin n × Fin n → DesignedRing w} {d : Fin n × Fin n → ℕ}
  {col row : Fin (size w) → Fin n} (h : IsSkewVertex w f a ts W d col row)

include h hw in
/-- **A relation away from the deleted blocks**: two columns following one another. -/
theorem add_mem_relationIdeal {c : Fin (size w)}
    (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    X (prevColumn w c) + X c ∈ relationIdeal W := by
  set D := diagram w (oriented w) with hD
  set y := D.X c with hy'
  have hy : ∀ t ∈ ts, y ∉ pointRows (blockPoint w t) := fun t ht hX =>
    hc t ht (mem_pointCols_of_diagram_X w _ t hX)
  have hF : markForm w f a c ≠ 0 := fun e => by
    simpa [e] using eval_markForm hw c
  have hmul : markForm w f a c * potentialDerivative W (col c, row y) =
      markForm w f a c * (X (prevColumn w c) + X c) := by
    conv_lhs => rw [← xWeight_X D X (markForm w f a) c, ← hy', ← h.weight_eq c y hc hy]
    rw [mul_potentialDerivative, h.row_prod y hy, h.col_prod c hc, prod_xWeight_col]
    have hrow := prod_xWeight_row D X (markForm w f a) (D.O.symm y)
    rw [Equiv.apply_symm_apply] at hrow
    rw [hrow, hy', Equiv.symm_apply_apply, CharTwo.sub_eq_add]
    show X (prevColumn w c) * _ + _ = _
    ring
  rw [← mul_left_cancel₀ hF hmul]
  exact potentialDerivative_mem_relationIdeal W _

variable {B : Type*} [CommRing B] (ψ : DesignedRing w →+* B)
  (hnext : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
    ψ (X (prevColumn w c)) = ψ (X c))
  (hform : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) → ψ (markForm w f a c) = ψ (X c))

include h hnext hform in
/-- **The rows in a ring where following columns agree**: squares. -/
theorem map_prod_row (hin : ∀ t ∈ ts, ψ (X (colIdx w (.step t (lo w t)))) =
      ψ (X (colIdx w (.step t (hi w t))))) (b : Fin (size w)) :
    ψ (∏ x, W (x, row ((diagram w (oriented w)).O b))) = ψ (X b) ^ 2 := by
  by_cases hy : ∀ t ∈ ts, (diagram w (oriented w)).O b ∉ pointRows (blockPoint w t)
  · rw [h.row_prod _ hy, prod_xWeight_row]
    set c := (diagram w (oriented w)).X.symm ((diagram w (oriented w)).O b) with hc
    have hXc : (diagram w (oriented w)).X c = (diagram w (oriented w)).O b :=
      Equiv.apply_symm_apply _ _
    have hout : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t) := fun t ht hcol => by
      obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hcol
      exact hy t ht (hXc ▸ he ▸ diagram_X_exit_mem w (oriented w) t e)
    have hn := hnext c hout
    rw [prevColumn, hXc, Equiv.symm_apply_apply] at hn
    rw [map_mul, hform c hout, ← hn, sq]
  · push Not at hy
    obtain ⟨t, ht, hmem⟩ := hy
    obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 hmem
    have hb : b = colIdx w (.step t (side w t u)) := by
      rw [← symm_O_block w (oriented w) t u, ← hu, Equiv.symm_apply_apply]
    rw [hu, h.row_prod_deleted t ht u, map_mul, hb]
    cases u <;> simp only [side, Bool.false_eq_true, if_false, if_true] <;> rw [hin t ht] <;> ring

include h hform in
/-- **The columns in a ring where following columns agree**: squares. -/
theorem map_prod_col (hgo : ∀ t ∈ ts, ψ (X (colW w t)) = ψ (X (colE w t))) (c : Fin (size w)) :
    ψ (∏ y, W (col c, y)) = ψ (X c) ^ 2 := by
  by_cases hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)
  · rw [h.col_prod _ hc, prod_xWeight_col, map_mul, hform c hc, sq]
  · push Not at hc
    obtain ⟨t, ht, hmem⟩ := hc
    obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hmem
    rw [he, h.col_prod_deleted t ht e, map_mul]
    cases e <;> [rw [← colW]; rw [← colE]] <;> rw [hgo t ht] <;> ring

variable {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)
  (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)

include hpos hts in
/-- Following columns away from the deleted blocks lie on one circle. -/
theorem circleHom_next {c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    circleHom w v s (X (prevColumn w c)) = circleHom w v s (X c) := by
  by_cases hb : ∃ t, c ∈ pointCols (blockPoint w t)
  · obtain ⟨t, hmem⟩ := hb
    obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hmem
    have hr : smoothingChoice w v hv s t = true :=
      Bool.eq_true_of_not_eq_false fun hf => hc t ((hts t).2 hf) hmem
    rw [prevColumn_exit]
    exact circleHom_oriented w v hv hpos hr e
  · push Not at hb
    refine circleHom_outside w v hv hpos (fun t => ⟨fun e => hb t ?_, fun e => hb t ?_⟩) ?_
    · exact (mem_pointCols_blockPoint w).2 ⟨false, e⟩
    · exact (mem_pointCols_blockPoint w).2 ⟨true, e⟩
    · have hX := diagram_X_eq_of_notMem w (oriented w) (crossings w) (c := (colIdx w).symm c)
        (i := (diagram w (oriented w)).X c) (by simpa using fun t ht => absurd ht (hb t))
        (by simp)
      simp only [OrderIso.apply_symm_apply] at hX
      rw [← hX]
      exact Equiv.apply_symm_apply (diagram w (oriented w)).O _

include hw hpos hts in
/-- The relations and the forms of the deleted blocks go to zero. -/
theorem circleHom_relation : (∀ i, circleHom w v s (skewRelation w i) = 0) ∧
    ∀ t ∈ ts, circleHom w v s (a t) = 0 := by
  have hT : ∀ t, circleHom w v s (blockSum w t) = 0 := fun t => by
    rw [blockSum, map_add, map_add, map_add]
    by_cases ht : t ∈ ts
    · rw [circleHom_incoming w v hv hpos ((hts t).1 ht),
        circleHom_outgoing w v hv hpos ((hts t).1 ht), CharTwo.add_self_eq_zero, zero_add,
        CharTwo.add_self_eq_zero]
    · have h1 := circleHom_next hv hpos s hts (c := colIdx w (.exit t false))
        (colIdx_exit_notMem_of_notMem ht false)
      have h2 := circleHom_next hv hpos s hts (c := colIdx w (.exit t true))
        (colIdx_exit_notMem_of_notMem ht true)
      rw [prevColumn_exit] at h1 h2
      cases hb : sgn w t <;>
        simp only [hb, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, side,
          if_true, if_false, Bool.false_eq_true] at h1 h2 <;>
        simp only [colW, colE, ← h1, ← h2] <;>
        linear_combination CharTwo.add_self_eq_zero
          (circleHom w v s (X (colIdx w (.step t (hi w t)))) +
            circleHom w v s (X (colIdx w (.step t (lo w t)))))
  have hR : ∀ i, circleHom w v s (skewRelation w i) = 0 := by
    rintro (c | t)
    · show circleHom w v s (X (prevColumn w c.1) + X c.1) = 0
      rw [map_add, circleHom_next hv hpos s hts fun t _ => c.2 t, CharTwo.add_self_eq_zero]
    · exact hT t
  refine ⟨hR, fun t ht => ?_⟩
  have hmem := (Submodule.span_le (p := LinearMap.ker (circleHom w v s).toLinearMap)).2
    (Set.range_subset_iff.2 hR) (hw.a_mem t)
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_add,
    circleHom_incoming w v hv hpos ((hts t).1 ht)] at hmem
  rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hmem

include hw hpos hts in
/-- The weights at the `X`s go to the circles of their columns. -/
theorem circleHom_markForm {c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    circleHom w v s (markForm w f a c) = circleHom w v s (X c) := by
  have := markForm_add_X_mem hw (I := RingHom.ker (circleHom w v s).toRingHom) (c := c)
    (fun i => (circleHom_relation hw hv hpos s hts).1 i)
    (by simp [RingHom.mem_ker, circleHom_next hv hpos s hts hc, CharTwo.add_self_eq_zero])
  rwa [RingHom.mem_ker, map_add, CharTwo.add_eq_zero] at this

include h hw hpos hts in
/-- The products of the lines go to the squares of the circles. -/
theorem circleHom_prod (b c : Fin (size w)) :
    circleHom w v s (∏ x, W (x, row ((diagram w (oriented w)).O b))) =
        X ((Braid.closureDiagram v).circleOf s (colArc w v b)) ^ 2 ∧
      circleHom w v s (∏ y, W (col c, y)) =
        X ((Braid.closureDiagram v).circleOf s (colArc w v c)) ^ 2 := by
  have hn := fun c => circleHom_next hv hpos s hts (c := c)
  have hf := fun c => circleHom_markForm hw hv hpos s hts (c := c)
  have h1 := h.map_prod_row (circleHom w v s).toRingHom hn hf
    (fun t ht => circleHom_incoming w v hv hpos ((hts t).1 ht)) b
  have h2 := h.map_prod_col (circleHom w v s).toRingHom hf
    (fun t ht => circleHom_outgoing w v hv hpos ((hts t).1 ht)) c
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, circleHom_X] at h1 h2
  exact ⟨h1, h2⟩

include h hw hpos hts in
/-- A weight divides the squares of the circles of its row and of its column. -/
theorem circleHom_dvd (b c : Fin (size w)) :
    circleHom w v s (W (col c, row ((diagram w (oriented w)).O b))) ∣
        X ((Braid.closureDiagram v).circleOf s (colArc w v b)) ^ 2 ∧
      circleHom w v s (W (col c, row ((diagram w (oriented w)).O b))) ∣
        X ((Braid.closureDiagram v).circleOf s (colArc w v c)) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.circleHom_prod hw hv hpos s hts b c
  rw [← h1, ← h2]
  exact ⟨map_dvd _ (dvd_prod_of_mem (fun x => W (x, _)) (mem_univ (col c))),
    map_dvd _ (dvd_prod_of_mem (fun y => W (col c, y)) (mem_univ _))⟩

include h hw hpos hts in
/-- The image of a weight is not zero. -/
theorem circleHom_weight_ne_zero (p : Fin n × Fin n) : circleHom w v s (W p) ≠ 0 := by
  obtain ⟨c, hc⟩ := h.col_surjective p.1
  obtain ⟨y, hy⟩ := h.row_surjective p.2
  have hd := (h.circleHom_dvd hw hv hpos s hts ((diagram w (oriented w)).O.symm y) c).2
  rw [hc, Equiv.apply_symm_apply, hy] at hd
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hd

include h hw hpos hts in
/-- **No weight of degree one lies in the ideal of the squares.** -/
theorem circleHom_weight_notMem (p : Fin n × Fin n) (hp : d p = 1) :
    circleHom w v s (W p) ∉ squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s) := fun hmem =>
  h.circleHom_weight_ne_zero hw hv hpos s hts p (linear_eq_zero_of_mem
    (by
      have := (h.isHomogeneous p).rename_isHomogeneous
        (f := fun i => (Braid.closureDiagram v).circleOf s (colArc w v i))
      rwa [hp] at this) hmem)

include h hw hpos hts in
/-- The derivatives of the potential go to the ideal of the squares. -/
theorem relationIdeal_le :
    relationIdeal W ≤
      (squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s)).comap (circleHom w v s) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨c, hc⟩ := h.col_surjective p.1
  obtain ⟨y, hy⟩ := h.row_surjective p.2
  obtain ⟨hr, hk⟩ := h.circleHom_dvd hw hv hpos s hts ((diagram w (oriented w)).O.symm y) c
  obtain ⟨h1, h2⟩ := h.circleHom_prod hw hv hpos s hts ((diagram w (oriented w)).O.symm y) c
  rw [hc, Equiv.apply_symm_apply, hy, Prod.mk.eta] at hr hk
  rw [hc] at h2
  rw [Equiv.apply_symm_apply, hy] at h1
  have hprod : circleHom w v s (W p) * circleHom w v s (potentialDerivative W p) = _ :=
    ((map_mul _ _ _).symm.trans (congrArg _ (mul_potentialDerivative W p))).trans
      ((map_sub _ _ _).trans (congrArg₂ (· - ·) h1 h2))
  rw [SetLike.mem_coe, Ideal.mem_comap]
  set r := (Braid.closureDiagram v).circleOf s (colArc w v ((diagram w (oriented w)).O.symm y))
  set k := (Braid.closureDiagram v).circleOf s (colArc w v c)
  by_cases hu : IsUnit (circleHom w v s (W p))
  · refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
    rw [hprod]
    exact sq_sub_sq_mem r k
  · -- a weight of positive degree divides the squares of two circles only if they are one
    rw [dvd_prime_pow (MvPolynomial.X_prime (i := r))] at hr
    obtain ⟨i, -, hi⟩ := hr
    obtain rfl | hi0 := Nat.eq_zero_or_pos i
    · exact absurd (hi.isUnit_iff.2 (by simp)) hu
    have hrk : r = k := by
      rw [← MvPolynomial.X_dvd_X (R := ZMod 2)]
      exact (MvPolynomial.X_prime (i := r)).dvd_of_dvd_pow
        (((dvd_pow_self _ hi0.ne').trans hi.symm.dvd).trans hk)
    rw [hrk, sub_self, mul_eq_zero] at hprod
    rw [hprod.resolve_left (h.circleHom_weight_ne_zero hw hv hpos s hts p)]
    exact Ideal.zero_mem _

include h hw hpos hts in
/-- **The pairs and the relations generate the kernel** of the algebra of the circles. -/
theorem span_sup_relationIdeal :
    Ideal.span {x | ∃ p ∈ skewPairs w a ts, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal W =
      (squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s)).comap (circleHom w v s) := by
  refine le_antisymm (sup_le (Ideal.span_le.2 ?_) (h.relationIdeal_le hw hv hpos s hts)) ?_
  · rintro x ⟨p, hp, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hR, ha⟩ := circleHom_relation hw hv hpos s hts
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hx with rfl | rfl
    · rw [ha t ht]
      exact Ideal.zero_mem _
    · rw [show circleHom w v s (blockSum w t) = 0 from hR (.inr t)]
      exact Ideal.zero_mem _
  set I := Ideal.span {x | ∃ p ∈ skewPairs w a ts, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal W
  have hnx : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
      X (prevColumn w c) + X c ∈ I := fun c hc =>
    Ideal.mem_sup_right (h.add_mem_relationIdeal hw hc)
  have hpair : ∀ t ∈ ts, a t ∈ I ∧ blockSum w t ∈ I := fun t ht => by
    constructor <;> refine Ideal.mem_sup_left (Ideal.subset_span ⟨_,
      List.mem_map_of_mem ht, ?_⟩)
    exacts [Or.inl rfl, Or.inr rfl]
  have hR : ∀ i, skewRelation w i ∈ I := by
    rintro (c | t)
    · exact hnx c.1 fun t _ => c.2 t
    · by_cases ht : t ∈ ts
      · exact (hpair t ht).2
      have h1 := hnx _ (colIdx_exit_notMem_of_notMem ht false)
      have h2 := hnx _ (colIdx_exit_notMem_of_notMem ht true)
      rw [prevColumn_exit] at h1 h2
      convert add_mem h1 h2 using 1
      show blockSum w t = _
      cases sgn w t <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, side,
          if_true, if_false, Bool.false_eq_true, blockSum, colW, colE] <;>
        ring
  have hin : ∀ t ∈ ts, X (colIdx w (.step t (lo w t))) + X (colIdx w (.step t (hi w t))) ∈ I :=
      fun t ht => by
    have hle := (Submodule.span_le (p := I.restrictScalars (ZMod 2))).2
      (Set.range_subset_iff.2 hR) (hw.a_mem t)
    have := add_mem (show _ ∈ I from hle) (hpair t ht).1
    rwa [add_right_comm (a t), add_comm _ (a t), add_assoc (a t), CharTwo.add_cancel_left] at this
  have hgo : ∀ t ∈ ts, X (colW w t) + X (colE w t) ∈ I := fun t ht => by
    convert add_mem (hpair t ht).2 (hin t ht) using 1
    rw [blockSum]
    linear_combination -
      CharTwo.add_self_eq_zero (X (colIdx w (.step t (hi w t))) : DesignedRing w) -
      CharTwo.add_self_eq_zero (X (colIdx w (.step t (lo w t))) : DesignedRing w)
  refine comap_squareIdeal_le_of_joins w v hv hpos s (fun b c hc e => ?_) (fun t e hr => ?_)
    (fun t hr => hin t ((hts t).2 hr)) (fun t hr => hgo t ((hts t).2 hr)) fun b c => ?_
  · have hmem : ∀ t, c ∉ pointCols (blockPoint w t) := fun t ht => by
      obtain ⟨e', rfl⟩ := (mem_pointCols_blockPoint w).1 ht
      cases e'
      · exact (hc t).1 rfl
      · exact (hc t).2 rfl
    have hX := diagram_X_eq_of_notMem w (oriented w) (crossings w) (c := (colIdx w).symm c)
      (i := (diagram w (oriented w)).X c) (by simpa using fun t ht => absurd ht (hmem t))
      (by simp)
    simp only [OrderIso.apply_symm_apply] at hX
    have := hnx c fun t _ => hmem t
    rwa [prevColumn, hX, ← e,
      show (diagram w (crossings w)).O = (diagram w (oriented w)).O from rfl,
      Equiv.symm_apply_apply] at this
  · have ht : t ∉ ts := fun ht => by simp [(hts t).1 ht] at hr
    have := hnx (colIdx w (.exit t e)) (colIdx_exit_notMem_of_notMem ht e)
    rwa [prevColumn_exit] at this
  · let q := Ideal.Quotient.mk I
    have hq : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
        q (X (prevColumn w c)) = q (X c) := fun c hc => Ideal.Quotient.eq.2 (by
      rw [CharTwo.sub_eq_add]; exact hnx c hc)
    have hqf : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
        q (markForm w f a c) = q (X c) := fun c hc => Ideal.Quotient.eq.2 (by
      rw [CharTwo.sub_eq_add]; exact markForm_add_X_mem hw hR (hnx c hc))
    have hq1 : ∀ t ∈ ts, q (X (colIdx w (.step t (lo w t)))) =
        q (X (colIdx w (.step t (hi w t)))) := fun t ht => Ideal.Quotient.eq.2 (by
      rw [CharTwo.sub_eq_add]; exact hin t ht)
    have key : ∀ b x, q (∏ i, W (i, row ((diagram w (oriented w)).O b))) =
        q (∏ i, W (col x, i)) := fun b x => by
      refine Ideal.Quotient.eq.2 ?_
      rw [← mul_potentialDerivative W (col x, row ((diagram w (oriented w)).O b))]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (potentialDerivative_mem_relationIdeal W _))
    refine Ideal.Quotient.eq.1 ?_
    rw [map_pow, map_pow, ← h.map_prod_row q hq hqf hq1 b, ← h.map_prod_row q hq hqf hq1 c,
      key b b, key c b]

end Relations

section Homology

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin (n + 1) × Fin (n + 1) → DesignedRing w}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ} {col row : Fin (size w) → Fin (n + 1)}
  (h : IsSkewVertex w f a ts W d col row)
  {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)
  (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)

include h hw hpos hts in
/-- **The homology at a vertex of the unoriented cube**: the algebra of the circles of the state,
with the degree of a generator. -/
theorem exists_hasPairsHomology (S : SignAssignment (n + 1)) (A : ℤ) :
    ∃ e : ℤ, 8 * e = 8 * A - markOffset d +
        8 * ((Fintype.card ((Braid.closureDiagram v).Circle s) : ℤ) - 2) ∧
      HasPairsHomology (skewPairs w a ts) (weightedBoundary S W)
        (stateDegreeProj fun x => markGrading d x + A) ⊥
        ((squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s)).comap (circleHom w v s)) e := by
  classical
  obtain ⟨c, -⟩ := h.col_surjective 0
  have : Nonempty ((Braid.closureDiagram v).Circle s) :=
    ⟨(Braid.closureDiagram v).circleOf s (colArc w v c)⟩
  have hdeg : ∀ p ∈ skewPairs w a ts, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i) := by
    intro p hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨1, by omega, rfl, hw.isHomogeneous_a t,
      skewRelations_le (Submodule.subset_span ⟨.inr t, rfl⟩)⟩
  obtain ⟨e, he, hH⟩ := exists_hasPairsHomology_crossingless_field (circleHom w v s)
    (isHomogeneous_circleHom_X w v s) (circleHom_surjective w v hv s) n h.crossingless W S
    h.isHomogeneous h.isUnit hdeg
    (by rw [skewPairs, List.length_map, Fintype.card_fin]; have := h.add_length; omega)
    h.potential_add (h.span_sup_relationIdeal hw hv hpos s hts)
    (h.circleHom_weight_notMem hw hv hpos s hts) A
  refine ⟨e, ?_, hH⟩
  have h0 : ((skewPairs w a ts).map fun p => p.2.2 - 1).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
      simp
  rw [h0, add_zero] at he
  exact he

end Homology

end IsSkewVertex

end FarTopology.KH

end
