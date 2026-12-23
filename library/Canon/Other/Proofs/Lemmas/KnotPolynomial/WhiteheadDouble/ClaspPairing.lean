import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Entry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTrace

/-!
# Turns of parallel strands

Nested turns of `m` parallel strands in the two-letter model of the bracket. On the tensor power of
the fundamental module they pair opposite weights, are inverse to each other, and turn the raising
and the lowering operator into minus their antipodes.

## Main results

* `Canon.WhiteheadDouble.isTurnPair_tensorPower`
-/

noncomputable section

open Matrix Finset Function
open scoped Kronecker

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] (A : Kˣ) {m : ℕ}

/-- The sign of a letter. -/
abbrev letterSign (b : Bool) : ℤ := if b then 1 else -1

/-- The form of one turn above. -/
def aboveForm : Bool → Bool → K
  | true, false => 1
  | false, true => -((A⁻¹ : Kˣ) : K) ^ 2
  | _, _ => 0

/-- The form of one turn below. -/
def belowForm : Bool → Bool → K
  | false, true => 1
  | true, false => -(A : K) ^ 2
  | _, _ => 0

/-- Nested turns above `m` parallel strands. -/
def aboveTurns (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) K :=
  of fun p q => ∏ i, aboveForm A (p i) (q i.rev)

/-- Nested turns below `m` parallel strands. -/
def belowTurns (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) K :=
  of fun p q => ∏ i, belowForm A (p i) (q i.rev)

theorem aboveTurns_apply (p q : Fin m → Bool) :
    aboveTurns A m p q = ∏ i, aboveForm A (p i) (q i.rev) := rfl

theorem belowTurns_apply (p q : Fin m → Bool) :
    belowTurns A m p q = ∏ i, belowForm A (p i) (q i.rev) := rfl

/-- The word read from the other side with opposite letters. -/
def opposite (p : Fin m → Bool) : Fin m → Bool := fun i => !(p i.rev)

theorem opposite_opposite (p : Fin m → Bool) : opposite (opposite p) = p := by
  funext i; simp [opposite]

theorem eq_opposite_of_aboveTurns_ne_zero {p q : Fin m → Bool} (h : aboveTurns A m p q ≠ 0) :
    q = opposite p := by
  funext i
  have hi : aboveForm A (p i.rev) (q i) ≠ 0 := fun h0 =>
    h (prod_eq_zero (mem_univ i.rev) (by rwa [Fin.rev_rev]))
  show q i = !(p i.rev)
  revert hi
  cases p i.rev <;> cases q i <;> simp [aboveForm]

theorem eq_opposite_of_belowTurns_ne_zero {p q : Fin m → Bool} (h : belowTurns A m p q ≠ 0) :
    p = opposite q := by
  funext i
  have hi : belowForm A (p i) (q i.rev) ≠ 0 := fun h0 => h (prod_eq_zero (mem_univ i) h0)
  show p i = !(q i.rev)
  revert hi
  cases p i <;> cases q i.rev <;> simp [belowForm]

theorem wordWeight_opposite (p : Fin m → Bool) : wordWeight (opposite p) = -wordWeight p := by
  rw [wordWeight, wordWeight, ← sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [opposite, Fin.revPerm_apply]
  rcases Bool.eq_false_or_eq_true (p i.rev) with h | h <;> simp [h]

/-- An operator between two turns, entry by entry. -/
theorem turn_apply (X : Matrix (Fin m → Bool) (Fin m → Bool) K) (x y : Fin m → Bool) :
    (aboveTurns A m * Xᵀ * belowTurns A m) x y =
      (∏ i, aboveForm A (x i) (!x i)) * X (opposite y) (opposite x) *
        ∏ i, belowForm A (!y i) (y i) := by
  rw [Matrix.mul_apply, sum_eq_single (opposite y) (fun z _ hz => ?_) (by simp), Matrix.mul_apply,
    sum_eq_single (opposite x) (fun z _ hz => ?_) (by simp)]
  · rw [transpose_apply, aboveTurns_apply, belowTurns_apply]
    refine congrArg₂ (· * ·) (congrArg (· * _) (prod_congr rfl fun i _ => ?_))
      (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_)
    · simp [opposite]
    · simp [opposite]
  · by_contra h
    exact hz (eq_opposite_of_aboveTurns_ne_zero A (left_ne_zero_of_mul h))
  · by_contra h
    exact hz (eq_opposite_of_belowTurns_ne_zero A (right_ne_zero_of_mul h))

/-- The raising operator of a tensor power, entry by entry. -/
theorem tensorPower_raise_apply : ∀ (m : ℕ) (w' w : Fin m → Bool),
    (tensorPower A m).raise w' w = ∑ i, if w i = false ∧ w' = update w i true then
      ((A ^ (-2 * ∑ i' ∈ Iio i, letterSign (w i')) : Kˣ) : K) else 0
  | 0, w', w => by simp [tensorPower]
  | m + 1, w', w => by
    rw [Fin.sum_univ_succ]
    have hmul : ∀ (f : Fin m → K) (c : K), c * ∑ i, f i = ∑ i, c * f i := fun f c => mul_sum _ _ _
    have hs : ∀ i : Fin m, ∑ i' ∈ Iio i.succ, letterSign (w i') =
        letterSign (w 0) + ∑ i' ∈ Iio i, letterSign (Fin.tail w i') := fun i => by
      rw [show Iio i.succ = insert 0 ((Iio i).map (Fin.succEmb m)) by
        ext z; cases z using Fin.cases <;> simp]
      rw [sum_insert (by simp), sum_map]
      rfl
    obtain ⟨a', x', rfl⟩ : ∃ a x, w' = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w').symm⟩
    obtain ⟨a, x, rfl⟩ : ∃ a x, w = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w).symm⟩
    have e : ∀ (a : Bool) (x : Fin m → Bool), (consWord m).symm (Fin.cons a x) = (a, x) :=
      fun a x => (consWord m).symm_apply_apply (a, x)
    simp only [tensorPower, WeightModule.reindex, tensor, Matrix.submatrix_apply, e,
      Matrix.add_apply, kroneckerMap_apply, tensorPower_raise_apply m, weightPow, hs,
      diagonal_apply, Matrix.one_apply, hmul]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
      Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_inj]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · cases a <;> cases a' <;> by_cases hx : x' = x <;> simp [fundamental, hx,
          show Iio (0 : Fin (m + 1)) = ∅ by ext; simp]
    · by_cases ha : a' = a
      · subst ha
        simp only [true_and, if_true, mul_ite, mul_zero]
        refine if_congr Iff.rfl ?_ rfl
        rw [← Units.val_mul, ← zpow_add, mul_add]
        congr 3
      · simp [ha]

/-- The lowering operator of a tensor power, entry by entry. -/
theorem tensorPower_lower_apply : ∀ (m : ℕ) (w' w : Fin m → Bool),
    (tensorPower A m).lower w' w = ∑ i, if w i = true ∧ w' = update w i false then
      ((A ^ (2 * ∑ i' ∈ Ioi i, letterSign (w i')) : Kˣ) : K) else 0
  | 0, w', w => by simp [tensorPower]
  | m + 1, w', w => by
    rw [Fin.sum_univ_succ]
    have hmul : ∀ (f : Fin m → K) (c : K), c * ∑ i, f i = ∑ i, c * f i := fun f c => mul_sum _ _ _
    have hs : ∀ i : Fin m, ∑ i' ∈ Ioi i.succ, letterSign (w i') =
        ∑ i' ∈ Ioi i, letterSign (Fin.tail w i') := fun i => by
      rw [← Fin.map_succEmb_Ioi, sum_map]
      rfl
    have h0 : ∑ i' ∈ Ioi (0 : Fin (m + 1)), letterSign (w i') =
        wordWeight (Fin.tail w) := by
      rw [Fin.Ioi_zero_eq_map, sum_map]
      rfl
    obtain ⟨a', x', rfl⟩ : ∃ a x, w' = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w').symm⟩
    obtain ⟨a, x, rfl⟩ : ∃ a x, w = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w).symm⟩
    have e : ∀ (a : Bool) (x : Fin m → Bool), (consWord m).symm (Fin.cons a x) = (a, x) :=
      fun a x => (consWord m).symm_apply_apply (a, x)
    simp only [tensorPower, WeightModule.reindex, tensor, Matrix.submatrix_apply, e,
      Matrix.add_apply, kroneckerMap_apply, tensorPower_lower_apply m, weightPow, hs, h0,
      diagonal_apply, Matrix.one_apply, hmul]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
      Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_inj]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · cases a <;> cases a' <;> by_cases hx : x' = x <;>
        simp [fundamental, hx, wt_tensorPower]
    · by_cases ha : a' = a
      · subst ha
        simp only [true_and, if_true, one_mul]
      · simp [ha]

theorem letterSign_not (b : Bool) : letterSign (!b) = -letterSign b := by cases b <;> rfl

theorem opposite_update_iff {x y : Fin m → Bool} {r : Fin m} {b : Bool} :
    (opposite x r.rev = (!b) ∧ opposite y = update (opposite x) r.rev b) ↔
      (y r = (!b) ∧ x = update y r b) := by
  constructor <;> rintro ⟨h1, h2⟩
  · have hy : ∀ i, y i = if i = r then !b else x i := fun i => by
      have := congrFun h2 i.rev
      simp only [opposite, Fin.rev_rev, update_apply, Fin.rev_inj] at this
      split_ifs at this ⊢ with hi <;>
        simpa using congrArg (fun z => !z) this
    refine ⟨by simpa using hy r, funext fun i => ?_⟩
    simp only [opposite, Fin.rev_rev, Bool.not_inj_iff] at h1
    by_cases hi : i = r
    · subst hi; simp [h1]
    · simp [hy i, hi]
  · subst h2
    refine ⟨by simp [opposite], funext fun i => ?_⟩
    by_cases hi : i = r.rev
    · subst hi; simp [opposite, h1]
    · have : i.rev ≠ r := fun e => hi (by rw [← e, Fin.rev_rev])
      simp [opposite, update_of_ne hi, update_of_ne this]

theorem prod_forms_update {x y : Fin m → Bool} {r : Fin m} (hne : ∀ i ≠ r, x i = y i) :
    (∏ i, aboveForm A (x i) (!x i)) * ∏ i, belowForm A (!y i) (y i) =
      aboveForm A (x r) (!x r) * belowForm A (!y r) (y r) := by
  rw [← prod_mul_distrib, prod_eq_single r (fun i _ hi => ?_) (by simp)]
  rw [hne i hi]
  cases y i <;> simp [aboveForm, belowForm]

theorem sum_opposite_eq (x : Fin m → Bool) (S : Finset (Fin m)) :
    ∑ i ∈ S.map Fin.revPerm.toEmbedding, letterSign (opposite x i) =
      -∑ i ∈ S, letterSign (x i) := by
  rw [sum_map, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by simp [opposite, letterSign_not]

theorem turn_raise : aboveTurns A m * (tensorPower A m).raiseᵀ * belowTurns A m =
    -((tensorPower A m).weightPow A 2 * (tensorPower A m).raise) := by
  ext x y
  rw [turn_apply, Matrix.neg_apply, weightPow, diagonal_mul, tensorPower_raise_apply,
    tensorPower_raise_apply, wt_tensorPower, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  obtain ⟨r, rfl⟩ : ∃ r, r.rev = i := ⟨i.rev, Fin.rev_rev i⟩
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hiff := opposite_update_iff (x := x) (y := y) (r := r) (b := true)
  simp only [Bool.not_true] at hiff
  by_cases h : y r = false ∧ x = update y r true
  · rw [if_pos (hiff.2 h), if_pos h]
    obtain ⟨hy, hx⟩ := h
    rw [mul_right_comm, prod_forms_update A fun i hi => by rw [hx, update_of_ne hi]]
    rw [show x r = true by simp [hx], hy]
    have hsum : ∑ i' ∈ Iio r.rev, letterSign (opposite x i') =
        -∑ i ∈ Ioi r, letterSign (x i) := by
      rw [← sum_opposite_eq]
      congr 1
      ext z
      obtain ⟨z, rfl⟩ := Fin.rev_surjective z
      simp
    have hsplit : wordWeight x = ∑ i' ∈ Iio r, letterSign (y i') + 1 +
        ∑ i ∈ Ioi r, letterSign (x i) := by
      have hu : (univ : Finset (Fin m)) = Iio r ∪ {r} ∪ Ioi r := by
        ext z; simp; omega
      rw [wordWeight, hu, sum_union, sum_union, sum_singleton, show x r = true by simp [hx]]
      · refine congrArg (· + _) (congrArg (· + _) (sum_congr rfl fun i hi => ?_))
        rw [hx, update_of_ne (mem_Iio.1 hi).ne]
      · simp
      · exact disjoint_left.2 fun z hz hz' => by simp at hz hz'; omega
    rw [hsum]
    simp only [aboveForm, belowForm, Bool.not_true, Bool.not_false, one_mul]
    rw [← Units.val_pow_eq_pow_val, neg_mul, ← Units.val_mul, ← Units.val_mul, neg_inj]
    congr 1
    rw [← zpow_natCast A 2, ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    linarith [hsplit]
  · rw [if_neg fun h' => h (hiff.1 h'), if_neg h]
    simp

theorem turn_lower : aboveTurns A m * (tensorPower A m).lowerᵀ * belowTurns A m =
    -((tensorPower A m).lower * (tensorPower A m).weightPow A (-2)) := by
  ext x y
  rw [turn_apply, Matrix.neg_apply, weightPow, mul_diagonal, tensorPower_lower_apply,
    tensorPower_lower_apply, wt_tensorPower, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  obtain ⟨r, rfl⟩ : ∃ r, r.rev = i := ⟨i.rev, Fin.rev_rev i⟩
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hiff := opposite_update_iff (x := x) (y := y) (r := r) (b := false)
  simp only [Bool.not_false] at hiff
  by_cases h : y r = true ∧ x = update y r false
  · rw [if_pos (hiff.2 h), if_pos h]
    obtain ⟨hy, hx⟩ := h
    rw [mul_right_comm, prod_forms_update A fun i hi => by rw [hx, update_of_ne hi]]
    rw [show x r = false by simp [hx], hy]
    have hsum : ∑ i' ∈ Ioi r.rev, letterSign (opposite x i') =
        -∑ i ∈ Iio r, letterSign (x i) := by
      rw [← sum_opposite_eq]
      congr 1
      ext z
      obtain ⟨z, rfl⟩ := Fin.rev_surjective z
      simp
    have hsplit : wordWeight y = ∑ i ∈ Iio r, letterSign (x i) + 1 +
        ∑ i' ∈ Ioi r, letterSign (y i') := by
      have hu : (univ : Finset (Fin m)) = Iio r ∪ {r} ∪ Ioi r := by
        ext z; simp; omega
      rw [wordWeight, hu, sum_union, sum_union, sum_singleton, hy]
      · refine congrArg (· + _) (congrArg (· + _) (sum_congr rfl fun i hi => ?_))
        rw [hx, update_of_ne (mem_Iio.1 hi).ne]
      · simp
      · exact disjoint_left.2 fun z hz hz' => by simp at hz hz'; omega
    rw [hsum]
    simp only [aboveForm, belowForm, Bool.not_true, Bool.not_false, mul_one]
    rw [← Units.val_pow_eq_pow_val, neg_mul, ← Units.val_mul, ← Units.val_mul, neg_inj]
    congr 1
    rw [← zpow_natCast A⁻¹ 2, inv_zpow', ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    linarith [hsplit]
  · rw [if_neg fun h' => h (hiff.1 h'), if_neg h]
    simp

/-- The nested turns are a pair of turns on the tensor power. -/
theorem isTurnPair_tensorPower (m : ℕ) :
    IsTurnPair A (tensorPower A m) (aboveTurns A m) (belowTurns A m) where
  wt_above p q h := by
    simp [wt_tensorPower, eq_opposite_of_aboveTurns_ne_zero A h, wordWeight_opposite]
  wt_below p q h := by
    simp [wt_tensorPower, eq_opposite_of_belowTurns_ne_zero A h, wordWeight_opposite]
  mul_eq_one := by
    ext p q
    rw [Matrix.mul_apply]
    simp only [aboveTurns_apply, belowTurns_apply]
    have h : ∀ a : Fin m → Bool, (∏ i, belowForm A (a i) (q i.rev)) =
        ∏ i : Fin m, belowForm A (a i.rev) (q i) := fun a =>
      Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp
    simp only [h, ← prod_mul_distrib]
    rw [← (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).sum_comp]
    simp only [Equiv.arrowCongr_apply, Fin.revPerm_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq, Fin.revPerm_apply, Fin.rev_rev]
    rw [← Fintype.prod_sum (fun i b => aboveForm A (p i) b * belowForm A b (q i)),
      Matrix.one_apply, show (if p = q then (1 : K) else 0) = ∏ i, if p i = q i then 1 else 0 from
        ((if_congr funext_iff rfl rfl).trans (by convert (Fintype.prod_boole (M₀ := K)).symm))]
    refine prod_congr rfl fun i _ => ?_
    cases p i <;> cases q i <;> simp [aboveForm, belowForm]
  below_swap p q := by
    have h : ∏ i, belowForm A (q i) (p i.rev) = ∏ i : Fin m, belowForm A (q i.rev) (p i) :=
      Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp
    rw [belowTurns_apply, belowTurns_apply, h, wt_tensorPower, wordWeight,
        ← MelvinMorton.prod_val_zpow,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases p i <;> cases q i.rev <;> simp [belowForm]
  raise_turn := turn_raise A
  lower_turn := turn_lower A

end Canon.WhiteheadDouble
