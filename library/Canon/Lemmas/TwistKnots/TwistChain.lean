import Canon.Lemmas.TwistKnots.TwistVector

/-!
# Chains of twisted bands at a root of unity

The coordinates of the vector of a twisted band are sums of derivatives at the integers, one for
each of the products `(q)ⱼ² tailProduct N q X j`.  With the weight `sineWeight` the products for `j`
and `k` are orthogonal to each other unless `j + k = N - 1`.  So every vector is such a sum, and a
band can be added to any vector.  In a two-bridge knot the bands are alternately horizontal and
vertical, and `chainVector` is the vector of such a chain: each entry `n` of the list adds a band of
`n` crossings after the index has been reversed.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.pairSum`: the pairing of two of the products.
* `KashaevVolumeConjecture.TwistKnots.chainVector`: the vector of a chain of bands.

## Main results

* `KashaevVolumeConjecture.TwistKnots.chainVector_zero_cons`: a band without crossings.
* `KashaevVolumeConjecture.TwistKnots.chainVector_add_one_cons`: one more crossing.
-/

noncomputable section

open Complex Finset

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ}

/-- The sum of the derivatives at the integers of two of the products. -/
def pairSum (N j k : ℕ) : ℂ := ∑ a ∈ range N, deriv (fun x => sineWeight N x *
  (tailProduct N (unitRoot N) (unitExp N x) j * tailProduct N (unitRoot N) (unitExp N x) k)) a

/-- The product of two of the products and the weight is entire. -/
theorem differentiable_pair (N j k : ℕ) : Differentiable ℂ fun x => sineWeight N x *
    (tailProduct N (unitRoot N) (unitExp N x) j * tailProduct N (unitRoot N) (unitExp N x) k) :=
  (differentiable_sineWeight N).fun_mul
    ((differentiable_tailProduct N j).fun_mul (differentiable_tailProduct N k))

/-- **The recursion of the sums** in the first index. -/
theorem pairSum_succ {j k : ℕ} (hj : j + 1 < N) (hk : k + 1 < N) :
    unitRoot N ^ (j + 1) * pairSum N (j + 1) k =
      (unitRoot N ^ (j + 1) * (1 + unitRoot N ^ (2 * (k + 1) + 1)) -
        unitRoot N ^ (k + 1) * (1 + unitRoot N ^ (2 * (j + 1) + 1))) * pairSum N (j + 1) (k + 1) +
      unitRoot N ^ (k + 1) * pairSum N j (k + 1) := by
  have hd := differentiable_pair N
  simp only [pairSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← deriv_const_mul _ (hd _ _ _), ← deriv_const_mul _ (hd _ _ _),
    ← deriv_const_mul _ (hd _ _ _),
    ← deriv_fun_add ((hd _ _ _).const_mul _) ((hd _ _ _).const_mul _)]
  congr 1
  funext x
  have h := unitExp_ne_zero (N := N) x
  rw [tailProduct_eq hk, tailProduct_eq hj, pairFactor, pairFactor]
  field_simp
  ring

/-- When the second product is empty, the sum is that of one product. -/
theorem pairSum_last (M j : ℕ) : qSymbol (unitRoot (M + 1)) j ^ 2 * pairSum (M + 1) j M =
    jetSum (M + 1) (sineWeight (M + 1)) j := by
  simp only [pairSum, jetSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← deriv_const_mul _ (differentiable_pair _ j M _)]
  congr 1
  funext x
  simp only [tailProduct, Ico_self, prod_empty]
  ring

/-- The sum vanishes if the indices add up to at least `N`. -/
theorem pairSum_of_le {j k : ℕ} (hj : j < N) (hk : k < N) (h : N ≤ j + k) : pairSum N j k = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hq := isPrimitiveRoot_unitRoot M.succ_ne_zero
  induction (show k ≤ M by omega) using Nat.decreasingInduction generalizing j with
  | self =>
    have h1 := pairSum_last M j
    rw [jetSum_sineWeight_of_ne_zero (by omega) hj] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (qSymbol_ne_zero hq hj))
  | of_succ k hk' ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h1 := pairSum_succ hj (show k + 1 < M + 1 by omega)
    rw [ih hj (by omega) (by omega), ih (by omega) (by omega) (by omega), mul_zero, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (exp_ne_zero _))

/-- The sum vanishes if the indices add up to less than `N - 1`. -/
theorem pairSum_of_add_lt {j k : ℕ} (h : j + k + 1 < N) : pairSum N j k = 0 := by
  have hq := isPrimitiveRoot_unitRoot (show N ≠ 0 by omega)
  have hd : ∀ j k, Differentiable ℂ fun x => (∏ m ∈ Ico (j + 1) N,
      (1 - unitRoot N ^ m * (unitExp N x)⁻¹)) * ∏ m ∈ Ico (k + 1) N,
        (1 - unitRoot N ^ (m + 1) * unitExp N x) := fun j k =>
    (Differentiable.fun_finsetProd fun m _ => differentiable_one_sub_inv N m).fun_mul
      (Differentiable.fun_finsetProd fun m _ => differentiable_one_sub N (m + 1))
  have h0 : ∀ {j k a : ℕ}, j + k + 1 < N → a < N → (∏ m ∈ Ico (j + 1) N,
      (1 - unitRoot N ^ m * (unitExp N a)⁻¹)) * ∏ m ∈ Ico (k + 1) N,
        (1 - unitRoot N ^ (m + 1) * unitExp N a) = 0 := fun {j k a} h ha => by
    rw [unitExp_natCast]
    obtain hja | hja := lt_or_ge j a
    · refine mul_eq_zero_of_left (prod_eq_zero (i := a) (by simp; omega) ?_) _
      rw [mul_inv_cancel₀ (pow_ne_zero _ (hq.ne_zero (by omega))), sub_self]
    · refine mul_eq_zero_of_right _ (prod_eq_zero (i := N - 1 - a) (by simp; omega) ?_)
      rw [← pow_add, show N - 1 - a + 1 + a = N by omega, hq.pow_eq_one, sub_self]
  refine sum_eq_zero fun a ha => ?_
  rw [mem_range] at ha
  have h1 := (doubleZero_mul (hd j k _) (hd k j _) (h0 h ha) (h0 (by omega) ha)).mul_left
    (differentiable_sineWeight N a)
  refine (h1.2.congr_of_eventuallyEq (.of_forall fun x => ?_)).deriv
  simp only [tailProduct, pairFactor, prod_mul_distrib]
  ring

/-- The value of the sum if the indices add up to `N - 1`. -/
theorem pairSum_of_add_eq {j k : ℕ} (h : j + k + 1 = N) :
    qSymbol (unitRoot N) j ^ 2 * qSymbol (unitRoot N) k ^ 2 * pairSum N j k =
      N ^ 2 * jetSum N (sineWeight N) 0 := by
  have hq := isPrimitiveRoot_unitRoot (show N ≠ 0 by omega)
  induction j generalizing k with
  | zero =>
    obtain rfl : N = k + 1 := by omega
    have h1 : qSymbol _ k = _ := hq.prod_one_sub_pow_eq_order
    rw [← pairSum_last, h1]
    push_cast
    ring
  | succ j ih =>
    have h1 := pairSum_succ (show j + 1 < N by omega) (show k + 1 < N by omega)
    have h2 : unitRoot N ^ (j + 1) * unitRoot N ^ (k + 1) = 1 := by
      rw [← pow_add, show j + 1 + (k + 1) = N by omega, hq.pow_eq_one]
    rw [pairSum_of_le (j := j + 1) (k := k + 1) (by omega) (by omega) (by omega), mul_zero,
      zero_add] at h1
    have h3 : pairSum N (j + 1) k = (unitRoot N ^ (k + 1)) ^ 2 * pairSum N j (k + 1) := by
      linear_combination unitRoot N ^ (k + 1) * h1 - pairSum N (j + 1) k * h2
    rw [← ih (k := k + 1) (by omega), qSymbol_succ, qSymbol_succ, h3]
    linear_combination -(qSymbol (unitRoot N) j ^ 2 * qSymbol (unitRoot N) k ^ 2 *
      pairSum N j (k + 1) * (2 * unitRoot N ^ (k + 1) -
        unitRoot N ^ (j + 1) * unitRoot N ^ (k + 1) - 1)) * h2

/-- The vector of a chain of bands with the given numbers of crossings, the last band first. -/
def chainVector (N : ℕ) : List ℤ → ℕ → ℂ
  | [], j => if j + 1 = N then 1 else 0
  | n :: l, j => (N ^ 2 * jetSum N (sineWeight N) 0)⁻¹ * jetSum N (fun x =>
      sineWeight N x * gaussExp N x ^ n * ∑ k ∈ range N, unitRoot N ^ k * chainVector N l k *
        (qSymbol (unitRoot N) k ^ 2 * tailProduct N (unitRoot N) (unitExp N x) k)) j

/-- One more crossing of the last band multiplies the vector by the matrix of a full twist. -/
theorem chainVector_add_one_cons (n : ℤ) (l : List ℤ) {j : ℕ} (hj : j < N) :
    chainVector N ((n + 1) :: l) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i * chainVector N (n :: l) i := by
  simp only [chainVector, mul_left_comm (twistEntry _ _ _), ← mul_sum]
  rw [sum_twistEntry_mul_jetSum _ hj]
  · congr 2
    funext x
    rw [zpow_add_one₀ (gaussExp_ne_zero x)]
    ring
  · exact ((differentiable_sineWeight N).fun_mul fun x =>
      ((differentiable_gaussExp N) x).zpow (.inl (gaussExp_ne_zero x))).fun_mul
        (.fun_sum fun k _ => ((differentiable_tailProduct N k).const_mul _).const_mul _)

/-- A band without crossings reverses the index. -/
theorem chainVector_zero_cons (hN : 1 < N) (l : List ℤ) {j k : ℕ} (h : j + k + 1 = N) :
    chainVector N (0 :: l) j = unitRoot N ^ k * chainVector N l k := by
  have h0 : jetSum N (sineWeight N) 0 ≠ 0 := by
    rw [jetSum_sineWeight_zero hN]
    simp [Real.pi_ne_zero, show N ≠ 0 by omega]
  have h1 : ∀ f : ℕ → ℂ, jetSum N (fun x => sineWeight N x * gaussExp N x ^ (0 : ℤ) *
      ∑ k ∈ range N, f k * (qSymbol (unitRoot N) k ^ 2 *
        tailProduct N (unitRoot N) (unitExp N x) k)) j =
      ∑ k ∈ range N, f k * (qSymbol (unitRoot N) j ^ 2 * qSymbol (unitRoot N) k ^ 2 *
        pairSum N j k) := by
    intro f
    rw [sum_congr rfl fun k _ => by rw [pairSum, mul_sum, mul_sum], sum_comm]
    refine sum_congr rfl fun a _ => ?_
    refine ((HasDerivAt.fun_sum fun k _ => (((differentiable_pair N j k a).hasDerivAt.const_mul
      (qSymbol (unitRoot N) j ^ 2 * qSymbol (unitRoot N) k ^ 2)).const_mul (f k)))
        |>.congr_of_eventuallyEq (.of_forall fun x => ?_)).deriv
    simp only [zpow_zero, mul_one, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [chainVector, h1, sum_eq_single k]
  · rw [pairSum_of_add_eq h]
    have h2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · intro i hi hik
    rw [mem_range] at hi
    obtain h2 | h2 := lt_or_gt_of_ne hik
    · rw [pairSum_of_add_lt (by omega), mul_zero, mul_zero]
    · rw [pairSum_of_le (by omega) hi (by omega), mul_zero, mul_zero]
  · simp
    omega

end KashaevVolumeConjecture.TwistKnots

end
