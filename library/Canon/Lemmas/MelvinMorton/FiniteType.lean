import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RingTheory.PowerSeries.ExpIdeal
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.ColoredJones.Invariance

/-!
# The coefficients of the coloured Jones polynomial are of finite type on closed braids

At `T = 1` the braiding operator of the coloured Jones polynomial and its inverse are the same
operator, the flip of the two tensor factors.  Hence the difference of the operators of a
generator of the braid group and of its inverse is divisible by `T - 1`, and an alternating sum
of the coloured Jones polynomials of a braid word over the signs of `d` marked crossings lies in
the `d`-th power of the ideal of Laurent polynomials that vanish at `T = 1`.  After the
substitution `T = e^{c h}` such a polynomial has no terms of degree below `d` in `h`: the
coefficient of `hⁿ` vanishes on singular braids with more than `n` double points, which is the
finite type property of Vassiliev for knots given as closed braids.

## Main statements

* `ColoredJones.eval₂_one_bPlus_eq_bMinus`: the braiding operator and its inverse at `T = 1`.
* `ColoredJones.sum_resolutions_unnormalized_mem`: the alternating sum over the signs of `d`
  marked crossings lies in the `d`-th power of the ideal.
* `ColoredJones.sum_resolutions_coeff_unnormalized`: the coefficient of `hⁿ` of the alternating
  sum is zero for `n < d`.
* `Braid.IsClosure.exists_resolution`: changing the signs of crossings of a braid word whose
  closure is a knot gives a word whose closure is a knot.
-/

namespace ColoredJones

open LaurentPolynomial

/-- The value of `{n} = vⁿ - v⁻ⁿ` at `T = 1` is zero. -/
theorem eval₂_one_brace (n : ℤ) : eval₂ (RingHom.id ℤ) 1 (brace n) = 0 := by
  rw [brace, map_sub, eval₂_T, eval₂_T]
  simp

/-- The value of `{n}_k` at `T = 1` is zero for `k ≥ 1` and one for `k = 0`. -/
theorem eval₂_one_braceFactorial (n : ℤ) (k : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (braceFactorial n k) = if k = 0 then 1 else 0 := by
  rw [braceFactorial, map_prod]
  rcases k with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k)]
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos k)) (eval₂_one_brace _)

/-- The value at `T = 1` of the building block `f₊`. -/
theorem eval₂_one_fPlus (n₁ n₂ a b k : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (fPlus n₁ n₂ a b k) = if k = 0 then 1 else 0 := by
  rw [fPlus, map_mul, eval₂_one_braceFactorial]
  rcases k with _ | k
  · rw [QuantumGroup.qBinomial_zero_right]
    simp
  · simp

/-- The value at `T = 1` of the building block `f₋`. -/
theorem eval₂_one_fMinus (n₁ n₂ a b k : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (fMinus n₁ n₂ a b k) = if k = 0 then 1 else 0 := by
  rw [fMinus, map_mul, eval₂_one_braceFactorial]
  rcases k with _ | k
  · rw [QuantumGroup.qBinomial_zero_right]
    simp
  · simp

/-- At `T = 1` the braiding operator and its inverse are the same operator, the flip of the two
tensor factors. -/
theorem eval₂_one_bPlus_eq_bMinus (n₁ n₂ a b c d : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (bPlus n₁ n₂ a b c d) =
      eval₂ (RingHom.id ℤ) 1 (bMinus n₁ n₂ a b c d) := by
  rw [bPlus, bMinus]
  by_cases h1 : b ≤ c ∧ c + d = a + b
  · rw [if_pos h1, eval₂_one_fPlus]
    by_cases h2 : c ≤ b ∧ c + d = a + b
    · rw [if_pos h2, eval₂_one_fMinus]
      have h3 : c = b := le_antisymm h2.1 h1.1
      simp [h3]
    · rw [if_neg h2, map_zero, if_neg]
      omega
  · rw [if_neg h1, map_zero]
    by_cases h2 : c ≤ b ∧ c + d = a + b
    · rw [if_pos h2, eval₂_one_fMinus, if_neg]
      omega
    · rw [if_neg h2, map_zero]

/-- The matrix of one letter of a braid word with its framing factor: `T^{N² - 1}` times the
matrix of a generator, `T^{-(N² - 1)}` times the matrix of the inverse of a generator. -/
noncomputable def framedLetter (N m : ℕ) (x : Fin (m - 1) × Bool) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) (LaurentPolynomial ℤ) :=
  (T (((N : ℤ) ^ 2 - 1) * bif x.2 then 1 else -1) : LaurentPolynomial ℤ) •
    YangBaxter.letterMatrix (rPlus N) (rMinus N) m x

/-- The product of the framed matrices of the letters of a word is the matrix of the word times
the framing factor of the word. -/
theorem prod_map_framedLetter (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    (w.map (framedLetter N m)).prod =
      (T (((N : ℤ) ^ 2 - 1) * wordExponent w) : LaurentPolynomial ℤ) • braidMatrix N m w := by
  induction w with
  | nil => simp [wordExponent, braidMatrix, YangBaxter.wordMatrix]
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, ih, framedLetter, braidMatrix, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.wordMatrix, List.map_cons, List.prod_cons,
      smul_mul_smul_comm, ← T_add]
    congr 2
    simp only [wordExponent, List.map_cons, List.sum_cons]
    ring

/-- The broken quantum trace of a word as a weighted partial trace of the product of the framed
matrices of its letters. -/
theorem brokenTrace_eq_sum_framed (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    brokenTrace N m w = ∑ a : Fin m → Fin N,
      if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
        (w.map (framedLetter N m)).prod a a *
          T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
      else 0 := by
  rw [brokenTrace, Finset.mul_sum, prod_map_framedLetter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [mul_zero]

/-- At `T = 1` the framed matrices of a generator and of its inverse agree. -/
theorem eval₂_one_framedLetter (N m : ℕ) (i : Fin (m - 1)) (b a : Fin m → Fin N) :
    eval₂ (RingHom.id ℤ) 1 (framedLetter N m (i, true) b a) =
      eval₂ (RingHom.id ℤ) 1 (framedLetter N m (i, false) b a) := by
  simp only [framedLetter, Matrix.smul_apply, smul_eq_mul, map_mul, eval₂_T,
    YangBaxter.letterMatrix, cond_true, cond_false, rPlus, rMinus]
  split_ifs
  · rw [eval₂_one_bPlus_eq_bMinus]
    simp
  · simp

/-- The alternating sum, over the signs of `d` marked crossings of a word, of the products of
the framed matrices of the letters has all its entries in the `d`-th power of the ideal of
Laurent polynomials that vanish at `T = 1`. -/
theorem sum_resolutions_framed_mem (N m d : ℕ) (u : Fin d → List (Fin (m - 1) × Bool))
    (i : Fin d → Fin (m - 1)) (b a : Fin m → Fin N) :
    (∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
        ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten.map (framedLetter N m)).prod) b a ∈
      RingHom.ker (eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) ^ d := by
  induction d generalizing b a with
  | zero => simp
  | succ d ih =>
    have key : (∑ ε : Fin (d + 1) → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
        ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten.map (framedLetter N m)).prod) =
        ((u 0).map (framedLetter N m)).prod *
          (framedLetter N m (i 0, true) - framedLetter N m (i 0, false)) *
          ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
            ((List.ofFn fun j : Fin d => u j.succ ++ [(i j.succ, ε j)]).flatten.map
              (framedLetter N m)).prod := by
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, List.ofFn_succ, List.flatten_cons, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true,
        Bool.false_eq_true, if_false, one_mul, neg_one_mul, neg_smul, mul_smul_comm]
      rw [← smul_neg, ← smul_add, mul_sub, sub_mul, sub_eq_add_neg]
    rw [key, Matrix.mul_apply]
    refine Ideal.sum_mem _ fun y _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Ideal.sum_mem _ fun x _ => ?_
    rw [pow_succ', mul_assoc]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ?_ (ih _ _ y a))
    rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, eval₂_one_framedLetter, sub_self]


/-- The alternating sum of the broken quantum traces of a word over the signs of `d` marked
crossings lies in the `d`-th power of the ideal of Laurent polynomials that vanish at `T = 1`. -/
theorem sum_resolutions_brokenTrace_mem (N m d : ℕ) (u : Fin d → List (Fin (m - 1) × Bool))
    (i : Fin d → Fin (m - 1)) (v : List (Fin (m - 1) × Bool)) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
        brokenTrace N m ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v) ∈
      RingHom.ker (eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) ^ d := by
  have key : ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
        brokenTrace N m ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v) =
      ∑ a : Fin m → Fin N, if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
        ((∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
          ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten.map (framedLetter N m)).prod) *
            (v.map (framedLetter N m)).prod) a a *
          T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
      else 0 := by
    simp only [brokenTrace_eq_sum_framed, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [Finset.sum_mul, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [List.map_append, List.prod_append, smul_mul_assoc, Matrix.smul_apply, smul_mul_assoc]
    · simp
  rw [key]
  refine Ideal.sum_mem _ fun a _ => ?_
  split_ifs
  · refine Ideal.mul_mem_right _ _ ?_
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun y _ =>
      Ideal.mul_mem_right _ _ (sum_resolutions_framed_mem N m d u i a y)
  · exact Ideal.zero_mem _

/-- The alternating sum of the coloured Jones polynomials of a word over the signs of `d` marked
crossings lies in the `d`-th power of the ideal of Laurent polynomials that vanish at `T = 1`. -/
theorem sum_resolutions_unnormalized_mem (N m d : ℕ) (u : Fin d → List (Fin (m - 1) × Bool))
    (i : Fin d → Fin (m - 1)) (v : List (Fin (m - 1) × Bool)) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) •
        unnormalized N m ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v) ∈
      RingHom.ker (eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) ^ d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · exact (i ⟨0, hd⟩).elim0
  simp only [unnormalized_of_ne_zero N hm.ne', normalized_eq_brokenTrace N hm.ne',
    ← mul_smul_comm]
  rw [← Finset.mul_sum]
  exact Ideal.mul_mem_left _ _ (sum_resolutions_brokenTrace_mem N m d u i v)

/-- The expansion at `T = e^{c h}` of a Laurent polynomial in the `d`-th power of the ideal of
Laurent polynomials that vanish at `T = 1` has no coefficients in degrees below `d`. -/
theorem coeff_expExpansion_eq_zero_of_mem_ker_pow (c : ℚ) {p : LaurentPolynomial ℤ} {d n : ℕ}
    (hp : p ∈ RingHom.ker (eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) ^ d)
    (hn : n < d) : PowerSeries.coeff n (expExpansion c p) = 0 := by
  refine PowerSeries.coeff_eq_zero_of_mem_span_X_pow (k := d) ?_ hn
  have h1 : Ideal.map (expExpansion c)
      (RingHom.ker (eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ)) ≤
        Ideal.span {(PowerSeries.X : PowerSeries ℚ)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      constantCoeff_expExpansion_eq_eval₂, RingHom.mem_ker.1 hq, Int.cast_zero]
  refine Ideal.pow_right_mono h1 d ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hp

/-- **The coefficients of the coloured Jones polynomial are of finite type on closed braids.**
Mark `d` crossings of a braid word, so that the word is `u₀ σ^{±1} u₁ σ^{±1} ⋯ σ^{±1} v` with
the marked crossings at the generators `i₀, …, i_{d-1}`. For `n < d` the alternating sum, over
the `2^d` choices of the signs of the marked crossings, of the coefficient of `hⁿ` in the
expansion of the coloured Jones polynomial at `T = e^{c h}` is zero: the coefficient of `hⁿ`
vanishes on singular braids with more than `n` double points. -/
theorem sum_resolutions_coeff_unnormalized (c : ℚ) (N m : ℕ) {d n : ℕ} (hn : n < d)
    (u : Fin d → List (Fin (m - 1) × Bool)) (i : Fin d → Fin (m - 1))
    (v : List (Fin (m - 1) × Bool)) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℚ) else -1) *
      PowerSeries.coeff n (expExpansion c
        (unnormalized N m ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v))) = 0 := by
  have h := coeff_expExpansion_eq_zero_of_mem_ker_pow c
    (sum_resolutions_unnormalized_mem N m d u i v) hn
  rw [map_sum, map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp


end ColoredJones

namespace Braid

open scoped Manifold

variable {n : ℕ}

/-- The permutation of the strands of a word depends only on the generators of its letters, not
on their signs. -/
theorem strandPerm_eq_of_map_fst_eq :
    ∀ {w w' : List (Fin (n - 1) × Bool)}, w.map Prod.fst = w'.map Prod.fst →
      strandPerm w = strandPerm w'
  | [], [], _ => rfl
  | a :: w, a' :: w', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [strandPerm_cons, strandPerm_cons, strandPerm_eq_of_map_fst_eq h.2, h.1]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Changing the signs of crossings of a braid word whose closure is a knot gives a braid word
whose closure is a knot. -/
theorem IsClosure.exists_of_map_fst_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : w.map Prod.fst = w'.map Prod.fst)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (BraidGroup.mk n (FreeGroup.mk w')) K' := by
  obtain ⟨m', L, hL⟩ := ClosedBraid.exists_link_isClosure (BraidGroup.mk n (FreeGroup.mk w'))
  have h1 := h.card_eq
  have h2 := hL.card_eq
  have h3 : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w')) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) := by
    rw [← inv_inj, ← strandPerm_eq_toPerm_inv, ← strandPerm_eq_toPerm_inv,
      strandPerm_eq_of_map_fst_eq hw]
  rw [h3, h1] at h2
  subst h2
  exact ⟨L, hL⟩

/-- Changing the signs of the marked crossings of a braid word whose closure is a knot gives a
braid word whose closure is a knot. -/
theorem IsClosure.exists_resolution {d : ℕ} (u : Fin d → List (Fin (n - 1) × Bool))
    (i : Fin d → Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (ε ε' : Fin d → Bool)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk
      ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v))) K) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (BraidGroup.mk n (FreeGroup.mk
        ((List.ofFn fun j => u j ++ [(i j, ε' j)]).flatten ++ v))) K' := by
  refine h.exists_of_map_fst_eq ?_
  simp [List.map_flatten, List.map_ofFn, Function.comp_def]

end Braid
