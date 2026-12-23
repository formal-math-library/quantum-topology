import Canon.Lemmas.QHolonomic.FigureEightSeq
import Canon.Lemmas.QHolonomic.RecurrenceGenerators

/-!
# The coloured Jones function of the figure-eight knot is not a rational function

Over the Laurent polynomials `K[T;T⁻¹]`, with `t = T`, the value at `n ≥ 1` of the coloured Jones
function `J = QHolonomic.figureEightSeq t` of the figure-eight knot is a Laurent polynomial of top
degree `(4 n + 2) (n - 1)`: in Habiro's formula the term `k = n - 1` of the sum dominates. This
degree grows quadratically in `n`, while the degree of the value at `T ^ (2 n)` of a polynomial
in `M` over `K[T;T⁻¹]` grows at most linearly. Hence `J` is not a rational function of
`M = t ^ (2 n)`.

* `QHolonomic.figureEightFactorPoly`, `QHolonomic.figureEightSumPoly`: the factors and the sum of
  Habiro's formula for the colour `m + 1`, cleared of negative powers of `T`, as polynomials.
* `QHolonomic.monic_figureEightSumPoly`: the sum is monic of degree `8 (m + 1) m`.
* `QHolonomic.toLaurent_figureEightSeq`: `T ^ (2 m + 4 (m + 1) m) J (m + 1)` is the product of
  the geometric sum `∑ j ≤ m, T ^ (4 j)` and this sum.
* `QHolonomic.figureEightSeq_not_rational`: if `c(t ^ (2 n)) J(n) = d(t ^ (2 n))` for all large
  `n`, with polynomials `c` and `d` over `K[T;T⁻¹]`, then `c = 0`.
-/

open Polynomial Finset LaurentPolynomial

namespace QHolonomic

section FigureEightDegree

variable {K : Type*} [CommRing K]

/-- The `i`-th factor `T ^ (4 n) + T ^ (-4 n) - T ^ (4 (i + 1)) - T ^ (-4 (i + 1))` of Habiro's
product for the colour `n = m + 1`, multiplied by `T ^ (4 n)`, as a polynomial in `T`. -/
noncomputable def figureEightFactorPoly (m i : ℕ) : K[X] :=
  X ^ (8 * (m + 1)) + (1 - X ^ (4 * (m + 1) + 4 * (i + 1)) - X ^ (4 * (m + 1) - 4 * (i + 1)))

/-- For `i < m` the terms of the `i`-th factor polynomial other than `X ^ (8 (m + 1))` have
smaller degree. -/
theorem degree_figureEightFactorPoly_tail_lt {m i : ℕ} (hi : i < m) :
    (1 - X ^ (4 * (m + 1) + 4 * (i + 1)) - X ^ (4 * (m + 1) - 4 * (i + 1)) : K[X]).degree <
      ((8 * (m + 1) : ℕ) : WithBot ℕ) := by
  refine (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
  · exact degree_one_le.trans_lt (by exact_mod_cast (by omega : 0 < 8 * (m + 1)))
  · exact (degree_X_pow_le _).trans_lt (by exact_mod_cast (by omega))
  · exact (degree_X_pow_le _).trans_lt (by exact_mod_cast (by omega))

/-- For `i < m` the `i`-th factor polynomial for the colour `m + 1` is monic. -/
theorem monic_figureEightFactorPoly {m i : ℕ} (hi : i < m) :
    (figureEightFactorPoly (K := K) m i).Monic :=
  monic_X_pow_add (degree_figureEightFactorPoly_tail_lt hi)

/-- For `i < m` the `i`-th factor polynomial for the colour `m + 1` has degree `8 (m + 1)`. -/
theorem natDegree_figureEightFactorPoly [Nontrivial K] {m i : ℕ} (hi : i < m) :
    (figureEightFactorPoly (K := K) m i).natDegree = 8 * (m + 1) := by
  rw [figureEightFactorPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_figureEightFactorPoly_tail_lt hi

/-- The `i`-th factor polynomial for the colour `m + 1` is `T ^ (4 (m + 1))` times the `i`-th
factor of Habiro's product. -/
theorem toLaurent_figureEightFactorPoly {m i : ℕ} (hi : i ≤ m) :
    toLaurent (figureEightFactorPoly (K := K) m i) =
      T (4 * ((m : ℤ) + 1)) * (T (4 * ((m : ℤ) + 1)) + T (-(4 * ((m : ℤ) + 1))) -
        T (4 * ((i : ℤ) + 1)) - T (-(4 * ((i : ℤ) + 1)))) := by
  have h0 : (T (4 * ((m : ℤ) + 1)) : K[T;T⁻¹]) * T (-(4 * ((m : ℤ) + 1))) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have e1 : (((8 * (m + 1) : ℕ) : ℤ)) = 4 * ((m : ℤ) + 1) + 4 * ((m : ℤ) + 1) := by
    push_cast; ring
  have e2 : (((4 * (m + 1) + 4 * (i + 1) : ℕ) : ℤ)) =
      4 * ((m : ℤ) + 1) + 4 * ((i : ℤ) + 1) := by
    push_cast; ring
  have e3 : (((4 * (m + 1) - 4 * (i + 1) : ℕ) : ℤ)) =
      4 * ((m : ℤ) + 1) + -(4 * ((i : ℤ) + 1)) := by
    omega
  rw [figureEightFactorPoly, map_add, map_sub, map_sub, map_one, toLaurent_X_pow,
    toLaurent_X_pow, toLaurent_X_pow, e1, e2, e3, T_add, T_add, T_add]
  linear_combination (-1 : K[T;T⁻¹]) * h0

/-- The sum `∑ k ≤ m, ∏ i < k, (T ^ (4 n) + T ^ (-4 n) - T ^ (4 (i + 1)) - T ^ (-4 (i + 1)))` of
Habiro's formula for the colour `n = m + 1`, multiplied by `T ^ (4 n m)`, as a polynomial in
`T`. -/
noncomputable def figureEightSumPoly (m : ℕ) : K[X] :=
  ∑ k ∈ range (m + 1), X ^ (4 * (m + 1) * (m - k)) * ∏ i ∈ range k, figureEightFactorPoly m i

/-- The sum polynomial for the colour `m + 1` is monic of degree `8 (m + 1) m`: its term `k = m`
is monic of this degree and the other terms have smaller degree. -/
theorem monic_figureEightSumPoly [Nontrivial K] (m : ℕ) :
    (figureEightSumPoly (K := K) m).Monic ∧
      (figureEightSumPoly (K := K) m).natDegree = 8 * (m + 1) * m := by
  have hterm : ∀ k ≤ m,
      (X ^ (4 * (m + 1) * (m - k)) * ∏ i ∈ range k, figureEightFactorPoly (K := K) m i).Monic ∧
      (X ^ (4 * (m + 1) * (m - k)) *
          ∏ i ∈ range k, figureEightFactorPoly (K := K) m i).natDegree =
        4 * (m + 1) * (m - k) + 8 * (m + 1) * k := by
    intro k hk
    have hmon : ∀ i ∈ range k, (figureEightFactorPoly (K := K) m i).Monic := fun i hi =>
      monic_figureEightFactorPoly (lt_of_lt_of_le (mem_range.mp hi) hk)
    have h1 : (∏ i ∈ range k, figureEightFactorPoly (K := K) m i).Monic :=
      monic_prod_of_monic _ _ hmon
    refine ⟨(monic_X_pow _).mul h1, ?_⟩
    rw [(monic_X_pow _).natDegree_mul h1, natDegree_X_pow, natDegree_prod_of_monic _ _ hmon,
      sum_congr rfl fun i hi =>
        natDegree_figureEightFactorPoly (K := K) (lt_of_lt_of_le (mem_range.mp hi) hk),
      sum_const, card_range, smul_eq_mul, mul_comm k]
  obtain ⟨htop, htopdeg⟩ := hterm m le_rfl
  have hlt : (∑ k ∈ range m,
      X ^ (4 * (m + 1) * (m - k)) * ∏ i ∈ range k, figureEightFactorPoly (K := K) m i).degree <
      (X ^ (4 * (m + 1) * (m - m)) * ∏ i ∈ range m, figureEightFactorPoly (K := K) m i).degree := by
    rw [degree_eq_natDegree htop.ne_zero, htopdeg]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk => ?_)
    have hk' := mem_range.mp hk
    obtain ⟨h1, h2⟩ := hterm k hk'.le
    rw [degree_eq_natDegree h1.ne_zero, h2]
    have h3 : 4 * (m + 1) * (m - k) + 8 * (m + 1) * k <
        4 * (m + 1) * (m - m) + 8 * (m + 1) * m := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk'
      have e : k + j + 1 - k = j + 1 := by omega
      rw [e, Nat.sub_self]
      nlinarith
    exact_mod_cast h3
  rw [figureEightSumPoly, sum_range_succ]
  refine ⟨htop.add_of_right hlt, ?_⟩
  rw [natDegree_add_eq_right_of_degree_lt hlt, htopdeg, Nat.sub_self]
  ring

/-- The sum polynomial for the colour `m + 1` is `T ^ (4 (m + 1) m)` times the sum of Habiro's
formula. -/
theorem toLaurent_figureEightSumPoly (m : ℕ) :
    toLaurent (figureEightSumPoly (K := K) m) =
      T (4 * ((m : ℤ) + 1) * m) * ∑ k ∈ range (m + 1), ∏ i ∈ range k,
        (T (4 * ((m : ℤ) + 1)) + T (-(4 * ((m : ℤ) + 1))) -
          T (4 * ((i : ℤ) + 1)) - T (-(4 * ((i : ℤ) + 1))) : K[T;T⁻¹]) := by
  rw [figureEightSumPoly, map_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [map_mul, toLaurent_X_pow, map_prod,
    prod_congr rfl fun i hi =>
      toLaurent_figureEightFactorPoly (K := K) ((mem_range.mp hi).le.trans hk'),
    prod_mul_distrib, prod_const, card_range, T_pow, ← mul_assoc, ← T_add]
  congr 2
  push_cast [Nat.cast_sub hk']
  ring

/-- The geometric sum `∑ j ≤ m, T ^ (4 j)` is `T ^ (2 m)` times the quantum integer
`[m + 1] = ∑ j ≤ m, T ^ (2 (m - 2 j))`. -/
theorem toLaurent_geom_sum_X_pow_four (m : ℕ) :
    toLaurent (∑ j ∈ range (m + 1), (X ^ 4 : K[X]) ^ j) =
      T (2 * (m : ℤ)) *
        ∑ j ∈ range (m + 1), (T (2 * ((m : ℤ) + 1 - 1 - 2 * (j : ℤ))) : K[T;T⁻¹]) := by
  rw [mul_sum, map_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [← pow_mul, toLaurent_X_pow, ← T_add]
  congr 1
  omega

/-- The value of the figure-eight sequence at the colour `m + 1`, multiplied by
`T ^ (2 m + 4 (m + 1) m)`, is a polynomial in `T`: the product of the geometric sum
`∑ j ≤ m, T ^ (4 j)` and the sum polynomial. -/
theorem toLaurent_figureEightSeq (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) (m : ℕ) :
    toLaurent ((∑ j ∈ range (m + 1), (X ^ 4 : K[X]) ^ j) * figureEightSumPoly m) =
      T (2 * (m : ℤ) + 4 * ((m : ℤ) + 1) * m) * figureEightSeq t ((m + 1 : ℕ) : ℤ) := by
  have hs : Int.sign ((m + 1 : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by positivity)
  rw [map_mul, toLaurent_geom_sum_X_pow_four, toLaurent_figureEightSumPoly, figureEightSeq,
    Int.natAbs_natCast, hs, Int.cast_one, one_mul, T_add (2 * (m : ℤ))]
  simp only [laurent_val_zpow t ht, Nat.cast_add, Nat.cast_one]
  ring

/-- A polynomial in `M` over the Laurent polynomials has polynomial coefficients after
multiplication by a power of `T`. -/
theorem exists_map_toLaurent_eq_C_T_mul (γ : K[T;T⁻¹][X]) :
    ∃ (N : ℕ) (Γ : K[X][X]), Γ.map toLaurent = Polynomial.C (T (N : ℤ)) * γ := by
  induction γ using Polynomial.induction_on with
  | C a =>
    obtain ⟨N, p, hp⟩ := a.exists_T_pow
    exact ⟨N, Polynomial.C p, by rw [Polynomial.map_C, hp, mul_comm, Polynomial.C_mul]⟩
  | add p q hp hq =>
    obtain ⟨N₁, Γ₁, h₁⟩ := hp
    obtain ⟨N₂, Γ₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, Polynomial.C (X ^ N₂) * Γ₁ + Polynomial.C (X ^ N₁) * Γ₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, h₁, h₂, toLaurent_X_pow, toLaurent_X_pow, Nat.cast_add, T_add,
      Polynomial.C_mul]
    ring
  | monomial n a ih =>
    obtain ⟨N, Γ, h⟩ := ih
    refine ⟨N, Γ * X, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_X, h, pow_succ]
    ring

/-- The degree of the value at `X ^ e` of a polynomial with polynomial coefficients grows at most
linearly in `e`. -/
theorem natDegree_eval_X_pow_le (Γ : K[X][X]) (e : ℕ) :
    (Γ.eval (X ^ e)).natDegree ≤
      (∑ k ∈ range (Γ.natDegree + 1), (Γ.coeff k).natDegree) + e * Γ.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := Finset.single_le_sum (f := fun k => (Γ.coeff k).natDegree)
    (fun _ _ => Nat.zero_le _) hk
  have h2 : e * k ≤ e * Γ.natDegree :=
    Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [← pow_mul]
  exact add_le_add h1 ((natDegree_X_pow_le _).trans h2)

/-- The value at `T ^ e` of a polynomial in `M` over the Laurent polynomials, multiplied by a
power of `T`, is the value at `X ^ e` of a polynomial with polynomial coefficients. -/
theorem toLaurent_eval_X_pow_of_map {γ : K[T;T⁻¹][X]} {N : ℕ} {Γ : K[X][X]}
    (h : Γ.map toLaurent = Polynomial.C (T (N : ℤ)) * γ) (e : ℕ) :
    toLaurent (Γ.eval (X ^ e)) = T (N : ℤ) * γ.eval (T (e : ℤ)) := by
  have h1 := congrArg (Polynomial.eval (T (e : ℤ))) h
  rw [eval_mul, eval_C, eval_map, ← toLaurent_X_pow, eval₂_at_apply] at h1
  rw [h1, toLaurent_X_pow]

end FigureEightDegree

/-- The coloured Jones function of the figure-eight knot is not a rational function of
`t ^ (2 * n)`: if `c(t ^ (2 * n)) J(n) = d(t ^ (2 * n))` for all large `n`, with polynomials `c`
and `d` over the Laurent polynomials, then `c = 0`. The degree of `J(n)` in `T` grows
quadratically, that of the values of `c` and `d` at most linearly, and a nonzero `c` has only
finitely many roots among the powers `T ^ (2 * n)`. -/
theorem figureEightSeq_not_rational {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (c d : Polynomial K[T;T⁻¹]) (n₀ : ℤ)
    (h : ∀ n : ℤ, n₀ ≤ n → c.eval ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * figureEightSeq t n =
      d.eval ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) :
    c = 0 := by
  obtain ⟨A, Γc, hΓc⟩ := exists_map_toLaurent_eq_C_T_mul c
  obtain ⟨A', Γd, hΓd⟩ := exists_map_toLaurent_eq_C_T_mul d
  generalize hB : (∑ k ∈ range (Γd.natDegree + 1), (Γd.coeff k).natDegree) = B
  generalize hD : Γd.natDegree = D at hB
  -- for large `m` the value of `c` at `T ^ (2 * (m + 1))` vanishes
  have key : ∀ m : ℕ, A + B + D + n₀.toNat + 1 ≤ m →
      c.eval (T (((2 * (m + 1) : ℕ) : ℤ)) : K[T;T⁻¹]) = 0 := by
    intro m hm
    by_contra hne
    have hn : n₀ ≤ ((m + 1 : ℕ) : ℤ) := by omega
    have h' := h _ hn
    rw [laurent_val_zpow t ht] at h'
    have e2 : (2 * ((m + 1 : ℕ) : ℤ)) = ((2 * (m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e2] at h'
    have hPc := toLaurent_eval_X_pow_of_map hΓc (2 * (m + 1))
    have hPd := toLaurent_eval_X_pow_of_map hΓd (2 * (m + 1))
    have hPddeg := natDegree_eval_X_pow_le Γd (2 * (m + 1))
    rw [hD, hB] at hPddeg
    have hGS := toLaurent_figureEightSeq t ht m
    obtain ⟨hSmon, hSdeg⟩ := monic_figureEightSumPoly (K := K) m
    have hG0 := geom_sum_X_pow_four_ne_zero (K := K) m
    generalize Γc.eval (X ^ (2 * (m + 1))) = Pc at hPc
    generalize Γd.eval (X ^ (2 * (m + 1))) = Pd at hPd hPddeg
    generalize (∑ j ∈ range (m + 1), (X ^ 4 : K[X]) ^ j) = G at hGS hG0
    generalize figureEightSumPoly (K := K) m = S at hGS hSmon hSdeg
    have hPc0 : Pc ≠ 0 := by
      rintro rfl
      rw [map_zero] at hPc
      exact hne ((mul_eq_zero.mp hPc.symm).resolve_left (isUnit_T _).ne_zero)
    -- the relation between the polynomials
    have hE : X ^ A' * (Pc * (G * S)) = X ^ (A + (2 * m + 4 * (m + 1) * m)) * Pd := by
      apply toLaurent_injective
      simp only [map_mul, toLaurent_X_pow] at hGS ⊢
      have e3 : (T ((A + (2 * m + 4 * (m + 1) * m) : ℕ) : ℤ) : K[T;T⁻¹]) =
          T (A : ℤ) * T (2 * (m : ℤ) + 4 * ((m : ℤ) + 1) * m) := by
        rw [← T_add]
        congr 1
      rw [hPc, hPd, hGS, e3]
      linear_combination (T (A' : ℤ) * T (A : ℤ) * T (2 * (m : ℤ) + 4 * ((m : ℤ) + 1) * m)) * h'
    -- the degrees of the two sides
    have hGS0 : G * S ≠ 0 := mul_ne_zero hG0 hSmon.ne_zero
    have hdeg := congrArg natDegree hE
    rw [natDegree_X_pow_mul _ (mul_ne_zero hPc0 hGS0), natDegree_mul hPc0 hGS0,
      natDegree_mul hG0 hSmon.ne_zero, hSdeg] at hdeg
    have h2 : (X ^ (A + (2 * m + 4 * (m + 1) * m)) * Pd).natDegree ≤
        A + (2 * m + 4 * (m + 1) * m) + (B + 2 * (m + 1) * D) :=
      natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) hPddeg)
    have hQ1 : (m + 1) * D ≤ (m + 1) * m := Nat.mul_le_mul_left _ (by omega)
    have hQ2 : 2 * m ≤ (m + 1) * m := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  -- hence `c` has infinitely many roots
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (T (((2 * (k + (A + B + D + n₀.toNat + 1) + 1) : ℕ) : ℤ)) : K[T;T⁻¹]))
    ?_ fun k => key _ (Nat.le_add_left _ _)
  intro a b hab
  have h1 : t ^ (((2 * (a + (A + B + D + n₀.toNat + 1) + 1) : ℕ) : ℤ)) =
      t ^ (((2 * (b + (A + B + D + n₀.toNat + 1) + 1) : ℕ) : ℤ)) :=
    Units.ext (by rw [laurent_val_zpow t ht, laurent_val_zpow t ht]; exact hab)
  have h2 : t ^ ((((2 * (a + (A + B + D + n₀.toNat + 1) + 1) : ℕ) : ℤ)) -
      (((2 * (b + (A + B + D + n₀.toNat + 1) + 1) : ℕ) : ℤ))) = 1 := by
    rw [zpow_sub, h1, mul_inv_cancel]
  have h3 := laurent_zpow_eq_one t ht h2
  omega

end QHolonomic
