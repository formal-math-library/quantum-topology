import Canon.Lemmas.MatrixFactorization.QuotientBases

/-!
# Multiplication by the variable in the adapted bases of a quotient by a monic polynomial

Let `P` be a monic polynomial of degree `r` in `y` over `S = ℚ[x_i]`, and write
`P = y v + P(0)`.  In the bases `1, y, …, y^(r-2), v` and `y, y², …, y^(r-1), 1` of `S[y]/(P)`
(`MatrixFactorization.srcMat`, `MatrixFactorization.tgtMat`) the multiplication by `y` is
diagonal, with the entries `1, …, 1, -P(0)`, and so is the multiplication by `θ v` back, with the
entries `-θ P(0), …, -θ P(0), θ`.  The multiplication by `ν (y - δ)` from the quotient by a monic
polynomial of degree `r` to the quotient by one of degree `r + 1` takes the last element of the
first basis to `ν` times the last element of the first basis of the target, up to the other
basis elements.

## Main results

* `MatrixFactorization.sum_quotMat_mul_coeff`: the matrix of `p ↦ q p mod G` applied to the
  coefficients of a polynomial.
* `MatrixFactorization.srcPoly`, `MatrixFactorization.tgtPoly`: the polynomials whose
  coefficients are the columns of `srcMat P r` and `tgtMat κ r`.
* `MatrixFactorization.quotMat_X_mul_srcMat`, `MatrixFactorization.quotMat_divX_mul_tgtMat`,
  `MatrixFactorization.srcInv_mul_quotMat_mul_srcMat_last`: the three identities.
-/

open Polynomial

namespace MatrixFactorization

variable {κ : Type} {r : ℕ}

/-- The matrix of `p ↦ q p mod G`, applied to the coefficients of a polynomial `p` of degree less
than `r`, gives the coefficients of the remainder of `q p` modulo `G`. -/
theorem sum_quotMat_mul_coeff (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ)
    (q : (MvPolynomial κ ℚ)[X]) {p : (MvPolynomial κ ℚ)[X]} (hp : p.degree < r) (i : Fin r') :
    ∑ k : Fin r, quotMat G r r' q i k * p.coeff k = ((q * p) %ₘ G).coeff i := by
  have e : q * p = ∑ k : Fin r, p.coeff k • (q * X ^ (k : ℕ)) := by
    conv_lhs => rw [eq_sum_fin_of_degree_lt hp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul]
    ring
  rw [e, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, quotMat_apply, mul_comm]

/-- The polynomial whose coefficients form the `j`-th column of `srcMat P r`: the power `yʲ`, or
`v = (P - P(0)) / y` for the last column. -/
noncomputable def srcPoly (P : (MvPolynomial κ ℚ)[X]) (r : ℕ) (j : Fin r) :
    (MvPolynomial κ ℚ)[X] :=
  if (j : ℕ) + 1 = r then P.divX else X ^ (j : ℕ)

/-- The entries of `srcMat P r` are the coefficients of the polynomials `srcPoly P r j`. -/
theorem srcMat_apply_eq_coeff (P : (MvPolynomial κ ℚ)[X]) (k j : Fin r) :
    srcMat P r k j = (srcPoly P r j).coeff k := by
  rw [srcMat_apply, srcPoly]
  split_ifs with h1 h2
  · rw [coeff_divX]
  · rw [h2, coeff_X_pow, if_pos rfl]
  · rw [coeff_X_pow, if_neg fun e => h2 (Fin.ext e)]

/-- The polynomials `srcPoly P r j` have degree less than `r`. -/
theorem degree_srcPoly_lt {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic) (hr : P.natDegree = r)
    (j : Fin r) : (srcPoly P r j).degree < r := by
  rw [srcPoly]
  split_ifs with h
  · have h1 : P.divX.degree < P.degree := degree_divX_lt hP.ne_zero
    rwa [degree_eq_natDegree hP.ne_zero, hr] at h1
  · rw [degree_X_pow]
    exact_mod_cast j.2

/-- The polynomial whose coefficients form the `j`-th column of `tgtMat κ r`: the power
`y^(j+1)`, or `1` for the last column. -/
noncomputable def tgtPoly (κ : Type) (r : ℕ) (j : Fin r) : (MvPolynomial κ ℚ)[X] :=
  if (j : ℕ) + 1 = r then 1 else X ^ ((j : ℕ) + 1)

/-- The entries of `tgtMat κ r` are the coefficients of the polynomials `tgtPoly κ r j`. -/
theorem tgtMat_apply_eq_coeff (k j : Fin r) : tgtMat κ r k j = (tgtPoly κ r j).coeff k := by
  rw [tgtMat_apply, tgtPoly]
  by_cases h : (j : ℕ) + 1 = r
  · rw [if_pos h, if_pos h, coeff_one]
  · rw [if_neg h, if_neg h, coeff_X_pow]

/-- The polynomials `tgtPoly κ r j` have degree less than `r`. -/
theorem degree_tgtPoly_lt (j : Fin r) : (tgtPoly κ r j).degree < r := by
  rw [tgtPoly]
  split_ifs with h
  · rw [degree_one]
    exact_mod_cast j.pos
  · rw [degree_X_pow]
    have := j.2
    exact_mod_cast (by omega : (j : ℕ) + 1 < r)

/-- The product of the matrix of `p ↦ q p mod G` with `srcMat P r`, entrywise. -/
theorem quotMat_mul_srcMat_apply {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (G : (MvPolynomial κ ℚ)[X]) (r' : ℕ) (q : (MvPolynomial κ ℚ)[X])
    (i : Fin r') (j : Fin r) :
    (quotMat G r r' q * srcMat P r) i j = ((q * srcPoly P r j) %ₘ G).coeff i := by
  rw [Matrix.mul_apply, ← sum_quotMat_mul_coeff G r r' q (degree_srcPoly_lt hP hr j) i]
  exact Finset.sum_congr rfl fun k _ => by rw [srcMat_apply_eq_coeff]

/-- The product of the matrix of `p ↦ q p mod G` with `tgtMat κ r`, entrywise. -/
theorem quotMat_mul_tgtMat_apply (G : (MvPolynomial κ ℚ)[X]) (r' : ℕ)
    (q : (MvPolynomial κ ℚ)[X]) (i : Fin r') (j : Fin r) :
    (quotMat G r r' q * tgtMat κ r) i j = ((q * tgtPoly κ r j) %ₘ G).coeff i := by
  rw [Matrix.mul_apply, ← sum_quotMat_mul_coeff G r r' q (degree_tgtPoly_lt j) i]
  exact Finset.sum_congr rfl fun k _ => by rw [tgtMat_apply_eq_coeff]

/-- Multiplication by `y` takes the basis `1, …, y^(r-2), v` of the quotient by `P` to the basis
`y, …, y^(r-1), 1` multiplied by `1, …, 1, -P(0)`. -/
theorem quotMat_X_mul_srcMat {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic) (hr : P.natDegree = r) :
    quotMat P r r X * srcMat P r
      = tgtMat κ r *
          Matrix.diagonal fun j : Fin r => if (j : ℕ) + 1 = r then -P.coeff 0 else 1 := by
  refine Matrix.ext fun i j => ?_
  rw [quotMat_mul_srcMat_apply hP hr, Matrix.mul_diagonal, tgtMat_apply, srcPoly]
  have hdeg : P.degree = r := by rw [degree_eq_natDegree hP.ne_zero, hr]
  by_cases h : (j : ℕ) + 1 = r
  · have e : (X * P.divX) %ₘ P = -C (P.coeff 0) := by
      have h1 : (X * P.divX) %ₘ P = (-C (P.coeff 0)) %ₘ P := by
        refine modByMonic_eq_of_dvd_sub hP ?_
        have h2 : X * P.divX - -C (P.coeff 0) = P := by
          conv_rhs => rw [← divX_mul_X_add P]
          ring
        rw [h2]
      rw [h1, (modByMonic_eq_self_iff hP).2]
      rw [degree_neg, hdeg]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast j.pos)
    rw [if_pos h, if_pos h, if_pos h, e, coeff_neg, coeff_C]
    split_ifs <;> simp
  · have hlt : (j : ℕ) + 1 < r := by
      have := j.2
      omega
    have e : (X * X ^ (j : ℕ)) %ₘ P = X ^ ((j : ℕ) + 1) := by
      rw [← pow_succ', (modByMonic_eq_self_iff hP).2]
      rw [degree_X_pow, hdeg]
      exact_mod_cast hlt
    rw [if_neg h, if_neg h, if_neg h, e, coeff_X_pow, mul_one]

/-- The remainder of `θ v y^(j+1)` modulo `P = y v + P(0)` is `-θ P(0) yʲ`, for `j` less than
the degree of `P`. -/
theorem C_mul_divX_mul_X_pow_modByMonic {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (θ : MvPolynomial κ ℚ) {j : ℕ} (hj : j < P.natDegree) :
    (C θ * P.divX * X ^ (j + 1)) %ₘ P = C (-(θ * P.coeff 0)) * X ^ j := by
  have h1 : (C θ * P.divX * X ^ (j + 1)) %ₘ P = (C (-(θ * P.coeff 0)) * X ^ j) %ₘ P := by
    refine modByMonic_eq_of_dvd_sub hP ?_
    have h2 : C θ * P.divX * X ^ (j + 1) - C (-(θ * P.coeff 0)) * X ^ j
        = P * (C θ * X ^ j) := by
      conv_rhs => rw [← divX_mul_X_add P]
      rw [C_neg, C_mul, pow_succ]
      ring
    rw [h2]
    exact dvd_mul_right _ _
  rw [h1, (modByMonic_eq_self_iff hP).2]
  rw [degree_eq_natDegree hP.ne_zero]
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast hj)

/-- Multiplication by `θ v` takes the basis `y, …, y^(r-1), 1` of the quotient by `P` to the
basis `1, …, y^(r-2), v` multiplied by `-θ P(0), …, -θ P(0), θ`. -/
theorem quotMat_divX_mul_tgtMat {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (θ : MvPolynomial κ ℚ) :
    quotMat P r r (C θ * P.divX) * tgtMat κ r
      = srcMat P r * Matrix.diagonal fun j : Fin r =>
          if (j : ℕ) + 1 = r then θ else -(θ * P.coeff 0) := by
  refine Matrix.ext fun i j => ?_
  rw [quotMat_mul_tgtMat_apply, Matrix.mul_diagonal, srcMat_apply, tgtPoly]
  by_cases h : (j : ℕ) + 1 = r
  · have e : (C θ * P.divX * 1) %ₘ P = C θ * P.divX := by
      rw [mul_one, (modByMonic_eq_self_iff hP).2]
      refine lt_of_le_of_lt ?_ (degree_divX_lt hP.ne_zero)
      rw [← smul_eq_C_mul]
      exact degree_smul_le _ _
    rw [if_pos h, if_pos h, if_pos h, e, coeff_C_mul, coeff_divX, mul_comm]
  · rw [if_neg h, if_neg h, if_neg h,
      C_mul_divX_mul_X_pow_modByMonic hP θ (hr ▸ j.2), coeff_C_mul, coeff_X_pow]
    by_cases h' : i = j
    · rw [if_pos h', if_pos (congrArg Fin.val h')]
      ring
    · rw [if_neg h', if_neg fun e' => h' (Fin.ext e')]
      ring

/-- The coefficients of `ν (y - δ) p`. -/
theorem coeff_C_mul_X_sub_C_mul (ν δ : MvPolynomial κ ℚ) (p : (MvPolynomial κ ℚ)[X]) (k : ℕ) :
    (C ν * (X - C δ) * p).coeff (k + 1) = ν * (p.coeff k - δ * p.coeff (k + 1)) := by
  have e : C ν * (X - C δ) * p = C ν * (p * X) - C (ν * δ) * p := by
    rw [C_mul]
    ring
  rw [e, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_C_mul]
  ring

/-- Multiplication by `ν (y - δ)` from the quotient by `P'`, of degree `r`, to the quotient by
`P''`, of degree `r + 1`: in the bases `1, …, y^(r-2), v'` and `1, …, y^(r-1), v''`, the
coordinate at `v''` of the image of the `j`-th basis element is `ν` for `v'` and `0`
otherwise. -/
theorem srcInv_mul_quotMat_mul_srcMat_last {P' P'' : (MvPolynomial κ ℚ)[X]} (hP' : P'.Monic)
    (hr' : P'.natDegree = r) (hP'' : P''.Monic) (hr'' : P''.natDegree = r + 1)
    (ν δ : MvPolynomial κ ℚ) (j : Fin r) :
    (srcInv P'' (r + 1) * quotMat P'' r (r + 1) (C ν * (X - C δ)) * srcMat P' r) (Fin.last r) j
      = if (j : ℕ) + 1 = r then ν else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := j.2; omega⟩
  have hrow : ∀ l : Fin (m + 1 + 1), srcInv P'' (m + 1 + 1) (Fin.last (m + 1)) l
      = if l = Fin.last (m + 1) then 1 else 0 := by
    intro l
    rw [srcInv_apply]
    by_cases hl : l = Fin.last (m + 1)
    · subst hl
      simp
    · have hl' : ¬ (l : ℕ) + 1 = m + 1 + 1 := fun e => hl (Fin.ext (by simpa using e))
      rw [if_neg hl', if_neg hl, if_neg fun e => hl e.symm]
  have hdeg : (srcPoly P' (m + 1) j).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    degree_srcPoly_lt hP' hr' j
  have hnr : (C ν * (X - C δ) * srcPoly P' (m + 1) j) %ₘ P''
      = C ν * (X - C δ) * srcPoly P' (m + 1) j := by
    refine (modByMonic_eq_self_iff hP'').2 ?_
    rw [degree_eq_natDegree hP''.ne_zero, hr'', degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_C_mul_X_sub_C_mul,
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast (by omega : m + 1 ≤ k))),
      coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (by exact_mod_cast (by omega : m + 1 ≤ k + 1)))]
    ring
  have hlast : (srcPoly P' (m + 1) j).coeff m = if (j : ℕ) + 1 = m + 1 then 1 else 0 := by
    rw [srcPoly]
    by_cases h : (j : ℕ) + 1 = m + 1
    · rw [if_pos h, if_pos h, coeff_divX, ← hr']
      exact hP'.coeff_natDegree
    · rw [if_neg h, if_neg h, coeff_X_pow, if_neg fun e => h (by omega)]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Fin.last (m + 1)), hrow,
    if_pos rfl, one_mul, quotMat_mul_srcMat_apply hP' hr', hnr]
  · rw [Fin.val_last, coeff_C_mul_X_sub_C_mul, hlast, coeff_eq_zero_of_degree_lt hdeg]
    split_ifs <;> ring
  · intro l _ hl
    rw [hrow, if_neg hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end MatrixFactorization
