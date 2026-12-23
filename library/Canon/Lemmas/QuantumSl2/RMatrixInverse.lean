import Canon.Lemmas.QuantumSl2.ThetaConvolution

/-!
# The universal `R`-matrix of `U_h(sl₂)` and its inverse

In the completed tensor power `U_h^{⊗̂ n}` the elements `QuantumSl2.rMatrix i j` and
`QuantumSl2.rMatrixInv i j` on two different factors `i ≠ j` are inverse to each other.

The completed tensor power is the quotient of the power series over the free algebra by the
`h`-adic closure `⋂ N, (J + (h ^ N))` of the ideal `J` of relations.  Modulo `J + (h ^ N)` the
series `Θ = ∑ c m F ^ m ⊗ E ^ m` is a finite sum, the generators of different factors commute, and
the product of two such sums with coefficients inverse for the convolution is `1`; the Cartan
parts `exp (± h H ⊗ H / 4)` are inverse already as power series.

## Main results

* `QuantumSl2.cartanWord_mul_cartanWord`: `exp (s h H ⊗ H) exp (t h H ⊗ H) = exp ((s + t) h H ⊗ H)`
  as power series over the free algebra.
* `QuantumSl2.thetaWord_mul_thetaWord_sub_one_mem`: two series `Θ` whose coefficients are
  inverse for the convolution multiply to `1` modulo the closed ideal of relations.
* `QuantumSl2.rMatrix_mul_rMatrixInv`, `QuantumSl2.rMatrixInv_mul_rMatrix`: `R R⁻¹ = 1 = R⁻¹ R`.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2

section Convolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Two finite sums `∑ c m • (x ^ m * y ^ m)` in commuting elements `x`, `y`, whose coefficients
are inverse to each other for the convolution up to degree `N` and whose terms of degree above
`N` vanish, multiply to `1`. -/
theorem sum_smul_mul_sum_smul_eq_one {x y : A} (hxy : Commute x y) (c c' : ℕ → k) (N : ℕ)
    (hcc : ∀ m, m ≤ N →
      ∑ s ∈ Finset.range (m + 1), c s * c' (m - s) = if m = 0 then 1 else 0)
    (hvan : ∀ a b, N < a + b → (c a * c' b) • (x ^ (a + b) * y ^ (a + b)) = 0) :
    (∑ m ∈ Finset.range (N + 1), c m • (x ^ m * y ^ m)) *
      (∑ m ∈ Finset.range (N + 1), c' m • (x ^ m * y ^ m)) = 1 := by
  rw [Finset.sum_mul_sum]
  have hterm : ∀ a b : ℕ, c a • (x ^ a * y ^ a) * c' b • (x ^ b * y ^ b) =
      (c a * c' b) • (x ^ (a + b) * y ^ (a + b)) := by
    intro a b
    have c1 : y ^ a * x ^ b = x ^ b * y ^ a := ((hxy.symm).pow_pow a b).eq
    rw [smul_mul_smul_comm, pow_add, pow_add]
    congr 1
    calc x ^ a * y ^ a * (x ^ b * y ^ b)
        = x ^ a * (y ^ a * x ^ b) * y ^ b := by simp only [mul_assoc]
      _ = x ^ a * x ^ b * (y ^ a * y ^ b) := by
          rw [c1]
          simp only [mul_assoc]
  have hcut : ∀ a ∈ Finset.range (N + 1),
      ∑ b ∈ Finset.range (N + 1), c a • (x ^ a * y ^ a) * c' b • (x ^ b * y ^ b) =
        ∑ b ∈ Finset.range (N + 1 - a), (c a * c' b) • (x ^ (a + b) * y ^ (a + b)) := by
    intro a _
    rw [Finset.sum_congr rfl fun b _ => hterm a b]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun b _ hb => ?_
    rw [Finset.mem_range, not_lt] at hb
    exact hvan a b (by omega)
  rw [Finset.sum_congr rfl hcut,
    ← Finset.sum_range_diag_flip (N + 1) fun a b => (c a * c' b) • (x ^ (a + b) * y ^ (a + b))]
  have hinner : ∀ m ∈ Finset.range (N + 1),
      ∑ s ∈ Finset.range (m + 1), (c s * c' (m - s)) • (x ^ (s + (m - s)) * y ^ (s + (m - s))) =
        (if m = 0 then (1 : k) else 0) • (x ^ m * y ^ m) := by
    intro m hm
    rw [← hcc m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [if_neg hm, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

end Convolution

variable {n : ℕ}

/-! ### The Cartan part -/

/-- The scalar identity behind `exp (s x) exp (t x) = exp ((s + t) x)`. -/
theorem sum_antidiagonal_pow_div_factorial (s t : ℚ) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k,
      s ^ p.1 / (p.1.factorial : ℚ) * (t ^ p.2 / (p.2.factorial : ℚ)) =
        (s + t) ^ k / (k.factorial : ℚ) := by
  have h := congrArg (coeff k) (exp_mul_exp_eq_exp_add (A := ℚ) s t)
  rw [coeff_mul, coeff_rescale, coeff_exp] at h
  have h2 : (s + t) ^ k / (k.factorial : ℚ) =
      (s + t) ^ k * (algebraMap ℚ ℚ) (1 / (k.factorial : ℚ)) := by
    simp [div_eq_mul_inv]
  rw [h2, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  simp [div_eq_mul_inv]

/-- `exp (s h H ⊗ H) exp (t h H ⊗ H) = exp ((s + t) h H ⊗ H)` as power series over the free
algebra. -/
theorem cartanWord_mul_cartanWord (i j : Fin n) (s t : ℚ) :
    cartanWord i j s * cartanWord i j t = cartanWord i j (s + t) := by
  ext k
  rw [coeff_mul]
  simp only [cartanWord, coeff_mk]
  rw [← sum_antidiagonal_pow_div_factorial s t k, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hp]

/-- `exp (0 h H ⊗ H) = 1`. -/
theorem cartanWord_zero (i j : Fin n) : cartanWord i j 0 = 1 := by
  ext k
  rw [cartanWord, coeff_mk, coeff_one]
  rcases k with _ | k
  · simp
  · simp

/-! ### The quasi-`R`-matrix modulo `J + (h ^ N)` -/

/-- The ideal `J + (h ^ N)` of the power series over the free algebra: the relations of
`U_h^{⊗ n}` and the `N`-th power of `h`. -/
abbrev truncIdeal (n N : ℕ) : TwoSidedIdeal (Words n)⟦X⟧ :=
  TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ N}

/-- A series lies in the closed ideal of relations as soon as it lies in every `J + (h ^ N)`. -/
theorem mem_relationIdeal_of_forall {f : (Words n)⟦X⟧} (h : ∀ N, f ∈ truncIdeal n N) :
    f ∈ relationIdeal n :=
  (TwoSidedIdeal.mem_iInf _).2 h

/-- A series whose coefficients below `h ^ N` vanish lies in `J + (h ^ N)`. -/
theorem mem_truncIdeal_of_coeff {N : ℕ} {f : (Words n)⟦X⟧} (h : ∀ k < N, coeff k f = 0) :
    f ∈ truncIdeal n N := by
  obtain ⟨g, rfl⟩ := X_pow_dvd_iff.2 h
  exact (le_sup_right : _ ≤ truncIdeal n N) (TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

/-- `h` in the power series over the free algebra is the image of `h ∈ ℚ⟦h⟧`. -/
theorem algebraMap_X_words : algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ X = X := by
  ext k
  simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]

/-- The coefficients of the product of a scalar series with a constant series. -/
theorem coeff_smul_C (c : ℚ⟦X⟧) (w : Words n) (k : ℕ) :
    coeff k (c • (C w : (Words n)⟦X⟧)) = coeff k c • w := by
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra', coeff_mul_C, coeff_map, Algebra.smul_def]

/-- A scalar series divisible by `h ^ N` acts by zero modulo `J + (h ^ N)`. -/
theorem smul_quotient_eq_zero {N : ℕ} {c : ℚ⟦X⟧} (hc : (X : ℚ⟦X⟧) ^ N ∣ c)
    (q : (truncIdeal n N).ringCon.Quotient) : c • q = 0 := by
  obtain ⟨d, rfl⟩ := hc
  induction q using Quotient.inductionOn' with
  | h a =>
    show (((X ^ N * d : ℚ⟦X⟧) • a : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) = 0
    rw [← RingCon.coe_zero, RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero, mul_smul,
      Algebra.smul_def, map_pow, algebraMap_X_words]
    exact (le_sup_right : _ ≤ truncIdeal n N) (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

/-- Generators of different factors commute modulo `J + (h ^ N)`. -/
theorem commute_wordGen_quotient (N : ℕ) {i j : Fin n} (hij : i ≠ j) (g g' : Generator) :
    Commute ((wordGen i g : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient)
      ((wordGen j g' : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) := by
  show (_ : (truncIdeal n N).ringCon.Quotient) * _ = _ * _
  rw [← RingCon.coe_mul, ← RingCon.coe_mul, RingCon.eq, TwoSidedIdeal.rel_iff]
  exact (le_sup_left : _ ≤ truncIdeal n N) (TwoSidedIdeal.subset_span
    (Or.inr ⟨i, j, g, g', hij, rfl⟩))

/-- Modulo `J + (h ^ N)` the series `Θ = ∑ c m F ^ m ⊗ E ^ m`, with `c m` divisible by `h ^ m`,
is the sum of its terms with `m ≤ N`. -/
theorem thetaWord_quotient {c : ℕ → ℚ⟦X⟧} (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m) (N : ℕ)
    (i j : Fin n) :
    ((thetaWord c i j : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) =
      ∑ m ∈ Finset.range (N + 1), c m •
        (((wordGen i .F : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) ^ m *
          ((wordGen j .E : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) ^ m) := by
  have hsum : (∑ m ∈ Finset.range (N + 1), c m •
        (((wordGen i .F : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) ^ m *
          ((wordGen j .E : (Words n)⟦X⟧) : (truncIdeal n N).ringCon.Quotient) ^ m)) =
      ((∑ m ∈ Finset.range (N + 1), c m • (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m *
        FreeAlgebra.ι ℚ (j, Generator.E) ^ m) : (Words n)⟦X⟧) : (Words n)⟦X⟧) :
          (truncIdeal n N).ringCon.Quotient) := by
    rw [← RingCon.coe_mk', map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [RingCon.coe_mk', RingCon.coe_smul, map_mul, map_pow, map_pow, RingCon.coe_mul,
      RingCon.coe_pow, RingCon.coe_pow]
    rfl
  rw [hsum, RingCon.eq, TwoSidedIdeal.rel_iff]
  refine mem_truncIdeal_of_coeff fun k hk => ?_
  rw [map_sub, map_sum, thetaWord, coeff_mk, sub_eq_zero]
  simp only [coeff_smul_C]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [X_pow_dvd_iff.1 (hc m) k (by omega), zero_smul]

/-- Two series `Θ` on the factors `i ≠ j` whose coefficients are divisible by the powers of `h`
and inverse to each other for the convolution multiply to `1` modulo the closed ideal of
relations. -/
theorem thetaWord_mul_thetaWord_sub_one_mem {c c' : ℕ → ℚ⟦X⟧}
    (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m) (hc' : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c' m)
    (hcc : ∀ m, ∑ s ∈ Finset.range (m + 1), c s * c' (m - s) = if m = 0 then 1 else 0)
    {i j : Fin n} (hij : i ≠ j) :
    thetaWord c i j * thetaWord c' i j - 1 ∈ relationIdeal n := by
  refine mem_relationIdeal_of_forall fun N => ?_
  rw [← TwoSidedIdeal.rel_iff, ← RingCon.eq, RingCon.coe_mul, RingCon.coe_one,
    thetaWord_quotient hc, thetaWord_quotient hc']
  refine sum_smul_mul_sum_smul_eq_one (commute_wordGen_quotient N hij _ _) c c' N
    (fun m _ => hcc m) fun a b hab => smul_quotient_eq_zero ?_ _
  exact dvd_trans (pow_dvd_pow X (by omega : N ≤ a + b))
    (by rw [pow_add]; exact mul_dvd_mul (hc a) (hc' b))

/-! ### The universal `R`-matrix -/

/-- The classes of two series `Θ` on the factors `i ≠ j` with coefficients inverse for the
convolution multiply to `1` in `U_h^{⊗̂ n}`. -/
theorem mk_thetaWord_mul_mk_thetaWord {c c' : ℕ → ℚ⟦X⟧}
    (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m) (hc' : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c' m)
    (hcc : ∀ m, ∑ s ∈ Finset.range (m + 1), c s * c' (m - s) = if m = 0 then 1 else 0)
    {i j : Fin n} (hij : i ≠ j) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c i j) : TensorPower n) *
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c' i j) = 1 := by
  rw [← map_mul, ← map_one (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
  exact RingQuot.mkAlgHom_rel ℚ⟦X⟧ (thetaWord_mul_thetaWord_sub_one_mem hc hc' hcc hij)

/-- `R R⁻¹ = 1` for the universal `R`-matrix of `U_h(sl₂)` on two different factors of the
completed tensor power. -/
theorem rMatrix_mul_rMatrixInv {i j : Fin n} (hij : i ≠ j) :
    rMatrix i j * rMatrixInv i j = 1 := by
  have h1 := mk_thetaWord_mul_mk_thetaWord (n := n) X_pow_dvd_thetaCoeff X_pow_dvd_thetaInvCoeff
    sum_thetaCoeff_mul_thetaInvCoeff hij
  have h2 : cartanWord i j (1 / 4) * cartanWord i j (-1 / 4) = 1 := by
    rw [cartanWord_mul_cartanWord, ← cartanWord_zero i j]
    norm_num
  rw [rMatrix, rMatrixInv, rMatrixWord, rMatrixInvWord, map_mul, map_mul, mul_assoc,
    ← mul_assoc (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord thetaCoeff i j)), h1, one_mul, ← map_mul, h2,
    map_one]

/-- `R⁻¹ R = 1` for the universal `R`-matrix of `U_h(sl₂)` on two different factors of the
completed tensor power. -/
theorem rMatrixInv_mul_rMatrix {i j : Fin n} (hij : i ≠ j) :
    rMatrixInv i j * rMatrix i j = 1 := by
  have h1 := mk_thetaWord_mul_mk_thetaWord (n := n) X_pow_dvd_thetaInvCoeff X_pow_dvd_thetaCoeff
    sum_thetaInvCoeff_mul_thetaCoeff hij
  have h2 : cartanWord i j (-1 / 4) * cartanWord i j (1 / 4) = 1 := by
    rw [cartanWord_mul_cartanWord, ← cartanWord_zero i j]
    norm_num
  rw [rMatrix, rMatrixInv, rMatrixWord, rMatrixInvWord, map_mul, map_mul, mul_assoc,
    ← mul_assoc (RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord i j (-1 / 4))), ← map_mul, h2, map_one,
    one_mul, h1]

end QuantumSl2

end
