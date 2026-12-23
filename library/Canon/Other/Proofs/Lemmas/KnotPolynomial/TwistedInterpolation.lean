import Canon.Other.Proofs.Lemmas.Algebra.NodeInterpolation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesCongruence

/-!
# Congruent sequences with quadratic exponents

Let a sequence of Laurent polynomials in `A` agree in the colours `n` and `i` modulo `X n - X i`,
`X n = A ^ (4n) + A ^ (-4n)`, and let its highest exponent be `4Qn² + βn + γ`, its lowest
`4Qn² - β'n - γ'`. Multiplied by `A ^ (-4Qn²)` it still has these congruences up to a fixed factor,
and its width is linear in `n`. So interpolation at enough colours makes it the value at `X n` of a
fixed polynomial, whose highest exponent grows in `n` with a slope `≥ 0`: so `0 ≤ β`.

## Main results

* `Canon.colourVariable_sub_dvd_twist`
* `Canon.slope_nonneg_of_congr`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

/-- `A ^ a - 1` divides `A ^ (az) - 1`. -/
theorem T_sub_one_dvd_T_mul_sub_one (a z : ℤ) :
    (T a - 1 : ℤ[T;T⁻¹]) ∣ T (a * z) - 1 := by
  have hnat : ∀ k : ℕ, (T a - 1 : ℤ[T;T⁻¹]) ∣ T (a * k) - 1 := fun k => by
    rw [mul_comm, ← T_pow]
    exact sub_one_dvd_pow_sub_one _ k
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact hnat k
  · obtain ⟨u, hu⟩ := hnat k
    refine ⟨-T (-(a * k)) * u, ?_⟩
    have h1 : (T (-(a * k)) : ℤ[T;T⁻¹]) * T (a * k) = 1 := by rw [← T_add]; simp
    rw [mul_neg, mul_left_comm, ← hu]
    linear_combination h1

/-- `A ^ (2m) - A ^ (-2m)` divides what `A ^ (4m) - 1` does. -/
theorem T_gap_dvd {m : ℤ} {Y : ℤ[T;T⁻¹]} (h : T (4 * m) - 1 ∣ Y) :
    T (2 * m) - T (-(2 * m)) ∣ Y := by
  refine dvd_trans ⟨T (2 * m), ?_⟩ h
  rw [sub_mul, ← T_add, ← T_add, neg_add_cancel, T_zero]
  ring_nf

/-- The difference of two colour variables is a product of two gaps. -/
theorem colourVariable_sub (n i : ℤ) :
    colourVariable n - colourVariable i =
      (T (2 * (n + i)) - T (-(2 * (n + i)))) * (T (2 * (n - i)) - T (-(2 * (n - i)))) := by
  simp only [colourVariable, sub_mul, mul_sub, ← T_add]
  ring_nf

/-- A congruence survives the twist by `A ^ (-4Qn²)` up to the factor `A ^ (4i) - A ^ (-4i)`. -/
theorem colourVariable_sub_dvd_twist {Y Y' : ℤ[T;T⁻¹]} (Q n i : ℤ)
    (h : colourVariable n - colourVariable i ∣ Y - Y') :
    colourVariable n - colourVariable i ∣
      (T (4 * i) - T (-(4 * i))) * (T (-(4 * Q * n ^ 2)) * Y - T (-(4 * Q * i ^ 2)) * Y') := by
  have htwist : ∀ m m' : ℤ, m * m' = n ^ 2 - i ^ 2 →
      T (2 * m) - T (-(2 * m)) ∣ T (-(4 * Q * n ^ 2)) - T (-(4 * Q * i ^ 2)) := fun m m' hm => by
    have : (T (-(4 * Q * n ^ 2)) - T (-(4 * Q * i ^ 2)) : ℤ[T;T⁻¹]) =
        T (-(4 * Q * i ^ 2)) * (T (4 * m * (-Q * m')) - 1) := by
      rw [mul_sub, mul_one, ← T_add,
        show -(4 * Q * i ^ 2) + 4 * m * (-Q * m') = -(4 * Q * n ^ 2) by
          linear_combination -4 * Q * hm]
    rw [this]
    exact (T_gap_dvd (T_sub_one_dvd_T_mul_sub_one _ _)).mul_left _
  rw [colourVariable_sub] at h ⊢
  rw [show T (-(4 * Q * n ^ 2)) * Y - T (-(4 * Q * i ^ 2)) * Y' =
    T (-(4 * Q * n ^ 2)) * (Y - Y') + (T (-(4 * Q * n ^ 2)) - T (-(4 * Q * i ^ 2))) * Y' by ring,
    mul_add (T (4 * i) - T (-(4 * i)))]
  refine dvd_add ((h.mul_left _).mul_left _) ?_
  rw [← mul_assoc]
  refine Dvd.dvd.mul_right (mul_dvd_mul_of_dvd_of_bezout (htwist (n + i) (n - i) (by ring))
    (htwist (n - i) (n + i) (by ring)) (u := T (2 * i - 2 * n))
    (w := -T (-(2 * i) - 2 * n)) ?_) _
  simp only [mul_sub, neg_mul, ← T_add]
  ring_nf

/-- A bound on the degree of a difference. -/
theorem unbotD_degree_sub_le {f g : ℤ[T;T⁻¹]} {B : ℤ} (hfg : f - g ≠ 0)
    (hf : f ≠ 0 → f.degree.unbotD 0 ≤ B) (hg : g ≠ 0 → g.degree.unbotD 0 ≤ B) :
    (f - g).degree.unbotD 0 ≤ B := by
  have key : ∀ p : ℤ[T;T⁻¹], (p ≠ 0 → p.degree.unbotD 0 ≤ B) → ∀ e, B < e → p.coeff e = 0 := by
    intro p hp e he
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · obtain ⟨a, -, ha⟩ := exists_hasTopTerm_of_ne_zero hp0
      exact ha.1 e ((hp hp0).trans_lt he)
  obtain ⟨a, ha, htop⟩ := exists_hasTopTerm_of_ne_zero hfg
  by_contra hlt
  push Not at hlt
  exact ha (htop.2.symm.trans (by simp [key f hf _ hlt, key g hg _ hlt]))

/-- A polynomial at the colour variable has, at large colours, a top exponent affine in the colour
with slope four times its degree. -/
theorem exists_unbotD_degree_eval_colourVariable {p : Polynomial ℤ[T;T⁻¹]} (hp : p ≠ 0) :
    ∃ c M : ℤ, ∀ n : ℤ, M ≤ n → p.eval (colourVariable n) ≠ 0 ∧
      (p.eval (colourVariable n)).degree.unbotD 0 = 4 * n * p.natDegree + c := by
  classical
  have htop : ∀ i, ∃ (e a : ℤ), (p.coeff i ≠ 0 → a ≠ 0) ∧ HasTopTerm (p.coeff i) e a := fun i => by
    rcases eq_or_ne (p.coeff i) 0 with h | h
    · exact ⟨0, 0, fun h' => absurd h h', by rw [h]; exact hasTopTerm_zero 0⟩
    · obtain ⟨a, ha, he⟩ := exists_hasTopTerm_of_ne_zero h
      exact ⟨_, a, fun _ => ha, he⟩
  choose e a ha he using htop
  obtain ⟨M, hM⟩ := ((Finset.range p.natDegree).image fun i => e i - e p.natDegree).bddAbove
  refine ⟨e p.natDegree, max M 0 + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℤ) < n := by omega
  have hX : HasTopTerm (colourVariable n) (4 * n) 1 := by
    have h := (hasTopTerm_C_mul_T (1 : ℤ) (4 * n)).add
      ((hasTopTerm_C_mul_T (1 : ℤ) (-(4 * n))).of_lt (show -(4 * n) < 4 * n by omega))
    simpa [colourVariable] using h
  have hlead : a p.natDegree ≠ 0 := ha _ (by simpa using hp)
  have hsum : HasTopTerm (p.eval (colourVariable n)) (e p.natDegree + p.natDegree * (4 * n))
      (∑ i ∈ Finset.range (p.natDegree + 1), if i = p.natDegree then a i else 0) := by
    rw [Polynomial.eval_eq_sum_range]
    refine hasTopTerm_sum _ fun i hi => ?_
    have h1 := (he i).mul (hX.pow i)
    rw [one_pow, mul_one] at h1
    rcases eq_or_ne i p.natDegree with rfl | hne
    · simpa using h1
    · rw [if_neg hne]
      refine h1.of_lt ?_
      have hi' : i < p.natDegree := lt_of_le_of_ne (Finset.mem_range_succ_iff.1 hi) hne
      have h2 : e i - e p.natDegree ≤ M :=
        hM (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi'))
      have h3 : 4 * n ≤ ((p.natDegree : ℤ) - i) * (4 * n) :=
        le_mul_of_one_le_left (by omega) (by omega)
      have := le_max_left M 0
      linarith [sub_mul (p.natDegree : ℤ) (i : ℤ) (4 * n)]
  rw [Finset.sum_ite_eq', if_pos (Finset.self_mem_range_succ _)] at hsum
  refine ⟨hsum.ne_zero hlead, ?_⟩
  rw [hsum.degree_eq hlead, WithBot.unbotD_coe]
  ring

/-- The lowest exponent of a polynomial at the colour variable, likewise. -/
theorem exists_unbotD_degree_invert_eval_colourVariable {p : Polynomial ℤ[T;T⁻¹]} (hp : p ≠ 0) :
    ∃ c M : ℤ, ∀ n : ℤ, M ≤ n →
      (invert (p.eval (colourVariable n))).degree.unbotD 0 = 4 * n * p.natDegree + c := by
  set φ := (invert (R := ℤ)).toRingHom
  obtain ⟨c, M, h⟩ := exists_unbotD_degree_eval_colourVariable
    ((Polynomial.map_ne_zero_iff (f := φ) (invert (R := ℤ)).injective).2 hp)
  refine ⟨c, M, fun n hn => ?_⟩
  have hX : φ (colourVariable n) = colourVariable n := by
    simp [φ, colourVariable, add_comm]
  have hev : (p.map φ).eval (colourVariable n) = φ (p.eval (colourVariable n)) := by
    conv_lhs => rw [← hX]
    exact (Polynomial.eval_map _ _).trans (Polynomial.eval₂_at_apply φ _)
  have := (h n hn).2
  rw [hev, Polynomial.natDegree_map_eq_of_injective (f := φ) (invert (R := ℤ)).injective] at this
  exact this

/-- A congruent sequence with exponents from `4Qn² - β'n - γ'` up to `4Qn² + βn + γ` has
`0 ≤ β`. -/
theorem slope_nonneg_of_congr {f : ℕ → ℤ[T;T⁻¹]}
    (hcongr : ∀ i n : ℕ, 1 ≤ i → 1 ≤ n → colourVariable n - colourVariable i ∣ f n - f i)
    {Q β γ β' γ' : ℤ} {N : ℕ} (hne : ∀ n, N ≤ n → f n ≠ 0)
    (htop : ∀ n, N ≤ n → (f n).degree.unbotD 0 = 4 * Q * (n : ℤ) ^ 2 + β * n + γ)
    (hbot : ∀ n, N ≤ n → (invert (f n)).degree.unbotD 0 = -(4 * Q * (n : ℤ) ^ 2) + β' * n + γ') :
    0 ≤ β := by
  classical
  set k : ℕ := (max (max β β') 0).toNat + 1 with hk
  have hgap : ∀ i : ℕ, 1 ≤ i → (T (4 * (i : ℤ)) - T (-(4 * (i : ℤ))) : ℤ[T;T⁻¹]) ≠ 0 :=
    fun i hi h => by
      have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (4 * (i : ℤ))) h
      simp [LaurentPolynomial.T_apply, show -(4 * (i : ℤ)) ≠ 4 * i by omega] at this
  have hinj : Set.InjOn (fun i : ℕ => colourVariable i) (Icc 1 k : Finset ℕ) := by
    intro i hi j hj h
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (4 * (i : ℤ))) h
    simp [colourVariable, LaurentPolynomial.T_apply, show -(4 * (i : ℤ)) ≠ 4 * i by omega,
      show -(4 * (j : ℤ)) ≠ 4 * i by omega] at this
    exact this.symm
  obtain ⟨E, hE, H, hH, hint⟩ := exists_prod_dvd_sub_eval (Icc 1 k) (fun i : ℕ => colourVariable i)
    (fun i => T (-(4 * Q * (i : ℤ) ^ 2)) * f i)
    (fun i => T (4 * (i : ℤ)) - T (-(4 * (i : ℤ)))) hinj fun i hi => hgap i (mem_Icc.1 hi).1
  set P : Polynomial ℤ[T;T⁻¹] :=
    ∏ i ∈ Icc 1 k, (Polynomial.X - Polynomial.C (colourVariable (i : ℕ))) with hP
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hPd : P.natDegree = k := by
    rw [hP, Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero _]
    simp
  obtain ⟨cP, MP, hP1⟩ := exists_unbotD_degree_eval_colourVariable hPm.ne_zero
  obtain ⟨cP', MP', hP2⟩ := exists_unbotD_degree_invert_eval_colourVariable hPm.ne_zero
  set G : ℕ → ℤ[T;T⁻¹] := fun n => E * (T (-(4 * Q * (n : ℤ) ^ 2)) * f n)
  have hG : ∀ n, N ≤ n → G n ≠ 0 ∧
      (G n).degree.unbotD 0 = E.degree.unbotD 0 + β * n + γ ∧
      (invert (G n)).degree.unbotD 0 = (invert E).degree.unbotD 0 + β' * n + γ' := fun n hn => by
    have hT : ∀ z : ℤ, (T z : ℤ[T;T⁻¹]) ≠ 0 := fun z => (isUnit_T z).ne_zero
    refine ⟨mul_ne_zero hE (mul_ne_zero (hT _) (hne n hn)), ?_, ?_⟩
    · rw [unbotD_degree_mul hE (mul_ne_zero (hT _) (hne n hn)),
        unbotD_degree_mul (hT _) (hne n hn), degree_T, WithBot.unbotD_coe, htop n hn]
      ring
    · rw [map_mul, map_mul, invert_T, unbotD_degree_mul (by simpa using hE)
          (mul_ne_zero (hT _) (by simpa using hne n hn)),
        unbotD_degree_mul (hT _) (by simpa using hne n hn), degree_T, WithBot.unbotD_coe, hbot n hn]
      ring
  -- With `H = 0` the bounds below hold for every value of the two constants.
  obtain ⟨cH, cH', MH, hH12⟩ : ∃ cH cH' MH : ℤ, H ≠ 0 → ∀ n : ℤ, MH ≤ n →
      (H.eval (colourVariable n)).degree.unbotD 0 = 4 * n * H.natDegree + cH ∧
      (invert (H.eval (colourVariable n))).degree.unbotD 0 = 4 * n * H.natDegree + cH' := by
    rcases eq_or_ne H 0 with h0 | h0
    · exact ⟨0, 0, 0, fun h => absurd h0 h⟩
    obtain ⟨c, M, h⟩ := exists_unbotD_degree_eval_colourVariable h0
    obtain ⟨c', M', h'⟩ := exists_unbotD_degree_invert_eval_colourVariable h0
    exact ⟨c, c', max M M', fun _ n hn =>
      ⟨(h n (le_of_max_le_left hn)).2, h' n (le_of_max_le_right hn)⟩⟩
  set C₁ := max (E.degree.unbotD 0 + γ) cH
  set C₂ := max ((invert E).degree.unbotD 0 + γ') cH'
  have hβ : β ≤ 4 * ((k : ℤ) - 1) ∧ β' ≤ 4 * ((k : ℤ) - 1) := by omega
  -- A nonzero multiple of the product is too wide for a large colour.
  have heq : ∀ n : ℕ, N ≤ n → 1 ≤ n → MH ≤ n → MP ≤ n → MP' ≤ n →
      C₁ + C₂ - cP - cP' < 8 * (n : ℤ) → G n = H.eval (colourVariable n) := by
    intro n hn hn1 hnH hnP hnP' hbig
    by_contra hne'
    obtain ⟨R, hR⟩ := hint (colourVariable n) (T (-(4 * Q * (n : ℤ) ^ 2)) * f n) fun i hi =>
      colourVariable_sub_dvd_twist Q n i (hcongr i n (mem_Icc.1 hi).1 hn1)
    have hR' : G n - H.eval (colourVariable n) = P.eval (colourVariable n) * R := by
      simpa [G, hP, Polynomial.eval_prod] using hR
    have hZ : G n - H.eval (colourVariable n) ≠ 0 := sub_ne_zero.2 hne'
    have hR0 : R ≠ 0 := fun h => hZ (by rw [hR', h, mul_zero])
    obtain ⟨hP0, hP1'⟩ := hP1 n hnP
    obtain ⟨-, hG1, hG2⟩ := hG n hn
    have hdeg : H ≠ 0 → 4 * (n : ℤ) * H.natDegree ≤ 4 * n * ((k : ℤ) - 1) := fun h0 => by
      have : H.natDegree < k := by
        have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 hH
        simpa using this
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hb : β * n ≤ 4 * n * ((k : ℤ) - 1) ∧ β' * n ≤ 4 * n * ((k : ℤ) - 1) :=
      ⟨(mul_le_mul_of_nonneg_right hβ.1 (Int.natCast_nonneg n)).trans (le_of_eq (by ring)),
        (mul_le_mul_of_nonneg_right hβ.2 (Int.natCast_nonneg n)).trans (le_of_eq (by ring))⟩
    have z1 : (G n - H.eval (colourVariable n)).degree.unbotD 0 ≤ 4 * n * ((k : ℤ) - 1) + C₁ :=
      unbotD_degree_sub_le hZ
        (fun _ => by rw [hG1]; linarith [hb.1, le_max_left (E.degree.unbotD 0 + γ) cH])
        fun h => by
          have h0 : H ≠ 0 := fun h0 => h (by simp [h0])
          rw [(hH12 h0 n hnH).1]
          linarith [hdeg h0, le_max_right (E.degree.unbotD 0 + γ) cH]
    have z2 : (invert (G n) - invert (H.eval (colourVariable n))).degree.unbotD 0 ≤
        4 * n * ((k : ℤ) - 1) + C₂ :=
      unbotD_degree_sub_le (fun h => hZ ((invert (R := ℤ)).injective (by rwa [map_sub, map_zero])))
        (fun _ => by
          rw [hG2]
          linarith [hb.2, le_max_left ((invert E).degree.unbotD 0 + γ') cH'])
        fun h => by
          have h0 : H ≠ 0 := fun h0 => h (by simp [h0])
          rw [(hH12 h0 n hnH).2]
          linarith [hdeg h0, le_max_right ((invert E).degree.unbotD 0 + γ') cH']
    rw [← map_sub, hR', map_mul, unbotD_degree_mul (by simpa using hP0) (by simpa using hR0),
      hP2 n hnP', hPd] at z2
    rw [hR', unbotD_degree_mul hP0 hR0, hP1', hPd] at z1
    have hw : 0 ≤ R.degree.unbotD 0 + (invert R).degree.unbotD 0 := by
      obtain ⟨b, hb', h'⟩ := exists_hasTopTerm_of_ne_zero (f := invert R) (by simpa using hR0)
      obtain ⟨b₀, -, h₀⟩ := exists_hasTopTerm_of_ne_zero hR0
      by_contra hlt
      refine hb' (h'.2.symm.trans ?_)
      rw [invert_apply]
      exact h₀.1 _ (by omega)
    linarith
  set n₀ : ℕ := N + 1 + MH.toNat + MP.toNat + MP'.toNat + (C₁ + C₂ - cP - cP').toNat with hn₀
  have h₁ := heq n₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₂ := heq (n₀ + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h0 : H ≠ 0 := fun h0 => (hG n₀ (by omega)).1 (by rw [h₁, h0, Polynomial.eval_zero])
  have d₁ := (hG n₀ (by omega)).2.1
  have d₂ := (hG (n₀ + 1) (by omega)).2.1
  rw [h₁, (hH12 h0 n₀ (by omega)).1] at d₁
  rw [h₂, (hH12 h0 ((n₀ + 1 : ℕ) : ℤ) (by omega)).1] at d₂
  push_cast at d₂
  linarith [Int.natCast_nonneg H.natDegree]

end Canon

end
