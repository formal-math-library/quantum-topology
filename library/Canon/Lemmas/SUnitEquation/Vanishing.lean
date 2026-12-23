import Canon.Lemmas.SUnitEquation.AbsoluteValue
import Canon.Lemmas.SUnitEquation.Gauge
import Canon.Lemmas.SUnitEquation.VanishingCoeff
import Canon.Lemmas.SUnitEquation.VanishingEstimates
import Canon.Lemmas.SUnitEquation.VanishingSpan

/-!
# The vanishing step of the Subspace Theorem

A multihomogeneous polynomial `P` with small integer coefficients, all of whose monomials in the
coordinates of the forms of every place are balanced, has a large index along hyperplanes
spanned by `S`-integral points of small boxes (`SUnitEquation.indexGE_of_isBalanced`, the
lemma NLM-L4 of the proof of the theorem of the next-to-last minimum).

A point of the product of the hyperplanes is `∑ a, z (h, a) • y h a`, so it suffices that the
polynomial `R (z) = P' (∑ a, z (h, a) • y h a)` vanishes, for every Hasse derivative `P'` of
small order. The coefficients of `R` are `S`-integers; at each place their absolute value is
bounded through the coordinates of the forms of that place
(`SUnitEquation.abv_coeff_le_exp`, from `SUnitEquation.absoluteValue_coeff_aeval_hasseDeriv_le`),
and the product of the bounds over the places is less than `1`, so by the product formula the
coefficients vanish.

* `SUnitEquation.Place.absoluteValue`, `SUnitEquation.Place.exponent`: the absolute value of a
  place and the exponent of its normalisation.
* `SUnitEquation.abv_coeff_le_exp`: the estimate at one place.
* `SUnitEquation.indexGE_of_isBalanced`: the vanishing step.
-/

open NumberField Finset

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The absolute value of a place, not normalised: the absolute value of an infinite place, the
value of a finite place. -/
noncomputable def Place.absoluteValue : Place K S → AbsoluteValue K ℝ
  | Sum.inl w => w.1
  | Sum.inr w => (w : FinitePlace K).1

/-- The exponent of the normalisation of the absolute value of a place: the multiplicity of an
infinite place, `1` for a finite place. -/
noncomputable def Place.exponent : Place K S → ℕ
  | Sum.inl w => w.mult
  | Sum.inr _ => 1

/-- The exponent of a place is positive. -/
theorem Place.exponent_pos (v : Place K S) : 0 < v.exponent := by
  rcases v with w | w
  · exact w.mult_pos
  · exact Nat.one_pos

/-- The normalised absolute value of a place is a power of its absolute value. -/
theorem abv_eq_absoluteValue_pow (v : Place K S) (x : K) :
    abv v x = v.absoluteValue x ^ v.exponent := by
  rcases v with w | w
  · rfl
  · exact (pow_one _).symm

/-- The absolute value of a place is at most the usual absolute value on the integers. -/
theorem Place.absoluteValue_intCast_le (v : Place K S) (k : ℤ) :
    v.absoluteValue (k : K) ≤ |(k : ℝ)| := by
  have h := abv_intCast_le v k
  rcases v with w | w
  · have h' : (Place.absoluteValue (Sum.inl w : Place K S) (k : K)) ^ w.mult ≤
        |(k : ℝ)| ^ w.mult := h
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (abs_nonneg _) w.mult_pos.ne').1 h'
  · have h' : Place.absoluteValue (Sum.inr w : Place K S) (k : K) ≤ 1 := by
      have h1 : abv (Sum.inr w : Place K S) (k : K) ≤ 1 := by simpa [Place.mult] using h
      exact h1
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · refine h'.trans ?_
      have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      exact this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant of a place in the estimate of the coefficients. -/
noncomputable def placeConstant (L : Place K S → Matrix ι ι ℤ) (B₀ : ℝ) (v : Place K S) : ℝ :=
  (1 + ∑ i, ∑ j, |((L v) i j : ℝ)|) * Fintype.card ι * (2 ^ (Fintype.card ι + 1) * B₀ *
    (1 + ∑ i, ∑ j, v.absoluteValue ((((L v).map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : K)))

/-- The constant of a place is at least `1` when `B₀ ≥ 1` and there is at least one coordinate. -/
theorem one_le_placeConstant (L : Place K S → Matrix ι ι ℤ) {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (hn : 1 ≤ Fintype.card ι) (v : Place K S) : 1 ≤ placeConstant L B₀ v := by
  have h1 : (1 : ℝ) ≤ 1 + ∑ i, ∑ j, |((L v) i j : ℝ)| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h2 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ 2 ^ (Fintype.card ι + 1) := one_le_pow₀ one_le_two
  have h4 : (1 : ℝ) ≤
      1 + ∑ i, ∑ j, v.absoluteValue ((((L v).map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : K) :=
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => apply_nonneg _ _)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hB₀) h4)

/-- **The estimate at one place** of a coefficient of a Hasse derivative of a balanced
polynomial along the spans of `S`-integral points of small boxes. -/
theorem abv_coeff_le_exp (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (c : Place K S → ι → ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ}
    {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {d : Fin m → ℕ} {P : MvPolynomial (Fin m × ι) ℤ}
    (hd : ∀ h, 0 < d h) (hP : IsMultiHomogeneous P d)
    (hPB : ∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ B₀ ^ ∑ h, d h) (v : Place K S)
    (hbal : ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ) {Q : Fin m → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hQ : ∀ h, 1 ≤ Q h) (hD1 : ∀ h, D ≤ d h * Real.log (Q h))
    (hD2 : ∀ h, d h * Real.log (Q h) ≤ (1 + ε) * D) {r : ℕ} (hr : r + 1 = Fintype.card ι)
    (y : Fin m → Fin r → ι → K)
    (hbox : ∀ h a, InBox L (fun v i => Q h ^ c v i) (Q h ^ (-δ)) (y h a))
    (I : Fin m × ι →₀ ℕ) (hI : ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h < ε * m)
    (hId : ∀ h, ∑ j, I (h, j) ≤ d h) (β : Fin m × Fin r →₀ ℕ) :
    abv v ((MvPolynomial.aeval (genericSpanPoint y) (MvPolynomial.hasseDeriv I P)).coeff β) ≤
      Real.exp ((∑ h, d h : ℕ) * (v.exponent * Real.log (placeConstant L B₀ v)) +
        D * m * (2 * ε * ((∑ i, |c v i|) + δ) + (∑ i, c v i) / Fintype.card ι +
          3 * ε * ∑ i, |c v i| - δ)) := by
  classical
  have hn : 1 ≤ Fintype.card ι := hr ▸ Nat.le_add_left 1 r
  set e := v.exponent with he
  have he0 : 0 < e := v.exponent_pos
  have he' : (0 : ℝ) < e := Nat.cast_pos.2 he0
  set κ : ℝ := ∑ i, |c v i| with hκ
  have hκi : ∀ i, |c v i| ≤ κ := fun i =>
    Finset.single_le_sum (f := fun i => |c v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  set lq : Fin m → ℝ := fun h => Real.log (Q h) with hlq
  have hlq0 : ∀ h, 0 ≤ lq h := fun h => Real.log_nonneg (hQ h)
  set T1 : ℝ := ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ)) with hT1
  set bv : ℝ := 2 * ε * (κ + δ) + (∑ i, c v i) / Fintype.card ι + 3 * ε * κ - δ with hbv
  set Bc : ℝ := placeConstant L B₀ v with hBc
  have hBc1 : 1 ≤ Bc := one_le_placeConstant L hB₀ hn v
  -- the weights
  let q : Fin m → ι → ℝ := fun h i => Real.exp (lq h * (c v i - δ) / e)
  let t : Fin m → ℝ := fun h => Real.exp (-(lq h * (κ + δ)) / e)
  have ht : ∀ h, 0 < t h := fun h => Real.exp_pos _
  have htq : ∀ h i, t h ≤ q h i := by
    intro h i
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ he'.le)
    have h1 := (abs_le.1 (hκi i)).1
    nlinarith [hlq0 h]
  have hy : ∀ h a i, v.absoluteValue (∑ j, ((L v) i j : K) * y h a j) ≤ q h i := by
    intro h a i
    have h1 : formAbv L v i (y h a) ≤ Q h ^ (-δ) * Q h ^ c v i := (hbox h a).2 v i
    have hQpos : 0 < Q h := lt_of_lt_of_le one_pos (hQ h)
    have h2 : Q h ^ (-δ) * Q h ^ c v i = Real.exp (lq h * (c v i - δ) / e) ^ e := by
      rw [← Real.rpow_add hQpos, Real.rpow_def_of_pos hQpos, ← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    rw [formAbv, abv_eq_absoluteValue_pow, h2] at h1
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (Real.exp_pos _).le he0.ne').1 h1
  have hE : ∀ J ∈ (inForms (L v) P).support,
      ∏ h, ∏ i, q h i ^ J (h, i) ≤ Real.exp ((D * m * bv - T1) / e) := by
    intro J hJ
    have hF1 := sum_exponent_le_of_isBalanced hn hε hε1 hD hδ (c v) hκi d hd lq hD1 hD2 I J hI
      (hbal J hJ) ((hP.inForms (L v)) J hJ)
    have hprod : ∏ h, ∏ i, q h i ^ J (h, i) =
        Real.exp ((∑ h, ∑ i, (J (h, i) : ℝ) * (lq h * (c v i - δ))) / e) := by
      simp_rw [q, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hprod]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ he'.le)
    linarith
  have hcore := absoluteValue_coeff_aeval_hasseDeriv_le v.absoluteValue
    v.absoluteValue_intCast_le (L v) (hL v) hd hP hB₀ hPB y ht htq hy (Real.exp_pos _).le hE I
    hId β
  have htprod : ∏ h, t h ^ ∑ j, I (h, j) = Real.exp (-T1 / e) := by
    simp_rw [t, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [hT1, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hrn : (r : ℝ) + 1 = (Fintype.card ι : ℝ) := by exact_mod_cast hr
  rw [htprod, hrn] at hcore
  set a := v.absoluteValue
    ((MvPolynomial.aeval (genericSpanPoint y) (MvPolynomial.hasseDeriv I P)).coeff β) with ha
  have ha1 : a ≤ Bc ^ (∑ h, d h) * Real.exp (D * m * bv / e) := by
    have h1 : a = a * Real.exp (-T1 / e) * Real.exp (T1 / e) := by
      rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]
    calc a * Real.exp (-T1 / e) * Real.exp (T1 / e)
        ≤ Bc ^ (∑ h, d h) * Real.exp ((D * m * bv - T1) / e) * Real.exp (T1 / e) :=
          mul_le_mul_of_nonneg_right hcore (Real.exp_pos _).le
      _ = Bc ^ (∑ h, d h) * Real.exp (D * m * bv / e) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  rw [abv_eq_absoluteValue_pow]
  calc a ^ e ≤ (Bc ^ (∑ h, d h) * Real.exp (D * m * bv / e)) ^ e :=
        pow_le_pow_left₀ (apply_nonneg _ _) ha1 e
    _ = Real.exp ((∑ h, d h : ℕ) * (e * Real.log Bc) + D * m * bv) := by
        have hBcpos : 0 < Bc := lt_of_lt_of_le one_pos hBc1
        rw [mul_pow, ← Real.exp_nat_mul, Real.exp_add, ← pow_mul, mul_div_cancel₀ _ he'.ne']
        congr 1
        rw [← mul_assoc, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log hBcpos]

/-- (NLM-L4) **Vanishing.** A balanced polynomial of small height has index at least `ε * m`
along hyperplanes `T_h` spanned by `S`-integral points of the boxes `Q_h ^ c` shrunk by
`Q_h ^ (-δ)`, when the `d h * log (Q h)` are equal up to the factor `1 + ε`. -/
theorem indexGE_of_isBalanced (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (c : Place K S → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hc : ∑ v, ∑ i, c v i ≤ δ / 4)
    (hι : 2 ≤ Fintype.card ι) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (m : ℕ) (C : ℝ), 1 ≤ C →
      ∃ Q₀ : ℝ, 1 < Q₀ ∧ ∀ (d : Fin m → ℕ) (P : MvPolynomial (Fin m × ι) ℤ), (∀ h, 0 < d h) →
        IsMultiHomogeneous P d → (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) →
        (∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ) →
        ∀ (Q : Fin m → ℝ) (D : ℝ), (∀ h, Q₀ ≤ Q h) → (∀ h, D ≤ d h * Real.log (Q h)) →
        (∀ h, d h * Real.log (Q h) ≤ (1 + ε) * D) →
        ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin m → Fin r → ι → K),
        (∀ h, LinearIndependent K (y h)) →
        (∀ h a, InBox L (fun v i => Q h ^ c v i) (Q h ^ (-δ)) (y h a)) →
        ∀ b : Fin m → ι → K, (∀ h, b h ≠ 0) → (∀ h a, ∑ j, b h j * y h a j = 0) →
        IndexGE P d b (ε * m) := by
  classical
  set c1 : ℝ := ∑ v, ∑ i, |c v i| with hc1
  have hc10 : 0 ≤ c1 := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨min (1 / 8) (δ / (16 * c1 + 1)), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε hε₀ m C hC
  have hε8 : ε ≤ 1 / 8 := hε₀.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε8.trans (by norm_num)
  have hεc : ε * (16 * c1 + 1) ≤ δ := by
    have h := hε₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hn : 1 ≤ Fintype.card ι := le_trans (by norm_num) hι
  set Λ : ℝ := ∑ v : Place K S, v.exponent * Real.log (placeConstant L C v) with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_placeConstant L hC hn v))
  have hl0 : 0 < 7 * Λ / δ + 1 := by positivity
  refine ⟨Real.exp (7 * Λ / δ + 1), Real.one_lt_exp_iff.2 hl0, ?_⟩
  intro d P hd hP hPC hbal Q D hQ hD1 hD2 r hr y hy hbox b hb hby I hI x hx
  -- orders that exceed the degree of a block
  by_cases hId : ∀ h, ∑ j, I (h, j) ≤ d h
  swap
  · push Not at hId
    obtain ⟨h, hh⟩ := hId
    rw [hasseDeriv_eq_zero_of_lt hP I h hh, map_zero]
  -- there is a block
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hI
    · exact hm
  have hlq : ∀ h, 7 * Λ / δ + 1 ≤ Real.log (Q h) := fun h => by
    have := Real.log_le_log (Real.exp_pos _) (hQ h)
    rwa [Real.log_exp] at this
  have hQ1 : ∀ h, 1 ≤ Q h := fun h => (Real.one_lt_exp_iff.2 hl0).le.trans (hQ h)
  have hDpos : 0 < D := by
    have h1 := hD2 ⟨0, hm⟩
    have h2 : 0 < (d ⟨0, hm⟩ : ℝ) * Real.log (Q ⟨0, hm⟩) :=
      mul_pos (Nat.cast_pos.2 (hd _)) (lt_of_lt_of_le hl0 (hlq _))
    have h3 : 0 < (1 + ε) * D := lt_of_lt_of_le h2 h1
    by_contra hneg
    have h4 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 + ε) (not_lt.1 hneg)
    linarith
  -- the point lies in the product of the spans
  choose z hz using fun h => exists_eq_sum_smul_of_sum_mul_eq_zero hr (y h) (hy h) (b h) (hb h)
    (hby h) (fun j => x (h, j)) (hx h)
  set R := MvPolynomial.aeval (genericSpanPoint y) (MvPolynomial.hasseDeriv I P) with hR
  have hxR : MvPolynomial.aeval x (MvPolynomial.hasseDeriv I P) =
      MvPolynomial.aeval (fun p : Fin m × Fin r => z p.1 p.2) R := by
    have h1 := MvPolynomial.comp_aeval_apply (R := ℤ) (f := genericSpanPoint y)
      ((MvPolynomial.aeval (fun p : Fin m × Fin r => z p.1 p.2) :
        MvPolynomial (Fin m × Fin r) K →ₐ[K] K).restrictScalars ℤ)
      (MvPolynomial.hasseDeriv I P)
    rw [AlgHom.restrictScalars_apply] at h1
    rw [hR, h1]
    congr 2
    funext p
    have h2 := congrFun (hz p.1) p.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [AlgHom.restrictScalars_apply, genericSpanPoint, map_sum, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact h2
  suffices hR0 : R = 0 by rw [hxR, hR0, map_zero]
  ext β
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  -- the coefficient is an `S`-integer
  have hint : IsSInteger K S (R.coeff β) := by
    refine isSInteger_coeff_aeval _ _ (fun p β' => ?_) β
    rw [genericSpanPoint, MvPolynomial.coeff_sum]
    refine IsSInteger.sum fun a _ => ?_
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    refine IsSInteger.mul ((hbox p.1 a).1 p.2) ?_
    split_ifs
    · exact IsSInteger.one
    · exact IsSInteger.zero
  have hprod := one_le_prod_abv hne hint
  -- the estimate at each place
  have hplace : ∀ v : Place K S, abv v (R.coeff β) ≤
      Real.exp ((∑ h, d h : ℕ) * (v.exponent * Real.log (placeConstant L C v)) +
        D * m * (2 * ε * ((∑ i, |c v i|) + δ) + (∑ i, c v i) / Fintype.card ι +
          3 * ε * ∑ i, |c v i| - δ)) := fun v =>
    abv_coeff_le_exp L hL c hδ.le hε hε1 hC hd hP hPC v (hbal v) hDpos.le hQ1 hD1 hD2 hr y hbox
      I hI hId β
  have hlt : ∏ v : Place K S, abv v (R.coeff β) < 1 := by
    refine lt_of_le_of_lt (Finset.prod_le_prod (fun v _ => abv_nonneg v _) fun v _ => hplace v) ?_
    rw [← Real.exp_sum, Real.exp_lt_one_iff, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hF2 := sum_place_exponent_le hι c hδ hc hε hε8 hεc
    have hF3 := mul_log_sub_lt_zero hm hδ hDpos hε1 d (fun h => Real.log (Q h)) hlq hD2
    have hDm : 0 ≤ D * m := mul_nonneg hDpos.le (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hF2 hDm]
  exact absurd hprod (not_le.2 hlt)

end SUnitEquation
