import Canon.Lemmas.SmallIndexSubfactors.CornerIndex
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Subfactor.Extremal

/-!
# Reducible subfactors of small index

For an inclusion `N ≤ M` of factors of type II₁ of finite index `c` the identity of `M` is a sum
of minimal projections `p i` of `N' ∩ M`, of traces `t i`, with local indices `t i * s i` in
Jones' set and `∑ s i = c`. So below `3 + 2√2` a reducible inclusion of index other than `4` has
exactly two corners, both trivial, and `c = 1 / t + 1 / (1 - t)`; it is not extremal.

## Main results

* `SmallIndexSubfactors.exists_corner_decomposition`
* `SmallIndexSubfactors.exists_corners_of_not_isIrreducible`
* `SmallIndexSubfactors.isIrreducible_of_isExtremal`
-/

open VonNeumannAlgebra Subfactor
open scoped ENNReal ComplexOrder

namespace SmallIndexSubfactors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A number in Jones' set that is below `2` is `1`, and every such number is at least `1`. -/
theorem one_le_and_eq_one_of_lt_two {d : ℝ}
    (h : 4 ≤ d ∨ ∃ n : ℕ, 3 ≤ n ∧ d = 4 * Real.cos (Real.pi / n) ^ 2) :
    1 ≤ d ∧ (d < 2 → d = 1) := by
  rcases h with h | ⟨n, hn, rfl⟩
  · exact ⟨by linarith, fun h2 => by linarith⟩
  · obtain rfl | hn4 : n = 3 ∨ 4 ≤ n := by omega
    · norm_num
    · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hle : Real.pi / n ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
      have hcos : √2 / 2 ≤ Real.cos (Real.pi / n) := by
        rw [← Real.cos_pi_div_four]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle
      have h2 : 2 ≤ 4 * Real.cos (Real.pi / n) ^ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
      exact ⟨by linarith, fun h => by linarith⟩

/-- The sum `∑ i, b i * x * star (b i)` of an operator of `N' ∩ M` is a scalar. -/
theorem exists_sum_mul_mul_star_eq_smul (hM : M.IsFactorB)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsExpectation N M E) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H} (hx : x ∈ M)
    (hxN : ∀ a ∈ N, a * x = x * a) :
    ∃ z : ℂ, ∑ i, b i * x * star (b i) = z • (1 : H →L[ℂ] H) :=
  hM _ (sum_mem fun i _ => mul_mem (mul_mem (hb.mem i) hx) (star_mem (hb.mem i)))
    (mem_commutant_iff.2 fun _ hm => sum_mul_mul_star_comm hE hb hxN hm)

/-- For a projection of `N' ∩ M` other than `0` the scalar `∑ i, b i * p * star (b i)` is
positive. -/
theorem exists_pos_sum_mul_mul_star_eq_smul (hM : M.IsFactorB) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsExpectation N M E)
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hp0 : p ≠ 0) (hpN : ∀ a ∈ N, a * p = p * a) :
    ∃ s : ℝ, 0 < s ∧ ∑ i, b i * p * star (b i) = (s : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨z, hz⟩ := exists_sum_mul_mul_star_eq_smul hM hE hb hpM hpN
  have hsq : ∀ i, b i * p * star (b i) = star (star (b i * p)) * star (b i * p) := by
    intro i
    rw [star_star, star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (b i) p p,
      hp.isIdempotentElem.eq]
  have hmem : ∀ i, star (b i * p) ∈ M := fun i => star_mem (mul_mem (hb.mem i) hpM)
  have hzτ : z = ∑ i, τ (star (star (b i * p)) * star (b i * p)) := by
    rw [← hτ.map_sum _ _ fun i _ => mul_mem (star_mem (hmem i)) (hmem i),
      ← Finset.sum_congr rfl fun i _ => hsq i, hz, hτ.map_smul z (one_mem M), hτ.map_one, mul_one]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ τ (star (star (b i * p)) * star (b i * p)) :=
    fun i _ => hτ.star_mul_self_nonneg (hmem i)
  have h0 : 0 ≤ z := hzτ ▸ Finset.sum_nonneg hnn
  have hne : z ≠ 0 := by
    intro hz0
    have hb0 : ∀ i, b i * p = 0 := fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (hzτ ▸ hz0) i (Finset.mem_univ i)
      have := hτ.eq_zero_of_star_mul_self (hmem i) h
      exact star_eq_zero.1 this
    refine hp0 ?_
    have h := congrArg (· * p) (hb.expansion hpM)
    simp only [Finset.sum_mul, hp.isIdempotentElem.eq, mul_assoc] at h
    rw [← h]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hy := hE.map_mem (mul_mem (star_mem (hb.mem i)) hpM)
    rw [hpN _ hy, ← mul_assoc, hb0 i, zero_mul]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h0
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← him])
  refine ⟨z.re, lt_of_le_of_ne hre fun h => hne (by rw [hzr, ← h]; simp), ?_⟩
  rw [← hzr]
  exact hz

/-- The data of a decomposition of `1` into minimal projections of `N' ∩ M`. -/
structure Corners (N M : VonNeumannAlgebra H) (c : ℝ) (k : ℕ) where
  /-- the projections -/
  p : Fin k → H →L[ℂ] H
  /-- their traces -/
  t : Fin k → ℝ
  /-- their weights -/
  s : Fin k → ℝ
  mem : ∀ i, p i ∈ M
  isStarProjection : ∀ i, IsStarProjection (p i)
  comm : ∀ i, ∀ a ∈ N, a * p i = p i * a
  sum_p : ∑ i, p i = 1
  minimal : ∀ i, ∀ x ∈ M, (∀ a ∈ N, a * x = x * a) → ∃ z : ℂ, p i * x * p i = z • p i
  t_pos : ∀ i, 0 < t i
  sum_t : ∑ i, t i = 1
  sum_s : ∑ i, s i = c
  trace_p : ∀ τ, M.IsTrace τ → ∀ i, τ (p i) = t i
  one_le : ∀ i, 1 ≤ t i * s i
  eq_one : ∀ i, t i * s i < 2 → t i * s i = 1
  corner : ∀ i, t i * s i = 1 → ∀ x ∈ M, p i * x = x → x * p i = x → ∃ a ∈ N, x = a * p i
  weight_eq : IsExtremal N M → ∀ i, s i = c * t i

/-- **Decomposition of the relative commutant.** In an inclusion of factors of type II₁ of finite
index the identity is a sum of minimal projections of `N' ∩ M` with local indices in Jones'
set. -/
theorem exists_corner_decomposition (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hind : jonesIndex N M ≠ ⊤) :
    ∃ c : ℝ, 0 < c ∧ jonesIndex N M = ENNReal.ofReal c ∧ ∃ k, Nonempty (Corners N M c k) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hτ hind
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  have h10 : (1 : H →L[ℂ] H) ≠ 0 := fun h => by
    have := hτ.map_one
    rw [h, hτ.map_zero] at this
    exact zero_ne_one this
  obtain ⟨c, hc0, hc'⟩ := exists_pos_sum_mul_mul_star_eq_smul hM.1 hτ hE hb (one_mem M)
    (IsStarProjection.one (H →L[ℂ] H)) h10 fun a _ => by rw [mul_one, one_mul]
  have hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H) := by
    simpa only [mul_one] using hc'
  refine ⟨c, hc0, jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hτE hb hc, ?_⟩
  obtain ⟨k, p, hp, horth, hsum, hmin⟩ := exists_minimal_decomposition (H := H) (K := H)
    (N := N) (tN := τ) (R := M) (t := τ) (Q := 1) (θ := id) (E := traceExpectation N τ) (C := c)
    hN.1 (hτ.of_le hNM) hτ (one_mem M) h10 (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl
    (fun y hy _ => ⟨_, hE.map_mem hy, rfl⟩)
    (fun a ha d hd y hy _ => hE.map_mul_mul ha hy hd) (fun y hy _ => hτE y hy)
    (fun y hy _ => by
      have h := hb.inv_smul_le hE hc hc0.ne' hy
      have h0 : (0 : H →L[ℂ] H) ≤ ((c⁻¹ : ℝ) : ℂ) • (star y * y) := by
        rw [Complex.coe_smul]
        exact smul_nonneg (inv_nonneg.2 hc0.le) (star_mul_self_nonneg y)
      have h2 := CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 h
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc0.le)] at h2
      rwa [inv_mul_le_iff₀ hc0] at h2)
  have hpN : ∀ i, ∀ a ∈ N, a * p i = p i * a := fun i a ha => ((hp i).2.2.2 a ha).symm
  choose s hs hsum_s using fun i => exists_pos_sum_mul_mul_star_eq_smul hM.1 hτ hE hb
    (hp i).2.1 (hp i).1 (hp i).2.2.1 (hpN i)
  have ht : ∀ i, 0 < (τ (p i)).re ∧ τ (p i) = ((τ (p i)).re : ℂ) := fun i => by
    refine ⟨hτ.re_pos_of_isStarProjection (hp i).2.1 (hp i).1 (hp i).2.2.1, ?_⟩
    have h := hτ.star_mul_self_nonneg (hp i).2.1
    rw [(hp i).1.isSelfAdjoint.star_eq, (hp i).1.isIdempotentElem.eq] at h
    exact Complex.ext rfl (by simp [← (Complex.nonneg_iff.1 h).2])
  have htp : ∀ i, traceExpectation N τ (p i) = ((τ (p i)).re : ℂ) • (1 : H →L[ℂ] H) := fun i => by
    rw [← (ht i).2]
    exact expectation_eq_trace_smul_one hN.1 hτ hE hτE (hp i).2.1 (hpN i)
  have hres := fun i => restriction_corner hτ hE hτE hb (hp i).2.1 (hp i).1 (hpN i) (ht i).1
    (hs i) (htp i) (hsum_s i)
  refine ⟨k, ⟨{
    p := p
    t := fun i => (τ (p i)).re
    s := s
    mem := fun i => (hp i).2.1
    isStarProjection := fun i => (hp i).1
    comm := hpN
    sum_p := hsum
    minimal := fun i x hx hxN => hmin i x hx fun a ha => (hxN a ha).symm
    t_pos := fun i => (ht i).1
    sum_t := ?_
    sum_s := ?_
    trace_p := fun τ' hτ' i => by
      rw [IsTrace.eq_of_isFactor hM.1 hτ hτ' (hp i).2.1]
      exact (ht i).2
    one_le := fun i => (one_le_and_eq_one_of_lt_two (hres i)).1
    eq_one := fun i => (one_le_and_eq_one_of_lt_two (hres i)).2
    corner := fun i h1 x hx h2 h3 => exists_mem_eq_mul_of_corner hτ hE hτE hb (hp i).2.1 (hp i).1
      (hpN i) (ht i).1 (hs i) (htp i) (hsum_s i) h1 hx h2 h3
    weight_eq := ?_ }⟩⟩
  · have h := congrArg τ hsum
    rw [hτ.map_sum _ _ fun i _ => (hp i).2.1, hτ.map_one] at h
    have := congrArg Complex.re h
    rwa [Complex.re_sum, Complex.one_re] at this
  · have h : ∑ i, ∑ j, b j * p i * star (b j) = ∑ j, b j * star (b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    rw [Finset.sum_congr rfl fun i _ => hsum_s i, hc, ← Finset.sum_smul] at h
    have h' := smul_left_injective ℂ h10 h
    exact_mod_cast h'
  · intro hext i
    have h := hext.2.2.2.2 τ _ n b hτ (hE.isConditionalExpectation hτ hτE) hb (p i) (hp i).2.1
      (mem_commutant_iff.2 fun a ha => hpN i a ha)
    rw [hsum_s i, hc, smul_smul] at h
    have h' := smul_left_injective ℂ h10 h
    rw [(ht i).2, ← Complex.ofReal_mul] at h'
    rw [Complex.ofReal_inj.1 h', mul_comm]

/-- Two orthogonal minimal projections of `N' ∩ M` of different traces have nothing between
them. -/
theorem Corners.mul_mul_eq_zero {c : ℝ} {k : ℕ} (D : Corners N M c k) (hM : M.IsIIOneFactor)
    {i j : Fin k} (hij : D.t i ≠ D.t j) {x : H →L[ℂ] H} (hx : x ∈ M)
    (hxN : ∀ a ∈ N, a * x = x * a) : D.p i * x * D.p j = 0 := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨v, hv⟩ : ∃ v, v = D.p i * x * D.p j := ⟨_, rfl⟩
  rw [← hv]
  have hvM : v ∈ M := hv ▸ mul_mem (mul_mem (D.mem i) hx) (D.mem j)
  have hvN : ∀ a ∈ N, a * v = v * a := fun a ha => by
    calc a * v = a * D.p i * x * D.p j := by rw [hv, ← mul_assoc, ← mul_assoc]
      _ = D.p i * (a * x) * D.p j := by rw [D.comm i a ha, mul_assoc (D.p i) a]
      _ = D.p i * x * (a * D.p j) := by rw [hxN a ha]; simp only [mul_assoc]
      _ = v * a := by rw [D.comm j a ha, hv]; simp only [mul_assoc]
  have hvN' : ∀ a ∈ N, a * star v = star v * a := fun a ha => by
    simpa only [star_mul, star_star] using (congrArg star (hvN (star a) (star_mem ha))).symm
  have hiv : D.p i * v = v := by
    rw [hv, ← mul_assoc, ← mul_assoc, (D.isStarProjection i).isIdempotentElem.eq]
  have hvj : v * D.p j = v := by
    rw [hv, mul_assoc, (D.isStarProjection j).isIdempotentElem.eq]
  have hjv : D.p j * star v = star v := by
    have := congrArg star hvj
    rwa [star_mul, (D.isStarProjection j).isSelfAdjoint.star_eq] at this
  have hvi : star v * D.p i = star v := by
    have := congrArg star hiv
    rwa [star_mul, (D.isStarProjection i).isSelfAdjoint.star_eq] at this
  obtain ⟨z, hz⟩ := D.minimal i (v * star v) (mul_mem hvM (star_mem hvM)) fun a ha => by
    rw [← mul_assoc, hvN a ha, mul_assoc, hvN' a ha, ← mul_assoc]
  obtain ⟨w, hw⟩ := D.minimal j (star v * v) (mul_mem (star_mem hvM) hvM) fun a ha => by
    rw [← mul_assoc, hvN' a ha, mul_assoc, hvN a ha, ← mul_assoc]
  rw [← mul_assoc (D.p i), hiv, mul_assoc v, hvi] at hz
  rw [← mul_assoc (D.p j), hjv, mul_assoc (star v), hvj] at hw
  by_contra hv0
  have h1 : z • v = w • v := by
    calc z • v = (v * star v) * v := by rw [hz, smul_mul_assoc, hiv]
      _ = v * (star v * v) := mul_assoc _ _ _
      _ = w • v := by rw [hw, mul_smul_comm, hvj]
  have hzw : z = w := smul_left_injective ℂ hv0 h1
  have hτeq : z * (D.t i : ℂ) = w * (D.t j : ℂ) := by
    rw [← D.trace_p τ hτ i, ← D.trace_p τ hτ j, ← hτ.map_smul z (D.mem i), ← hz,
      hτ.mul_comm hvM (star_mem hvM), hw, hτ.map_smul w (D.mem j)]
  have hw0 : w ≠ 0 := fun h0 => hv0 (by
    rw [h0, zero_smul] at hw
    exact (CStarRing.star_mul_self_eq_zero_iff v).1 hw)
  rw [hzw] at hτeq
  exact hij (by exact_mod_cast mul_left_cancel₀ hw0 hτeq)

/-- A reducible inclusion of factors of type II₁ has at least two corners. -/
theorem Corners.two_le {c : ℝ} {k : ℕ} (D : Corners N M c k) (hNM : N ≤ M)
    (hred : ¬ IsIrreducible N M) : 2 ≤ k := by
  by_contra hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simpa using D.sum_t
  · have hp1 : D.p 0 = 1 := by simpa using D.sum_p
    refine hred ⟨hNM, fun x hx hxN => ?_⟩
    obtain ⟨z, hz⟩ := D.minimal 0 x hx (mem_commutant_iff.1 hxN)
    exact ⟨z, by rwa [hp1, one_mul, mul_one] at hz⟩

/-- The weight of a corner is at least the inverse of its trace. -/
theorem Corners.inv_le {c : ℝ} {k : ℕ} (D : Corners N M c k) (i : Fin k) :
    (D.t i)⁻¹ ≤ D.s i := by
  rw [inv_le_iff_one_le_mul₀ (D.t_pos i), mul_comm]
  exact D.one_le i

/-- Two local indices, one of them at least `2`, make the index at least `3 + 2√2`. -/
theorem three_add_two_sqrt_two_le {t d e : ℝ} (ht : 0 < t) (ht1 : t < 1) (hd : 2 ≤ d)
    (he : 1 ≤ e) : 3 + 2 * √2 ≤ d / t + e / (1 - t) := by
  have h1 : 0 < 1 - t := by linarith
  rw [div_add_div _ _ ht.ne' h1.ne', le_div_iff₀ (mul_pos ht h1)]
  have hsq : ((√2 + 1) * t - √2) ^ 2 = (3 + 2 * √2) * t ^ 2 - (4 + 2 * √2) * t + 2 := by
    linear_combination (t - 1) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sq_nonneg ((√2 + 1) * t - √2), hsq,
    mul_le_mul_of_nonneg_right hd h1.le, mul_le_mul_of_nonneg_left he ht.le]

/-- Three corners make the index at least `9`. -/
theorem nine_le {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d ≤ 1) :
    9 ≤ a⁻¹ + b⁻¹ + d⁻¹ := by
  have key : 9 ≤ (a + b + d) * (a⁻¹ + b⁻¹ + d⁻¹) := by
    have e1 : (a + b + d) * (a⁻¹ + b⁻¹ + d⁻¹) =
        3 + (a / b + b / a) + (a / d + d / a) + (b / d + d / b) := by
      field_simp
      ring
    have two : ∀ x y : ℝ, 0 < x → 0 < y → 2 ≤ x / y + y / x := fun x y hx hy => by
      rw [div_add_div _ _ hy.ne' hx.ne', le_div_iff₀ (mul_pos hy hx)]
      nlinarith [sq_nonneg (x - y)]
    rw [e1]
    linarith [two a b ha hb, two a d ha hd, two b d hb hd]
  refine key.trans ?_
  have hpos : 0 ≤ a⁻¹ + b⁻¹ + d⁻¹ := by positivity
  calc (a + b + d) * (a⁻¹ + b⁻¹ + d⁻¹) ≤ 1 * (a⁻¹ + b⁻¹ + d⁻¹) :=
      mul_le_mul_of_nonneg_right h hpos
    _ = _ := one_mul _

/-- **Reducible inclusions of index below `3 + 2√2`.** For an index other than `4` the relative
commutant is spanned by two projections `p`, `1 - p`, both corners are trivial, the index is
`1 / t + 1 / (1 - t)` for the trace `t` of `p`, and the inclusion is not extremal. -/
theorem exists_corners_of_not_isIrreducible (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hred : ¬ IsIrreducible N M)
    (hlt : jonesIndex N M < ENNReal.ofReal (3 + 2 * √2)) (h4 : jonesIndex N M ≠ 4) :
    ¬ IsExtremal N M ∧ ∃ (p : H →L[ℂ] H) (t : ℝ), p ∈ M ∧ p ∈ N.commutant ∧ IsStarProjection p ∧
      0 < t ∧ t < 1 ∧ t ≠ 1 / 2 ∧ (∀ τ, M.IsTrace τ → τ p = t) ∧
      jonesIndex N M = ENNReal.ofReal (t⁻¹ + (1 - t)⁻¹) ∧
      (∀ x ∈ M, x ∈ N.commutant → ∃ u v : ℂ, x = u • p + v • (1 - p)) ∧
      (∀ x ∈ M, p * x * p = x → ∃ a ∈ N, x = a * p) ∧
      ∀ x ∈ M, (1 - p) * x * (1 - p) = x → ∃ a ∈ N, x = a * (1 - p) := by
  obtain ⟨c, hc0, hidx, k, ⟨D⟩⟩ := exists_corner_decomposition hN hM hNM hlt.ne_top
  have hclt : c < 3 + 2 * √2 := by
    rw [hidx] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
  have hc4 : c ≠ 4 := fun h => h4 (by rw [hidx, h]; norm_num)
  have hk := D.two_le hNM hred
  obtain rfl | hk3 : k = 2 ∨ 3 ≤ k := by omega
  swap
  · exfalso
    set f : Fin 3 → Fin k := Fin.castLE hk3 with hf
    have hinj : Function.Injective f := Fin.castLE_injective hk3
    have ht : D.t (f 0) + D.t (f 1) + D.t (f 2) ≤ 1 := by
      calc D.t (f 0) + D.t (f 1) + D.t (f 2) = ∑ j, D.t (f j) :=
          (Fin.sum_univ_three fun j => D.t (f j)).symm
        _ = ∑ i ∈ Finset.univ.image f, D.t i := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
        _ ≤ ∑ i, D.t i := Finset.sum_le_univ_sum_of_nonneg fun i => (D.t_pos i).le
        _ = 1 := D.sum_t
    have hs : D.s (f 0) + D.s (f 1) + D.s (f 2) ≤ c := by
      calc D.s (f 0) + D.s (f 1) + D.s (f 2) = ∑ j, D.s (f j) :=
          (Fin.sum_univ_three fun j => D.s (f j)).symm
        _ = ∑ i ∈ Finset.univ.image f, D.s i := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
        _ ≤ ∑ i, D.s i := Finset.sum_le_univ_sum_of_nonneg fun i =>
            (inv_nonneg.2 (D.t_pos i).le).trans (D.inv_le i)
        _ = c := D.sum_s
    have h9 := nine_le (D.t_pos (f 0)) (D.t_pos (f 1)) (D.t_pos (f 2)) ht
    have hsq2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith [D.inv_le (f 0), D.inv_le (f 1), D.inv_le (f 2)]
  have hsum_t : D.t 0 + D.t 1 = 1 := by simpa using D.sum_t
  have hsum_s : D.s 0 + D.s 1 = c := by simpa using D.sum_s
  have hd : D.t 0 * D.s 0 = 1 ∧ D.t 1 * D.s 1 = 1 := by
    have hi : ∀ i j : Fin 2, D.t i + D.t j = 1 → D.s i + D.s j = c → D.t i * D.s i = 1 := by
      intro i j ht hs
      refine D.eq_one i (not_le.1 fun h2 => ?_)
      have h := three_add_two_sqrt_two_le (D.t_pos i) (by linarith [D.t_pos j]) h2 (D.one_le j)
      rw [show 1 - D.t i = D.t j by linarith, mul_div_cancel_left₀ _ (D.t_pos i).ne',
        mul_div_cancel_left₀ _ (D.t_pos j).ne'] at h
      linarith
    exact ⟨hi 0 1 hsum_t hsum_s, hi 1 0 (by linarith) (by linarith)⟩
  have hs0 : D.s 0 = (D.t 0)⁻¹ := (inv_eq_of_mul_eq_one_right hd.1).symm
  have hs1 : D.s 1 = (D.t 1)⁻¹ := (inv_eq_of_mul_eq_one_right hd.2).symm
  have ht1 : D.t 1 = 1 - D.t 0 := by linarith
  have hhalf : D.t 0 ≠ 1 / 2 := fun h => hc4 (by
    rw [← hsum_s, hs0, hs1, ht1, h]; norm_num)
  have hext : ¬ IsExtremal N M := fun hext => hhalf (by
    have e0 := hd.1
    have e1 := hd.2
    rw [D.weight_eq hext 0] at e0
    rw [D.weight_eq hext 1, ht1] at e1
    have h2 : c * (1 - 2 * D.t 0) = 0 := by linear_combination e1 - e0
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hc0.ne'
    · linarith)
  have hq : D.p 1 = 1 - D.p 0 := by
    have : D.p 0 + D.p 1 = 1 := by simpa using D.sum_p
    rw [← this, add_sub_cancel_left]
  have hfix : ∀ (i : Fin 2) (x : H →L[ℂ] H), D.p i * x * D.p i = x →
      D.p i * x = x ∧ x * D.p i = x := fun i x h => by
    constructor
    · calc D.p i * x = D.p i * D.p i * x * D.p i := by
            simp only [mul_assoc]; rw [← mul_assoc _ x, h]
        _ = x := by rw [(D.isStarProjection i).isIdempotentElem.eq, h]
    · calc x * D.p i = D.p i * x * (D.p i * D.p i) := by rw [← mul_assoc, h]
        _ = x := by rw [(D.isStarProjection i).isIdempotentElem.eq, h]
  refine ⟨hext, D.p 0, D.t 0, D.mem 0, mem_commutant_iff.2 (D.comm 0), D.isStarProjection 0,
    D.t_pos 0, by linarith [D.t_pos 1], hhalf, fun τ hτ => D.trace_p τ hτ 0, ?_, ?_, ?_, ?_⟩
  · rw [hidx]
    congr 1
    rw [← ht1, ← hs0, ← hs1, hsum_s]
  · intro x hx hxN
    have hxN' := mem_commutant_iff.1 hxN
    obtain ⟨u, hu⟩ := D.minimal 0 x hx hxN'
    obtain ⟨v, hv⟩ := D.minimal 1 x hx hxN'
    have h01 := D.mul_mul_eq_zero hM (i := 0) (j := 1)
      (by rw [ht1]; intro h; exact hhalf (by linarith)) hx hxN'
    have h10 := D.mul_mul_eq_zero hM (i := 1) (j := 0)
      (by rw [ht1]; intro h; exact hhalf (by linarith)) hx hxN'
    refine ⟨u, v, ?_⟩
    have hsum : D.p 0 + D.p 1 = 1 := by simpa using D.sum_p
    calc x = (D.p 0 + D.p 1) * x * (D.p 0 + D.p 1) := by rw [hsum, one_mul, mul_one]
      _ = D.p 0 * x * D.p 0 + D.p 1 * x * D.p 1 +
          (D.p 0 * x * D.p 1 + D.p 1 * x * D.p 0) := by
        simp only [add_mul, mul_add]; abel
      _ = u • D.p 0 + v • (1 - D.p 0) := by rw [hu, hv, h01, h10, add_zero, add_zero, hq]
  · intro x hx h
    exact D.corner 0 hd.1 x hx (hfix 0 x h).1 (hfix 0 x h).2
  · intro x hx h
    rw [← hq] at h ⊢
    exact D.corner 1 hd.2 x hx (hfix 1 x h).1 (hfix 1 x h).2

/-- An extremal inclusion of index below `3 + 2√2` other than `4` is irreducible. -/
theorem isIrreducible_of_isExtremal (h : IsExtremal N M)
    (hlt : jonesIndex N M < ENNReal.ofReal (3 + 2 * √2)) (h4 : jonesIndex N M ≠ 4) :
    IsIrreducible N M := by
  by_contra hred
  exact (exists_corners_of_not_isIrreducible h.1 h.2.1 h.2.2.1 hred hlt h4).1 h

end SmallIndexSubfactors
