import Canon.NumberTheory.LSeries.DirichletDensity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals

noncomputable section

open Filter Topology NumberField IsDedekindDomain

/-- `Σ_p p^{-s} → ∞` as `s → 1⁺`: the sum of `1/p` diverges. -/
theorem tendsto_tsum_primes_rpow_neg_nhdsGT_one :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) (𝓝[>] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨F, hF⟩ : ∃ F : Finset Nat.Primes, M + 1 < ∑ p ∈ F, (1 / ((p : ℕ) : ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  have hcont : Tendsto (fun s : ℝ => ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-s)) (𝓝[>] 1)
      (𝓝 (∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
    refine tendsto_finsetSum F fun p _ => ?_
    have hp : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    exact ((continuous_const.rpow continuous_neg fun _ => Or.inl hp).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hlim : ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) = ∑ p ∈ F, (1 / ((p : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun p _ => by rw [Real.rpow_neg_one, one_div]
  have hM : M < ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := by rw [hlim]; linarith
  filter_upwards [hcont.eventually (lt_mem_nhds hM), self_mem_nhdsWithin] with s hs h1
  have h1' : 1 < s := h1
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  exact hs.le.trans (hsum.sum_le_tsum F fun p _ => by positivity)

/-- `Π (1 + b_n)` with `b_0 = 1` and `b_n = 0` otherwise converges to `2`.
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.hasConvergentProd_single_one :
    Complex.HasConvergentProd (fun n => if n = 0 then 1 else 0) 2 := by
  unfold Complex.HasConvergentProd
  refine ⟨two_ne_zero, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show (2 : ℂ) = ∏ n ∈ Finset.range (k + 1), (1 + if n = 0 then (1 : ℂ) else 0)
  rw [Finset.prod_range_succ']
  norm_num

/-- Non-instance: a product with a factor `1 + b_0 = 0` does not converge to `0` (the limit of a
convergent product is nonzero).
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.not_hasConvergentProd_factor_zero :
    ¬ Complex.HasConvergentProd (fun n => if n = 0 then -1 else 0) 0 := by
  unfold Complex.HasConvergentProd
  rintro ⟨h, -⟩
  exact h rfl

/-- Non-instance: a product with a factor `1 + b_0 = 0` does not converge, although its partial
products converge (to `0`).
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.not_prodConverges_factor_zero :
    ¬ Complex.ProdConverges (fun n => if n = 0 then -1 else 0) := by
  unfold Complex.ProdConverges Complex.HasConvergentProd
  rintro ⟨a, ha, h⟩
  have h0 : Tendsto (fun m : ℕ => ∏ n ∈ Finset.range m, (1 + if n = 0 then (-1 : ℂ) else 0))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm =>
      (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < m)) (by norm_num)).symm⟩)
  exact ha (tendsto_nhds_unique h h0)

/-- The product `Π (1 + b_n)` with `b_0 = 1` and `b_n = 0` otherwise converges.
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.prodConverges_single_one :
    Complex.ProdConverges (fun n => if n = 0 then 1 else 0) := by
  unfold Complex.ProdConverges
  exact ⟨2, Complex.hasConvergentProd_single_one⟩

/-- `Π (1 + b_n)` with `b_0 = 1` and `b_n = 0` otherwise converges absolutely
(`Π (1 + |b_n|) = 2`).
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.prodConvergesAbsolutely_single_one :
    Complex.ProdConvergesAbsolutely (fun n => if n = 0 then 1 else 0) := by
  unfold Complex.ProdConvergesAbsolutely Complex.ProdConverges
  refine ⟨fun n => ?_, 2, ?_⟩
  · show (if n = 0 then (1 : ℂ) else 0) ≠ -1
    split_ifs <;> norm_num
  · convert Complex.hasConvergentProd_single_one using 1
    funext n
    by_cases h : n = 0 <;> simp [h]

/-- Non-instance: `b_0 = -1`, `b_n = 0` otherwise, is not absolutely convergent although
`Π (1 + |b_n|)` converges (the standing assumption `b_n ≠ -1` fails).
Catalogue: nt-def-convergent-infinite-product. -/
theorem Complex.not_prodConvergesAbsolutely_factor_zero :
    ¬ Complex.ProdConvergesAbsolutely (fun n => if n = 0 then -1 else 0) := by
  unfold Complex.ProdConvergesAbsolutely
  rintro ⟨h, -⟩
  exact h 0 (by simp)

/-- `log(1/(s-1)) + 5 ≍ log(1/(s-1))` as `s ↓ 1` (a bounded, non-vanishing difference).
Catalogue: nt-not-the-relation-f-s-g-s-as-s-1-bounded-difference-near-s-1. -/
theorem Asymptotics.isBoundedDiffNhdsGTOne_log_add_const :
    Asymptotics.IsBoundedDiffNhdsGTOne (fun s : ℝ => Real.log (1 / (s - 1)) + 5)
      (fun s => Real.log (1 / (s - 1))) := by
  unfold Asymptotics.IsBoundedDiffNhdsGTOne
  exact ⟨1, one_pos, 5, fun s _ => by norm_num⟩

/-- Non-instance: `1/(s-1)` is not `≍ 0` as `s ↓ 1`.
Catalogue: nt-not-the-relation-f-s-g-s-as-s-1-bounded-difference-near-s-1. -/
theorem Asymptotics.not_isBoundedDiffNhdsGTOne_inv_sub_one :
    ¬ Asymptotics.IsBoundedDiffNhdsGTOne (fun s : ℝ => 1 / (s - 1)) (fun _ => (0 : ℝ)) := by
  unfold Asymptotics.IsBoundedDiffNhdsGTOne
  rintro ⟨ε, hε, C, hC⟩
  set δ := min (ε / 2) (1 / (|C| + 1)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδC : δ ≤ 1 / (|C| + 1) := min_le_right _ _
  have h : ‖1 / (1 + δ - 1) - 0‖ ≤ C := hC (1 + δ) ⟨by linarith, by linarith⟩
  rw [show (1 : ℝ) + δ - 1 = δ by ring, sub_zero, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / δ)] at h
  have hCδ : |C| + 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδpos]
    calc (|C| + 1) * δ ≤ (|C| + 1) * (1 / (|C| + 1)) := by gcongr
      _ = 1 := mul_one_div_cancel (by positivity)
  linarith [le_abs_self C]

/-- Only the right of `1` matters: `1/min(s-1, 0)` (unbounded as `s ↑ 1`, zero for `s > 1`) is
`≍ 0` as `s ↓ 1`.
Catalogue: nt-not-the-relation-f-s-g-s-as-s-1-bounded-difference-near-s-1. -/
theorem Asymptotics.isBoundedDiffNhdsGTOne_inv_min :
    Asymptotics.IsBoundedDiffNhdsGTOne (fun s : ℝ => (min (s - 1) 0)⁻¹) (fun _ => (0 : ℝ)) := by
  unfold Asymptotics.IsBoundedDiffNhdsGTOne
  refine ⟨1, one_pos, 0, fun s hs => ?_⟩
  have h0 : min (s - 1) 0 = 0 := min_eq_right (by linarith [hs.1])
  simp [h0]

/-- Agreement: Mathlib's `HasDirichletDensity` (normalised by `Σ_p Np^{-s}`) is Milne's
Dirichlet density (normalised by `log(1/(s-1))`), given `Σ_p Np^{-s} ~ log(1/(s-1))` as `s ↓ 1`.
Catalogue: nt-def-dirichlet-density. -/
theorem NumberField.Set.hasDirichletDensity_iff_tendsto_div_log {K : Type*} [Field K]
    [NumberField K]
    (hK : Tendsto (fun s : ℝ => NumberField.Set.primeIdealZetaSum
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1))
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    NumberField.Set.HasDirichletDensity S δ ↔
      Tendsto (fun s : ℝ => NumberField.Set.primeIdealZetaSum S s / Real.log (1 / (s - 1)))
        (𝓝[>] 1) (𝓝 δ) := by
  have hL : ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    refine (Real.log_pos ?_).ne'
    rw [lt_div_iff₀ (by linarith [hs.1])]
    linarith [hs.2]
  have hU : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s ≠ 0 := by
    filter_upwards [hK.eventually_ne one_ne_zero] with s hs
    exact (div_ne_zero_iff.mp hs).1
  unfold NumberField.Set.HasDirichletDensity
  constructor
  · intro h
    have h' := h.mul hK
    rw [mul_one] at h'
    refine h'.congr' ?_
    filter_upwards [hU, hL] with s hs hl
    show NumberField.Set.primeIdealZetaSum S s /
        NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s *
      (NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s /
        Real.log (1 / (s - 1))) = NumberField.Set.primeIdealZetaSum S s / Real.log (1 / (s - 1))
    rw [div_mul_div_cancel₀ hs]
  · intro h
    have h' := h.div hK one_ne_zero
    rw [div_one] at h'
    refine h'.congr' ?_
    filter_upwards [hU, hL] with s hs hl
    show NumberField.Set.primeIdealZetaSum S s / Real.log (1 / (s - 1)) /
        (NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s /
          Real.log (1 / (s - 1))) = NumberField.Set.primeIdealZetaSum S s /
        NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s
    rw [div_div_div_cancel_right₀ hl]

/-- The set of all primes has upper Dirichlet density `1`.
Catalogue: nt-def-upper-dirichlet-density-of-a-set-of-primes. -/
theorem Nat.Primes.upperDirichletDensity_univ : Nat.Primes.upperDirichletDensity Set.univ = 1 := by
  unfold Nat.Primes.upperDirichletDensity
  refine (tendsto_const_nhds.congr' ?_).limsup_eq
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hpos : 0 < ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) :=
    hsum.tsum_pos (fun p => by positivity) ⟨2, Nat.prime_two⟩
      (Real.rpow_pos_of_pos (by exact_mod_cast Nat.prime_two.pos) _)
  rw [tsum_univ fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s), div_self hpos.ne']

/-- A finite set of primes has upper Dirichlet density `0`.
Catalogue: nt-def-upper-dirichlet-density-of-a-set-of-primes. -/
theorem Nat.Primes.upperDirichletDensity_of_finite {X : Set Nat.Primes} (hX : X.Finite) :
    Nat.Primes.upperDirichletDensity X = 0 := by
  have := hX.fintype
  have hT := tendsto_tsum_primes_rpow_neg_nhdsGT_one
  unfold Nat.Primes.upperDirichletDensity
  refine Tendsto.limsup_eq ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (Fintype.card X : ℝ))).div_atTop hT) ?_ ?_
  · filter_upwards with s
    exact div_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)
  · filter_upwards [self_mem_nhdsWithin, hT.eventually_gt_atTop 0] with s hs hpos
    have hs' : 1 < s := hs
    have hnum : ∑' p : X, (((p : Nat.Primes) : ℕ) : ℝ) ^ (-s) ≤ Fintype.card X := by
      rw [tsum_fintype]
      calc ∑ p : X, (((p : Nat.Primes) : ℕ) : ℝ) ^ (-s) ≤ ∑ _p : X, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast p.1.2.one_lt.le) (by linarith)
        _ = Fintype.card X := by simp
    exact div_le_div_of_nonneg_right hnum hpos.le

/-- The even numbers have natural density `1/2`.
Catalogue: nt-def-natural-density. -/
theorem Set.hasNatDensity_dvd_two : Set.HasNatDensity {n : ℕ | 2 ∣ n} (1 / 2) := by
  have hcount : ∀ N : ℕ, ({n : ℕ | 2 ∣ n} ∩ Set.Ioc 0 N).ncard = N / 2 := by
    intro N
    rw [← Nat.Ioc_filter_dvd_card_eq_div N 2, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_Ioc]
    all_goals tauto
  unfold Set.HasNatDensity
  simp_rw [hcount]
  have hlow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    rw [le_div_iff₀ hNpos, sub_mul, one_div_mul_cancel hNpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    rw [div_le_iff₀ hNpos]
    linarith

/-- The set of all natural numbers has natural density `1`.
Catalogue: nt-def-natural-density. -/
theorem Set.hasNatDensity_univ : Set.HasNatDensity Set.univ 1 := by
  unfold Set.HasNatDensity
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  show (1 : ℝ) = ((Set.univ ∩ Set.Ioc 0 N : Set ℕ).ncard : ℝ) / N
  rw [Set.univ_inter, ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero,
    div_self (by exact_mod_cast (by omega : N ≠ 0))]

/-- The set of all primes of a number field has natural density `1`.
Catalogue: nt-def-natural-density-of-a-set-of-primes-of-a-number-field. -/
theorem NumberField.Set.hasNaturalDensity_univ (K : Type*) [Field K] [NumberField K] :
    NumberField.Set.HasNaturalDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  obtain ⟨P, hP0, hPp⟩ :=
    Ring.not_isField_iff_exists_prime.mp (NumberField.RingOfIntegers.not_isField K)
  let v : HeightOneSpectrum (𝓞 K) := { asIdeal := P, isPrime := hPp, ne_bot := hP0 }
  unfold NumberField.Set.HasNaturalDensity
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Ideal.absNorm v.asIdeal, fun N hN => ?_⟩)
  have hfin : {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal ≤ N}.Finite :=
    Set.Finite.preimage (f := fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal)
      (fun a _ b _ h => HeightOneSpectrum.ext h) (Ideal.finite_setOfPred_absNorm_le N)
  have hpos : 0 < {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal ≤ N}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨v, hN⟩
  show (1 : ℝ) = ({w ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 K))) |
      Ideal.absNorm w.asIdeal ≤ N}.ncard : ℝ) /
    ({w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal ≤ N}.ncard : ℝ)
  rw [Set.sep_univ, div_self (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Degenerate case: the empty set of primes of a number field has natural density `0`.
Catalogue: nt-def-natural-density-of-a-set-of-primes-of-a-number-field. -/
theorem NumberField.Set.hasNaturalDensity_empty (K : Type*) [Field K] [NumberField K] :
    NumberField.Set.HasNaturalDensity (∅ : Set (HeightOneSpectrum (𝓞 K))) 0 := by
  unfold NumberField.Set.HasNaturalDensity
  simp

/-- Agreement: Mathlib's `Nat.lcmUpto 6` is `lcm(1, …, 6) = 60`.
Catalogue: nt-not-d-n-the-least-common-multiple-of-1-n. -/
theorem Nat.lcmUpto_six : Nat.lcmUpto 6 = 60 := by
  decide

end
