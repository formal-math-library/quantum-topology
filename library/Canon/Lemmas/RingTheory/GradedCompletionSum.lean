import Canon.Lemmas.RingTheory.GradedCompletionExpMul

/-!
# Sums of filtered sequences in a graded completion

The graded completion of a graded algebra is complete for the filtration by the degree: a
sequence `s 0, s 1, s 2, …` of elements in which `s n` has no terms of degree below `n` has a
sum, whose term of degree `d` is the sum of the terms of degree `d` of `s 0, …, s d`.

## Main definitions

* `GradedCompletion.sumSeq 𝒜`: the sum of a sequence, linear in the sequence.
* `GradedCompletion.filteredSeries 𝒜`: the formal power series in one variable `t` over the
  completion whose coefficient of `t ^ n` has no terms of degree below `n`, a subalgebra.
* `GradedCompletion.seriesSum`: the sum at `t = 1` of such a series.

## Main statements

* `GradedCompletion.map_sumSeq`: a linear map of completions that does not lower the starting
  degree commutes with the sums of filtered sequences.
* `GradedCompletion.seriesSum_mul`: the sum at `t = 1` is multiplicative on the filtered series.
* `GradedCompletion.exp_seriesSum`: the sum at `t = 1` turns the formal exponential of a series
  without constant term into the exponential of the completion.
* `GradedCompletion.map_exp_of_filtered`: a multiplicative linear map of completions that does
  not lower the starting degree commutes with the exponential.
-/

open Finset PowerSeries

namespace GradedCompletion

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

section SumSeq

variable (𝒜) in
/-- The sum `s 0 + s 1 + s 2 + ⋯` of a sequence of elements of a graded completion in which
`s n` has no terms of degree below `n`: its term of degree `d` is the sum of the terms of
degree `d` of `s 0, …, s d`. For other sequences the same finite sums are used, so that the map
is defined and linear on all sequences. -/
noncomputable def sumSeq : (ℕ → GradedCompletion 𝒜) →ₗ[R] GradedCompletion 𝒜 where
  toFun s := ⟨PowerSeries.mk fun d => ∑ n ∈ range (d + 1), component 𝒜 d (s n), fun d => by
    rw [coeff_mk]
    exact Submodule.sum_mem _ fun n _ => component_mem d (s n)⟩
  map_add' s t := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_add]
    simp only [component_apply, coeff_mk, Pi.add_apply, map_add, sum_add_distrib]
  map_smul' r s := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_smul]
    simp only [component_apply, coeff_mk, Pi.smul_apply, Subalgebra.coe_smul,
      PowerSeries.coeff_smul, RingHom.id_apply, smul_sum]

/-- The term of degree `d` of the sum of a sequence: only the first `d + 1` members of the
sequence contribute. -/
theorem component_sumSeq (s : ℕ → GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (sumSeq 𝒜 s) = ∑ n ∈ range (d + 1), component 𝒜 d (s n) :=
  coeff_mk d fun d => ∑ n ∈ range (d + 1), component 𝒜 d (s n)

/-- The sum of a sequence whose `n`-th member has no terms of degree below `n` agrees with its
partial sum of length `N` up to terms of degree at least `N`. -/
theorem sumSeq_sub_sum_mem_degreeGE {s : ℕ → GradedCompletion 𝒜}
    (hs : ∀ n, s n ∈ degreeGE 𝒜 n) (N : ℕ) :
    sumSeq 𝒜 s - ∑ n ∈ range N, s n ∈ degreeGE 𝒜 N := by
  rw [mem_degreeGE]
  intro d hd
  rw [map_sub, component_sumSeq, map_sum, sub_eq_zero]
  refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
  exact mem_degreeGE.mp (hs n) d (by simpa using hn)

/-- The sum of a sequence of elements without terms of degree below `m` has no terms of degree
below `m`. -/
theorem sumSeq_mem_degreeGE {s : ℕ → GradedCompletion 𝒜} {m : ℕ}
    (hs : ∀ n, s n ∈ degreeGE 𝒜 m) : sumSeq 𝒜 s ∈ degreeGE 𝒜 m := by
  rw [mem_degreeGE]
  intro d hd
  rw [component_sumSeq]
  exact sum_eq_zero fun n _ => mem_degreeGE.mp (hs n) d hd

/-- Two elements of the completion whose difference has no terms of degree below `n`, for
every `n`, are equal. -/
theorem eq_of_forall_sub_mem_degreeGE {x y : GradedCompletion 𝒜}
    (h : ∀ n, x - y ∈ degreeGE 𝒜 n) : x = y := by
  refine GradedCompletion.ext fun d => ?_
  have h1 := mem_degreeGE.mp (h (d + 1)) d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h1

/-- A linear map of graded completions that does not lower the starting degree commutes with
the sum of a sequence whose `n`-th member has no terms of degree below `n`. -/
theorem map_sumSeq {T : GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ}
    (hT : ∀ n, ∀ x ∈ degreeGE 𝒜 n, T x ∈ degreeGE ℬ n) {s : ℕ → GradedCompletion 𝒜}
    (hs : ∀ n, s n ∈ degreeGE 𝒜 n) : T (sumSeq 𝒜 s) = sumSeq ℬ fun n => T (s n) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 := hT N _ (sumSeq_sub_sum_mem_degreeGE hs N)
  have h2 := sumSeq_sub_sum_mem_degreeGE (s := fun n => T (s n)) (fun n => hT n _ (hs n)) N
  rw [map_sub, map_sum] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

end SumSeq

section FilteredSeries

variable (𝒜) in
/-- The formal power series in one variable `t` with coefficients in a graded completion whose
coefficient of `t ^ n` has no terms of degree below `n`, for every `n`. Such a series can be
summed at `t = 1`; these series form a subalgebra of all power series over the completion. -/
noncomputable def filteredSeries : Subalgebra R (PowerSeries (GradedCompletion 𝒜)) where
  carrier := {F | ∀ n, coeff n F ∈ degreeGE 𝒜 n}
  mul_mem' := by
    intro F G hF hG n
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := mul_mem_degreeGE (hF p.1) (hG p.2)
    rwa [mem_antidiagonal.mp hp] at h
  add_mem' := by
    intro F G hF hG n
    rw [map_add]
    exact Submodule.add_mem _ (hF n) (hG n)
  algebraMap_mem' := by
    intro r n
    cases n with
    | zero =>
      rw [degreeGE_zero]
      exact Submodule.mem_top
    | succ n =>
      have h : coeff (n + 1) (algebraMap R (PowerSeries (GradedCompletion 𝒜)) r) = 0 := by
        rw [PowerSeries.algebraMap_apply, coeff_C, if_neg (Nat.succ_ne_zero n)]
      rw [h]
      exact Submodule.zero_mem _

/-- The sum at `t = 1` of a formal power series in `t` with coefficients in a graded
completion: the sum of the sequence of its coefficients. For a series of
`GradedCompletion.filteredSeries` this is the sum of all the coefficients. -/
noncomputable def seriesSum (F : PowerSeries (GradedCompletion 𝒜)) : GradedCompletion 𝒜 :=
  sumSeq 𝒜 fun n => coeff n F

/-- The term of degree `d` of the sum at `t = 1`: the sum of the terms of degree `d` of the
coefficients of `t ^ n` for `n ≤ d`. -/
theorem component_seriesSum (F : PowerSeries (GradedCompletion 𝒜)) (d : ℕ) :
    component 𝒜 d (seriesSum F) = ∑ n ∈ range (d + 1), component 𝒜 d (coeff n F) :=
  component_sumSeq _ d

/-- A sum over the pairs `(i, j)` with `i + j ≤ d`, arranged by the value of `i + j`, is the sum
over the square `i, j ≤ d` when the terms with `i + j > d` vanish. -/
theorem sum_range_sum_antidiagonal_eq_sum_range_sum_range {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : ℕ × ℕ → M) (hf : ∀ p : ℕ × ℕ, d < p.1 + p.2 → f p = 0) :
    ∑ n ∈ range (d + 1), ∑ p ∈ antidiagonal n, f p =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), f (i, j) := by
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
    (range (d + 1) ×ˢ range (d + 1)) fun p => p.1 + p.2 ≤ d]
  have h2 : ∑ p ∈ (range (d + 1) ×ˢ range (d + 1)).filter (fun p => ¬ p.1 + p.2 ≤ d),
      f p = 0 :=
    Finset.sum_eq_zero fun p hp => hf p (not_le.mp (Finset.mem_filter.mp hp).2)
  rw [h2, add_zero, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (d + 1)) (fun p hp => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
  refine Finset.sum_congr rfl fun n hn => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  have hn' := Finset.mem_range.mp hn
  simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The sum at `t = 1` is multiplicative on the filtered series. -/
theorem seriesSum_mul {F G : PowerSeries (GradedCompletion 𝒜)} (hF : F ∈ filteredSeries 𝒜)
    (hG : G ∈ filteredSeries 𝒜) : seriesSum (F * G) = seriesSum F * seriesSum G := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_seriesSum, component_mul]
  simp only [component_seriesSum, coeff_mul, map_sum, component_mul]
  rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := mem_antidiagonal.mp hq
  rw [sum_range_sum_antidiagonal_eq_sum_range_sum_range d
    (fun p => component 𝒜 q.1 (coeff p.1 F) * component 𝒜 q.2 (coeff p.2 G))]
  · rw [Finset.sum_mul_sum]
    have e1 : ∀ i ∈ range (d + 1), i ∉ range (q.1 + 1) →
        component 𝒜 q.1 (coeff i F) = 0 := by
      intro i _ hi
      exact mem_degreeGE.mp (hF i) q.1 (by simpa using hi)
    have e2 : ∀ j ∈ range (d + 1), j ∉ range (q.2 + 1) →
        component 𝒜 q.2 (coeff j G) = 0 := by
      intro j _ hj
      exact mem_degreeGE.mp (hG j) q.2 (by simpa using hj)
    symm
    rw [Finset.sum_subset (Finset.range_mono (show q.1 + 1 ≤ d + 1 by omega))
      (fun i hi hi' => by rw [e1 i hi hi']; simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_subset (Finset.range_mono (show q.2 + 1 ≤ d + 1 by omega))
      (fun j hj hj' => by rw [e2 j hj hj', mul_zero])]
  · intro p hp
    by_cases h1 : q.1 < p.1
    · rw [mem_degreeGE.mp (hF p.1) q.1 h1, zero_mul]
    · rw [mem_degreeGE.mp (hG p.2) q.2 (by omega), mul_zero]

/-- The sum at `t = 1` of the constant series `1` is `1`. -/
theorem seriesSum_one : seriesSum (1 : PowerSeries (GradedCompletion 𝒜)) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_seriesSum, Finset.sum_eq_single 0]
  · rw [coeff_zero_one]
  · intro n _ hn
    rw [coeff_one, if_neg hn, map_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- The sum at `t = 1` commutes with powers on the filtered series. -/
theorem seriesSum_pow {F : PowerSeries (GradedCompletion 𝒜)} (hF : F ∈ filteredSeries 𝒜)
    (q : ℕ) : seriesSum (F ^ q) = seriesSum F ^ q := by
  induction q with
  | zero => rw [pow_zero, pow_zero, seriesSum_one]
  | succ q ih => rw [pow_succ, seriesSum_mul (Subalgebra.pow_mem _ hF q) hF, ih, pow_succ]

variable [Algebra ℚ R]

/-- The exponential of the sum at `t = 1` of a filtered series `H` without constant term is
the sum at `t = 1` of the formal exponential of `H`. -/
theorem exp_seriesSum {H : PowerSeries (GradedCompletion 𝒜)} (hH : H ∈ filteredSeries 𝒜)
    (h0 : constantCoeff H = 0) :
    exp (seriesSum H) = seriesSum (evalSeries R H (PowerSeries.exp ℚ)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_exp, component_seriesSum]
  have h1 : ∀ n ∈ range (d + 1),
      component 𝒜 d (coeff n (evalSeries R H (PowerSeries.exp ℚ))) =
        ∑ q ∈ range (d + 1),
          algebraMap ℚ R ((q.factorial : ℚ)⁻¹) • component 𝒜 d (coeff n (H ^ q)) := by
    intro n hn
    rw [coeff_evalSeries_of_le h0 (PowerSeries.exp ℚ)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [PowerSeries.coeff_smul, map_smul, PowerSeries.coeff_exp, one_div]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← seriesSum_pow hH, component_seriesSum, Finset.smul_sum]

/-- A multiplicative linear map of graded completions that fixes `1` and does not lower the
starting degree commutes with the exponential of the elements without a term of degree `0`. -/
theorem map_exp_of_filtered {T : GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ} (h1 : T 1 = 1)
    (hmul : ∀ x y, T (x * y) = T x * T y)
    (hT : ∀ n, ∀ x ∈ degreeGE 𝒜 n, T x ∈ degreeGE ℬ n) {x : GradedCompletion 𝒜}
    (hx : component 𝒜 0 x = 0) : T (exp x) = exp (T x) := by
  have hpow : ∀ n : ℕ, T (x ^ n) = T x ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ n ih => rw [pow_succ, pow_succ, hmul, ih]
  have hTx : component ℬ 0 (T x) = 0 :=
    mem_degreeGE.mp (hT 1 x (mem_degreeGE.mpr fun d hd => by
      obtain rfl : d = 0 := by omega
      exact hx)) 0 Nat.one_pos
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have e1 := (degreeGE_antitone ℬ (Nat.le_succ N)) (hT _ _ (exp_sub_sum_mem_degreeGE hx N))
  have e2 := (degreeGE_antitone ℬ (Nat.le_succ N)) (exp_sub_sum_mem_degreeGE hTx N)
  rw [map_sub, map_sum] at e1
  simp only [map_smul, hpow] at e1
  have e3 := Submodule.sub_mem _ e1 e2
  rwa [sub_sub_sub_cancel_right] at e3

end FilteredSeries

end GradedCompletion
