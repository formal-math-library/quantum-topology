import Canon.Lemmas.Subfactor.StandardRep
import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Lemmas.VonNeumann.SmallProjection

/-!
# Projections of a factor of type II₁ and their traces

Let `M` be a factor with a trace vector `Ξ`, so that `τ = vecSum Ξ` is its faithful normal
tracial state.

* `VonNeumannAlgebra.IsTraceSeq.exists_partialIsometry_of_vecSum_le`: a projection whose
  trace is at most that of another one is equivalent to a projection under it.
* `VonNeumannAlgebra.IsTraceSeq.exists_partialIsometry_of_vecSum_eq`: two projections of
  equal trace are the initial and the final projection of a partial isometry of `M`.
* `VonNeumannAlgebra.IsIIOneFactor.exists_isStarProjection_vecSum_eq`: if `M` has type II₁,
  then under every projection `p` there are projections of every trace between `0` and `τ p`.

The last statement is proved by exhaustion: small projections
(`VonNeumannAlgebra.IsIIOneFactor.exists_isStarProjection_trace_lt`) are added under `p` until
the trace is within a given distance of the target, and the resulting increasing sequence of
projections converges in trace norm, the unit ball being complete for that norm
(`VonNeumannAlgebra.isClosed_image_ampApply`).
-/

open scoped InnerProductSpace
open Filter Topology

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- The vector-sum functional at a projection is the square of its trace norm. -/
theorem vecSum_eq_norm_sq_of_isStarProjection (Ξ : lp (fun _ : ℕ => H) 2) {e : H →L[ℂ] H}
    (he : IsStarProjection e) : vecSum Ξ e = ((‖ampApply Ξ e‖ ^ 2 : ℝ) : ℂ) := by
  rw [← vecSum_star_mul_self, he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]

/-- In a factor with a trace vector, a projection `r` whose trace is at most that of a projection
`g` is equivalent to a projection under `g`: some partial isometry `v` of the factor has initial
projection `r` and final projection under `g`. -/
theorem IsTraceSeq.exists_partialIsometry_of_vecSum_le (hM : M.IsFactorB)
    (hΞ : M.IsTraceSeq Ξ) {r g : H →L[ℂ] H} (hr : r ∈ M) (hg : g ∈ M)
    (hrr : IsStarProjection r) (hgg : IsStarProjection g)
    (h : (vecSum Ξ r).re ≤ (vecSum Ξ g).re) :
    ∃ v ∈ M, v * star v * v = v ∧ star v * v = r ∧ g * v = v := by
  obtain ⟨v, hvM, hv, hvr, hgv, hcase⟩ := exists_partialIsometry_comparison M hM hr hg hrr hgg
  refine ⟨v, hvM, hv, ?_, hgv⟩
  rcases hcase with h1 | h1
  · exact h1
  · have he : IsStarProjection (star v * v) :=
      isStarProjection_star_mul_self_of_partialIsometry hv
    have heM : star v * v ∈ M := mul_mem (star_mem hvM) hvM
    have hep : star v * v * r = star v * v := by rw [mul_assoc, hvr]
    have hd : IsStarProjection (r - star v * v) := he.sub_of_mul_eq_left hrr hep
    by_contra hne
    have hne' : r - star v * v ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
    have hpos := hΞ.isTrace.re_pos_of_isStarProjection (sub_mem hr heM) hd hne'
    rw [vecSum_sub, hΞ.mul_comm _ (star_mem hvM) _ hvM, h1, Complex.sub_re] at hpos
    linarith

/-- **Projections of equal trace are equivalent.** In a factor with a trace vector, two
projections with the same trace are the initial and the final projection of a partial isometry of
the factor. -/
theorem IsTraceSeq.exists_partialIsometry_of_vecSum_eq (hM : M.IsFactorB)
    (hΞ : M.IsTraceSeq Ξ) {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M)
    (hpp : IsStarProjection p) (hqq : IsStarProjection q) (h : vecSum Ξ p = vecSum Ξ q) :
    ∃ v ∈ M, star v * v = p ∧ v * star v = q := by
  obtain ⟨v, hvM, hv, hvp, hqv⟩ :=
    hΞ.exists_partialIsometry_of_vecSum_le hM hp hq hpp hqq (by rw [h])
  refine ⟨v, hvM, hvp, ?_⟩
  have hfM : v * star v ∈ M := mul_mem hvM (star_mem hvM)
  have hf : IsStarProjection (v * star v) := by
    refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
    calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
      _ = v * star v := by rw [hv]
  have hvq : star v * q = star v := by
    have h1 := congrArg star hqv
    rwa [star_mul, hqq.isSelfAdjoint.star_eq] at h1
  have hfq : v * star v * q = v * star v := by rw [mul_assoc, hvq]
  have hd : IsStarProjection (q - v * star v) := hf.sub_of_mul_eq_left hqq hfq
  by_contra hne
  have hne' : q - v * star v ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
  have hpos := hΞ.isTrace.re_pos_of_isStarProjection (sub_mem hq hfM) hd hne'
  rw [vecSum_sub, hΞ.mul_comm _ hvM _ (star_mem hvM), hvp, h, sub_self, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- In a factor with a trace vector, let `q ≤ p` be projections and `r` a projection such that
`τ q + j τ r ≤ τ p`. Then some projection `q'` with `q ≤ q' ≤ p` has `τ q' = τ q + j τ r`: add
to `q` as many as `j` pairwise orthogonal copies of `r` under `p - q`. -/
theorem IsTraceSeq.exists_isStarProjection_add_nsmul (hM : M.IsFactorB)
    (hΞ : M.IsTraceSeq Ξ) {p q r : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M) (hr : r ∈ M)
    (hpp : IsStarProjection p) (hqq : IsStarProjection q) (hrr : IsStarProjection r)
    (hpq : p * q = q) (j : ℕ)
    (hj : (vecSum Ξ q).re + j * (vecSum Ξ r).re ≤ (vecSum Ξ p).re) :
    ∃ q' ∈ M, IsStarProjection q' ∧ p * q' = q' ∧ q' * q = q ∧
      vecSum Ξ q' = vecSum Ξ q + j * vecSum Ξ r := by
  have hs0 : 0 ≤ (vecSum Ξ r).re := (Complex.nonneg_iff.1 (vecSum_nonneg Ξ hrr.nonneg)).1
  induction j with
  | zero => exact ⟨q, hq, hqq, hpq, hqq.isIdempotentElem.eq, by simp⟩
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    obtain ⟨q₁, hq₁M, hq₁, hpq₁, hq₁q, hτ⟩ := ih (by linarith)
    have hq₁p : q₁ * p = q₁ := by
      have h1 := congrArg star hpq₁
      rwa [star_mul, hpp.isSelfAdjoint.star_eq, hq₁.isSelfAdjoint.star_eq] at h1
    have hg : IsStarProjection (p - q₁) := hq₁.sub_of_mul_eq_left hpp hq₁p
    have hgM : p - q₁ ∈ M := sub_mem hp hq₁M
    have hle : (vecSum Ξ r).re ≤ (vecSum Ξ (p - q₁)).re := by
      rw [vecSum_sub, hτ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith
    obtain ⟨v, hvM, hv, hvr, hgv⟩ :=
      hΞ.exists_partialIsometry_of_vecSum_le hM hr hgM hrr hg hle
    have hfM : v * star v ∈ M := mul_mem hvM (star_mem hvM)
    have hf : IsStarProjection (v * star v) := by
      refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
      calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
        _ = v * star v := by rw [hv]
    have hgf : (p - q₁) * (v * star v) = v * star v := by rw [← mul_assoc, hgv]
    have hfg : v * star v * (p - q₁) = v * star v := by
      have h1 := congrArg star hgf
      rwa [star_mul, hg.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] at h1
    have hq₁g : q₁ * (p - q₁) = 0 := by
      rw [mul_sub, hq₁p, hq₁.isIdempotentElem.eq, sub_self]
    have hq₁f : q₁ * (v * star v) = 0 := by
      rw [← hgf, ← mul_assoc, hq₁g, zero_mul]
    have hpg : p * (p - q₁) = p - q₁ := by
      rw [mul_sub, hpp.isIdempotentElem.eq, hpq₁]
    have hgq : (p - q₁) * q = 0 := by
      rw [sub_mul, hpq, hq₁q, sub_self]
    refine ⟨q₁ + v * star v, add_mem hq₁M hfM, hq₁.add hf hq₁f, ?_, ?_, ?_⟩
    · rw [mul_add, hpq₁, ← hgf, ← mul_assoc, hpg]
    · rw [add_mul, hq₁q, ← hfg, mul_assoc, hgq, mul_zero, add_zero]
    · rw [vecSum_add, hτ, hΞ.mul_comm _ hvM _ (star_mem hvM), hvr]
      push_cast
      ring

/-- In a factor of type II₁ with a trace vector, let `q ≤ p` be projections and
`τ q ≤ t ≤ τ p`. Then for every `ε > 0` some projection `q'` with `q ≤ q' ≤ p` has
`t - ε < τ q' ≤ t`. -/
theorem IsIIOneFactor.exists_isStarProjection_vecSum_near (hM : M.IsIIOneFactor)
    (hΞ : M.IsTraceSeq Ξ) {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M)
    (hpp : IsStarProjection p) (hqq : IsStarProjection q) (hpq : p * q = q) {t : ℝ}
    (hqt : (vecSum Ξ q).re ≤ t) (ht : t ≤ (vecSum Ξ p).re) {ε : ℝ} (hε : 0 < ε) :
    ∃ q' ∈ M, IsStarProjection q' ∧ p * q' = q' ∧ q' * q = q ∧ (vecSum Ξ q').re ≤ t ∧
      t - (vecSum Ξ q').re < ε := by
  obtain ⟨r, hrM, hrr, hr0, hrε⟩ := hM.exists_isStarProjection_trace_lt hΞ.isTrace hε
  have hs : 0 < (vecSum Ξ r).re := hΞ.isTrace.re_pos_of_isStarProjection hrM hrr hr0
  have hδ : 0 ≤ (t - (vecSum Ξ q).re) / (vecSum Ξ r).re := div_nonneg (by linarith) hs.le
  have h1 : (⌊(t - (vecSum Ξ q).re) / (vecSum Ξ r).re⌋₊ : ℝ) * (vecSum Ξ r).re ≤
      t - (vecSum Ξ q).re := (le_div_iff₀ hs).1 (Nat.floor_le hδ)
  have h2 : t - (vecSum Ξ q).re <
      ((⌊(t - (vecSum Ξ q).re) / (vecSum Ξ r).re⌋₊ : ℝ) + 1) * (vecSum Ξ r).re :=
    (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one _)
  obtain ⟨q', hq'M, hq', hpq', hq'q, hτ⟩ := hΞ.exists_isStarProjection_add_nsmul hM.1 hp hq hrM
    hpp hqq hrr hpq ⌊(t - (vecSum Ξ q).re) / (vecSum Ξ r).re⌋₊ (by linarith)
  have hre : (vecSum Ξ q').re = (vecSum Ξ q).re +
      (⌊(t - (vecSum Ξ q).re) / (vecSum Ξ r).re⌋₊ : ℝ) * (vecSum Ξ r).re := by
    rw [hτ, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero]
  refine ⟨q', hq'M, hq', hpq', hq'q, ?_, ?_⟩
  · rw [hre]
    linarith
  · rw [hre]
    linarith

/-- **Projections of every trace.** In a factor of type II₁ with a trace vector, for every
projection `p` and every real number `t` with `0 ≤ t ≤ τ p` some projection `q ≤ p` has trace
`t`. -/
theorem IsIIOneFactor.exists_isStarProjection_vecSum_eq (hM : M.IsIIOneFactor)
    (hΞ : M.IsTraceSeq Ξ) {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (vecSum Ξ p).re) :
    ∃ q ∈ M, IsStarProjection q ∧ p * q = q ∧ vecSum Ξ q = (t : ℂ) := by
  -- an increasing sequence of projections under `p` whose traces tend to `t` from below
  let S := {q : H →L[ℂ] H // q ∈ M ∧ IsStarProjection q ∧ p * q = q ∧ (vecSum Ξ q).re ≤ t}
  have step : ∀ (n : ℕ) (q : S), ∃ q' : S, q'.1 * q.1 = q.1 ∧
      t - (vecSum Ξ q'.1).re < (1 / 4 : ℝ) ^ n := fun n q => by
    obtain ⟨q', h1, h2, h3, h4, h5, h6⟩ := hM.exists_isStarProjection_vecSum_near hΞ hp q.2.1
      hpp q.2.2.1 q.2.2.2.1 q.2.2.2.2 ht (ε := (1 / 4 : ℝ) ^ n) (by positivity)
    exact ⟨⟨q', h1, h2, h3, h5⟩, h4, h6⟩
  choose f hf using step
  let q₀ : S := ⟨0, zero_mem M, IsStarProjection.zero _, mul_zero p, by
    rw [show vecSum Ξ (0 : H →L[ℂ] H) = 0 from hΞ.isTrace.map_zero, Complex.zero_re]
    exact ht0⟩
  let a : ℕ → S := fun n => Nat.rec (f 0 q₀) (fun n q => f (n + 1) q) n
  have ha : ∀ n, a (n + 1) = f (n + 1) (a n) := fun n => rfl
  have hmem : ∀ n, (a n).1 ∈ M := fun n => (a n).2.1
  have hproj : ∀ n, IsStarProjection (a n).1 := fun n => (a n).2.2.1
  have hpa : ∀ n, p * (a n).1 = (a n).1 := fun n => (a n).2.2.2.1
  have hle : ∀ n, (vecSum Ξ (a n).1).re ≤ t := fun n => (a n).2.2.2.2
  have hgap : ∀ n, t - (vecSum Ξ (a n).1).re < (1 / 4 : ℝ) ^ n := fun n => by
    cases n with
    | zero => exact (hf 0 q₀).2
    | succ n => rw [ha]; exact (hf (n + 1) (a n)).2
  have hsucc : ∀ n, (a (n + 1)).1 * (a n).1 = (a n).1 := fun n => by
    rw [ha]; exact (hf (n + 1) (a n)).1
  have hmono : ∀ n m, n ≤ m → (a m).1 * (a n).1 = (a n).1 := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact (hproj n).isIdempotentElem.eq
    | succ m _ ih => rw [← ih, ← mul_assoc, hsucc, ih]
  have hmono' : ∀ n m, n ≤ m → (a n).1 * (a m).1 = (a n).1 := fun n m hnm => by
    have h1 := congrArg star (hmono n m hnm)
    rwa [star_mul, (hproj n).isSelfAdjoint.star_eq, (hproj m).isSelfAdjoint.star_eq] at h1
  have hreal : ∀ n, vecSum Ξ (a n).1 = (((vecSum Ξ (a n).1).re : ℝ) : ℂ) := fun n => by
    rw [vecSum_eq_norm_sq_of_isStarProjection Ξ (hproj n), Complex.ofReal_re]
  -- the sequence is Cauchy in trace norm
  have hdist : ∀ n, dist (ampApply Ξ (a n).1) (ampApply Ξ (a (n + 1)).1) ≤
      1 * (1 / 2 : ℝ) ^ n := fun n => by
    have hd : IsStarProjection ((a (n + 1)).1 - (a n).1) :=
      (hproj n).sub_of_mul_eq_left (hproj (n + 1)) (hmono' n (n + 1) n.le_succ)
    have h1 : ((‖ampApply Ξ ((a (n + 1)).1 - (a n).1)‖ ^ 2 : ℝ) : ℂ) =
        (((vecSum Ξ (a (n + 1)).1).re - (vecSum Ξ (a n).1).re : ℝ) : ℂ) := by
      rw [← vecSum_eq_norm_sq_of_isStarProjection Ξ hd, vecSum_sub, hreal (n + 1), hreal n]
      push_cast
      simp
    have h2 : ‖ampApply Ξ ((a (n + 1)).1 - (a n).1)‖ ^ 2 =
        (vecSum Ξ (a (n + 1)).1).re - (vecSum Ξ (a n).1).re := by exact_mod_cast h1
    have h3 : ‖ampApply Ξ ((a (n + 1)).1 - (a n).1)‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [h2, ← pow_mul, mul_comm, pow_mul]
      have := hgap n
      have := hle (n + 1)
      norm_num at *
      linarith
    rw [dist_comm, dist_eq_norm, ← ampApply_sub, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3
  have hcauchy : CauchySeq fun n => ampApply Ξ (a n).1 :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) hdist
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the limit is given by an element of the algebra between `0` and `1`
  have hmemS : ∀ n, ampApply Ξ (a n).1 ∈
      ampApply Ξ '' {h : H →L[ℂ] H | h ∈ M ∧ 0 ≤ h ∧ h ≤ 1} := fun n =>
    ⟨(a n).1, ⟨hmem n, (hproj n).nonneg, sub_nonneg.1 (hproj n).one_sub.nonneg⟩, rfl⟩
  obtain ⟨x, ⟨hxM, hx0, -⟩, rfl⟩ := (isClosed_image_ampApply M Ξ hΞ.faithful).mem_of_tendsto hη
    (Eventually.of_forall hmemS)
  have hxsa : star x = x := (IsSelfAdjoint.of_nonneg hx0).star_eq
  have hleft : ∀ y : H →L[ℂ] H, Tendsto (fun n => ampApply Ξ (y * (a n).1)) atTop
      (𝓝 (ampApply Ξ (y * x))) := fun y =>
    ((ampCLM y : lp (fun _ : ℕ => H) 2 →L[ℂ] _).continuous.tendsto _).comp hη
  -- `a n ≤ x`
  have hax : ∀ n, (a n).1 * x = (a n).1 := fun n => by
    have h1 : Tendsto (fun m => ampApply Ξ ((a n).1 * (a m).1)) atTop
        (𝓝 (ampApply Ξ (a n).1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [hmono' n m hm]
    have h2 := tendsto_nhds_unique (hleft (a n).1) h1
    have h3 : ampApply Ξ ((a n).1 * x - (a n).1) = 0 := by rw [ampApply_sub, h2, sub_self]
    exact sub_eq_zero.1 (hΞ.faithful _ (sub_mem (mul_mem (hmem n) hxM) (hmem n)) h3)
  have hxa : ∀ n, x * (a n).1 = (a n).1 := fun n => by
    have h1 := congrArg star (hax n)
    rwa [star_mul, hxsa, (hproj n).isSelfAdjoint.star_eq] at h1
  have hxx : x * x = x := by
    have h1 : Tendsto (fun n => ampApply Ξ (x * (a n).1)) atTop (𝓝 (ampApply Ξ x)) := by
      simp only [hxa]
      exact hη
    have h2 := tendsto_nhds_unique (hleft x) h1
    have h3 : ampApply Ξ (x * x - x) = 0 := by rw [ampApply_sub, h2, sub_self]
    exact sub_eq_zero.1 (hΞ.faithful _ (sub_mem (mul_mem hxM hxM) hxM) h3)
  have hpx : p * x = x := by
    have h1 : Tendsto (fun n => ampApply Ξ (p * (a n).1)) atTop (𝓝 (ampApply Ξ x)) := by
      simp only [hpa]
      exact hη
    have h2 := tendsto_nhds_unique (hleft p) h1
    have h3 : ampApply Ξ (p * x - x) = 0 := by rw [ampApply_sub, h2, sub_self]
    exact sub_eq_zero.1 (hΞ.faithful _ (sub_mem (mul_mem hp hxM) hxM) h3)
  -- the trace of the limit
  have hτ1 : Tendsto (fun n => vecSum Ξ (a n).1) atTop (𝓝 (vecSum Ξ x)) :=
    (tendsto_const_nhds (x := Ξ)).inner hη
  have hτ2 : Tendsto (fun n => (vecSum Ξ (a n).1).re) atTop (𝓝 t) := by
    have hpow : Tendsto (fun n : ℕ => t - (1 / 4 : ℝ) ^ n) atTop (𝓝 t) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_sub t
      rwa [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds
      (fun n => by have := hgap n; linarith) hle
  have hτ3 : Tendsto (fun n => vecSum Ξ (a n).1) atTop (𝓝 (t : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto t).comp hτ2
    refine h.congr fun n => ?_
    exact (hreal n).symm
  exact ⟨x, hxM, ⟨hxx, IsSelfAdjoint.of_nonneg hx0⟩, hpx, tendsto_nhds_unique hτ1 hτ3⟩

end VonNeumannAlgebra
