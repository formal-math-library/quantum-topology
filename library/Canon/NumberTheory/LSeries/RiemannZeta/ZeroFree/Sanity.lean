import Canon.NumberTheory.LSeries.RiemannZeta.ZeroFree

open Complex ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- For `p` prime, `σ_t(p) = 1 + p^t`.
Catalogue: nt-def-divisor-power-sum-function-k-n. -/
theorem sigma_prime_test {p : ℕ} (hp : p.Prime) (k : ℕ) : σ k p = 1 + p ^ k := by
  simpa [Finset.sum_range_succ] using sigma_apply_prime_pow (k := k) (i := 1) hp

/-- Degenerate case (the boundary at height `0`): for `β ≥ 0`, the real point
`1 - β / log 2` lies in `Z(β)`; the region is closed and its width at `Im s = 0` is
`β / log 2`.
Catalogue: nt-def-classical-zero-free-region-for-the-riemann-zeta-function. -/
theorem one_sub_div_log_two_mem_classicalZeroFreeRegion {β : ℝ} (hβ : 0 ≤ β) :
    ((1 - β / Real.log 2 : ℝ) : ℂ) ∈ classicalZeroFreeRegion β := by
  have hq : 0 ≤ β / Real.log 2 := div_nonneg hβ (Real.log_nonneg one_le_two)
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, ofReal_re, ofReal_im, abs_zero,
    zero_add]
  exact ⟨le_rfl, by linarith⟩

/-- Characterisation (the right edge): for `β ≥ 0` and every height `t`, `10 + i t` is in `Z(β)`
and `11 + i t` is not.
Catalogue: nt-def-classical-zero-free-region-for-the-riemann-zeta-function. -/
theorem ten_add_mem_classicalZeroFreeRegion {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    ((10 : ℝ) : ℂ) + t * I ∈ classicalZeroFreeRegion β ∧
      ((11 : ℝ) : ℂ) + t * I ∉ classicalZeroFreeRegion β := by
  have hq : 0 ≤ β / Real.log (|t| + 2) :=
    div_nonneg hβ (Real.log_nonneg (by linarith [abs_nonneg t]))
  have hre : ∀ x : ℝ, ((x : ℂ) + t * I).re = x := fun x => by simp
  have him : ∀ x : ℝ, ((x : ℂ) + t * I).im = t := fun x => by simp
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, hre, him]
  refine ⟨⟨by linarith, le_rfl⟩, fun h => ?_⟩
  linarith [h.2]

/-- Characterisation: `Z(β)` is symmetric under complex conjugation (it depends on `|Im s|`).
Catalogue: nt-def-classical-zero-free-region-for-the-riemann-zeta-function. -/
theorem conj_mem_classicalZeroFreeRegion_iff (β : ℝ) (s : ℂ) :
    (starRingEnd ℂ) s ∈ classicalZeroFreeRegion β ↔ s ∈ classicalZeroFreeRegion β := by
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, conj_re, conj_im, abs_neg]

/-- Non-instance (the region narrows with the height): for `β > 0` and `t ≠ 0`, the point
`1 - β / log 2 + i t` is not in `Z(β)`, although its real part is the boundary at height `0`.
Catalogue: nt-def-classical-zero-free-region-for-the-riemann-zeta-function. -/
theorem not_mem_classicalZeroFreeRegion_of_im_ne_zero {β t : ℝ} (hβ : 0 < β) (ht : t ≠ 0) :
    ((1 - β / Real.log 2 : ℝ) : ℂ) + t * I ∉ classicalZeroFreeRegion β := by
  have hre : ∀ x : ℝ, ((x : ℂ) + t * I).re = x := fun x => by simp
  have him : ∀ x : ℝ, ((x : ℂ) + t * I).im = t := fun x => by simp
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, hre, him]
  intro h
  have hlt : Real.log 2 < Real.log (|t| + 2) :=
    Real.log_lt_log two_pos (by linarith [abs_pos.mpr ht])
  have : β / Real.log (|t| + 2) < β / Real.log 2 :=
    div_lt_div_of_pos_left hβ (Real.log_pos one_lt_two) hlt
  linarith [h.1]

/-- Characterisation: `Γ₀ + 1` is the left boundary of `Z(β)` (for `β ≥ 0`): `Γ₀(t) + 1` is in
`Z(β)` and `Γ₀(t) + 1 - δ` is not, for every `δ > 0`.
Catalogue: nt-con-contours-0-and-2. -/
theorem zeroFreeContour_add_one_mem_frontier {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    zeroFreeContour β t + 1 ∈ classicalZeroFreeRegion β ∧
      zeroFreeContour β t + 1 - δ ∉ classicalZeroFreeRegion β := by
  have hq : 0 ≤ β / Real.log (|t| + 2) :=
    div_nonneg hβ (Real.log_nonneg (by linarith [abs_nonneg t]))
  have hre : (zeroFreeContour β t).re = -(β / Real.log (|t| + 2)) := by
    simp [zeroFreeContour, neg_div]
  have him : (zeroFreeContour β t).im = t := by simp [zeroFreeContour]
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, add_re, add_im, sub_re, sub_im, one_re,
    one_im, ofReal_re, ofReal_im, hre, him, add_zero, sub_zero]
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  linarith [h.1]

/-- Characterisation: for `β > 0`, the contour `Γ₀` (`zeroFreeContour β`) lies in the open left
half-plane, `Re Γ₀(t) < 0`, and is parametrised by height (`Im Γ₀(t) = t`, traversed upwards).
Catalogue: nt-con-contours-0-and-2. -/
theorem zeroFreeContour_re_neg {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (zeroFreeContour β t).re < 0 ∧ (zeroFreeContour β t).im = t := by
  have hq : 0 < β / Real.log (|t| + 2) :=
    div_pos hβ (Real.log_pos (by linarith [abs_nonneg t]))
  have hre : (zeroFreeContour β t).re = -(β / Real.log (|t| + 2)) := by
    simp [zeroFreeContour, neg_div]
  exact ⟨by rw [hre]; linarith, by simp [zeroFreeContour]⟩

/-- Characterisation: `Γ₂` traces exactly the line `Re s = 1`, upwards (`t ↦ Im Γ₂(t)` is
strictly increasing).
Catalogue: nt-con-contours-0-and-2. -/
theorem range_reOneContour :
    Set.range reOneContour = {s : ℂ | s.re = 1} ∧ StrictMono fun t => (reOneContour t).im := by
  refine ⟨?_, fun a b h => by simpa [reOneContour] using h⟩
  ext s
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [reOneContour]
  · intro h
    exact ⟨s.im, Complex.ext (by simp [reOneContour, h]) (by simp [reOneContour])⟩

/-- Characterisation (the source's remark): for `0 ≤ β < log 2`, `z ∈ Z(β) - 1` and `z'` on
`Γ₂`, `1 + z + z' ≠ 1`, so `ζ(1 + z + z')` has no pole.
Catalogue: nt-con-contours-0-and-2. -/
theorem one_add_add_reOneContour_ne_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < Real.log 2) {z : ℂ}
    (hz : z + 1 ∈ classicalZeroFreeRegion β) (t : ℝ) : 1 + z + reOneContour t ≠ 1 := by
  simp only [classicalZeroFreeRegion, Set.mem_ofPred_eq, add_re, add_im, one_re, one_im,
    add_zero] at hz
  have hL : Real.log 2 ≤ Real.log (|z.im| + 2) :=
    Real.log_le_log two_pos (by linarith [abs_nonneg z.im])
  have hq : β / Real.log (|z.im| + 2) < 1 :=
    (div_lt_one (by linarith [Real.log_pos one_lt_two])).2 (by linarith)
  intro h
  have h' := congrArg Complex.re h
  simp [reOneContour] at h'
  linarith [hz.1]

/-- Characterisation (a pole in the strip): `s ↦ 1/s` is bounded on vertical strips, by `1` once
`|Im s| ≥ 1`, although it is unbounded near `0`.
Catalogue: nt-def-bounded-on-vertical-strips. -/
theorem isBoundedOnVerticalStrips_inv : IsBoundedOnVerticalStrips fun s : ℂ => s⁻¹ := by
  intro a b
  refine ⟨1, 1, fun s _ _ hs => ?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hs.trans (Complex.abs_im_le_norm s))

/-- Non-instance (both directions of `Im s`): `s ↦ exp(i s)` is not bounded on vertical strips:
`|exp(i s)| = exp(-Im s)` is bounded as `Im s → +∞` but not as `Im s → -∞`.
Catalogue: nt-def-bounded-on-vertical-strips. -/
theorem not_isBoundedOnVerticalStrips_exp_mul_I :
    ¬ IsBoundedOnVerticalStrips fun s : ℂ => Complex.exp (I * s) := by
  intro h
  obtain ⟨C, T, hCT⟩ := h 0 0
  obtain ⟨u, hTu, hCu, hu0⟩ : ∃ u : ℝ, T ≤ u ∧ C ≤ u ∧ 0 ≤ u :=
    ⟨max T (max C 0), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hb := hCT (-(u : ℂ) * I) (by simp) (by simp) (by simpa [abs_of_nonneg hu0] using hTu)
  have h1 : I * (-(u : ℂ) * I) = u := by linear_combination (-(u : ℂ)) * I_mul_I
  dsimp only at hb
  rw [h1, norm_exp_ofReal] at hb
  linarith [Real.add_one_le_exp u]

/-- Non-instance (every strip, not some strip): `s ↦ Re s · Im s` is not bounded on vertical
strips; it vanishes on the line `Re s = 0` but is unbounded on `Re s = 1`.
Catalogue: nt-def-bounded-on-vertical-strips. -/
theorem not_isBoundedOnVerticalStrips_re_mul_im :
    ¬ IsBoundedOnVerticalStrips fun s : ℂ => ((s.re * s.im : ℝ) : ℂ) := by
  intro h
  obtain ⟨C, T, hCT⟩ := h 1 1
  obtain ⟨u, hTu, hCu, hu0⟩ : ∃ u : ℝ, T ≤ u ∧ C < u ∧ 0 ≤ u :=
    ⟨max T (max (C + 1) 0), le_max_left _ _,
      lt_of_lt_of_le (lt_add_one C) ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hb := hCT (1 + (u : ℂ) * I) (by simp) (by simp) (by simpa [abs_of_nonneg hu0] using hTu)
  simp [abs_of_nonneg hu0] at hb
  linarith

/-- Agreement with Mathlib: `d_1` (divisors prime to `1`) is the divisor-counting function
`σ 0`.
Catalogue: nt-not-d-n-n-divisors-of-n-prime-to-n. -/
theorem coprimeDivisorCount_one : coprimeDivisorCount 1 = σ 0 := by
  ext n
  rw [sigma_zero_apply]
  show (n.divisors.filter fun d => d.Coprime 1).card = _
  simp

/-- Test (concrete values): `d_2(12) = 2` (the divisors `1, 3`), `d_12(35) = 4` (all of
`1, 5, 7, 35`) and `d_5(35) = 2` (the divisors `1, 7`).
Catalogue: nt-not-d-n-n-divisors-of-n-prime-to-n. -/
theorem coprimeDivisorCount_values :
    coprimeDivisorCount 2 12 = 2 ∧ coprimeDivisorCount 12 35 = 4 ∧
      coprimeDivisorCount 5 35 = 2 := by
  decide

/-- Characterisation (primes): for `p` prime, `d_N(p) = 1` if `p ∣ N` and `2` otherwise.
Catalogue: nt-not-d-n-n-divisors-of-n-prime-to-n. -/
theorem coprimeDivisorCount_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    coprimeDivisorCount N p = if p ∣ N then 1 else 2 := by
  show (p.divisors.filter fun d => d.Coprime N).card = _
  have hp1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [hp.divisors, Finset.filter_insert, Finset.filter_singleton]
  by_cases h : p ∣ N
  · have hc : ¬ p.Coprime N := fun hc => (hp.coprime_iff_not_dvd.1 hc) h
    simp [hc, h]
  · have hc : p.Coprime N := hp.coprime_iff_not_dvd.2 h
    rw [if_pos (Nat.coprime_one_left N), if_pos hc, if_neg h]
    exact Finset.card_pair_eq_two_iff.2 hp1
