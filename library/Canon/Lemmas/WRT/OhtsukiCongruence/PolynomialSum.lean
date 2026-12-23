/-
The congruence of exponential sums of polynomial expansions over a box.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.Monomial

/-!
# Box sums of functions with a polynomial expansion in `ζ - 1`

Let `R = ∑ X ^ d P_d` be a series in `X = q - 1` of polynomials whose formal moments are finite, and
`y` a function on the box `[0, p)^σ` congruent at `ζ` to the values of `R` at every order. Then the
sum over the box of `y` against a diagonal quadratic character, over the product of the Gauss sums,
is congruent to every fixed order, at all large primes, to the series that becomes at `q = exp ħ`
the formal Gaussian moments of `R`.

Route: below a bound free of `p` the terms are combinations of monomials; beyond it the degree
bound leaves every term a multiple of the power, and the tail absorbs the Gauss sums.

## Main results

* `CyclotomicAdic.toHbarPolynomial`
* `CyclotomicAdic.exists_isCongr_boxSum`
-/

noncomputable section

open Finset OhtsukiGauss OhtsukiLaplace FormalGauss

namespace FormalGauss

variable {σ K : Type*} [Field K]

/-- A series with monomials of bounded degree, each of degree at most twice the power, has finite
moments. -/
theorem isSummable_of_bounded {R : PowerSeries (MvPolynomial σ K)} (B : ℕ)
    (h : ∀ d e, (PowerSeries.coeff d R).coeff e ≠ 0 → e.degree ≤ 2 * d ∧ e.degree ≤ B) :
    IsSummable R :=
  ⟨fun d e he => (h d e he).1, fun _ => ⟨B, fun e he => (h _ e he).2⟩⟩

/-- A monomial of a product with a series of exponential type comes from one of the second factor
of no larger excess and, up to twice the excess, no smaller degree. -/
theorem IsExpType.exists_of_coeff_mul {S R : PowerSeries (MvPolynomial σ K)} (hS : IsExpType S)
    {d : ℕ} {e : σ →₀ ℕ} (he : (PowerSeries.coeff d (S * R)).coeff e ≠ 0) :
    ∃ d₁ d₂ : ℕ, ∃ e₁ e₂ : σ →₀ ℕ, d₁ + d₂ = d ∧ e₁.degree + e₂.degree = e.degree ∧
      e₁.degree ≤ d₁ ∧ (PowerSeries.coeff d₂ R).coeff e₂ ≠ 0 := by
  classical
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at he
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨u, v⟩, huv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [HasAntidiagonal.mem_antidiagonal] at hab huv
  exact ⟨a, b, u, v, hab, by rw [← huv, map_add], hS a u (left_ne_zero_of_mul hne'),
    right_ne_zero_of_mul hne'⟩

/-- A factor of exponential type keeps the moments finite. -/
theorem IsExpType.mul_isSummable {S R : PowerSeries (MvPolynomial σ K)} (hS : IsExpType S)
    (hR : IsSummable R) : IsSummable (S * R) := by
  choose D hD using hR.2
  refine ⟨fun d e he => ?_, fun N => ⟨2 * N + 2 + ∑ M ∈ range (N + 2), D M, fun e he => ?_⟩⟩
  · obtain ⟨a, b, u, v, hab, huv, hu, hv⟩ := hS.exists_of_coeff_mul he
    have := hR.1 b v hv
    omega
  · obtain ⟨a, b, u, v, hab, huv, hu, hv⟩ := hS.exists_of_coeff_mul he
    have hb := hR.1 b v hv
    have h := hD (b - v.degree / 2) v (by rwa [Nat.sub_add_cancel (by omega)])
    have := single_le_sum (f := D) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (show b - v.degree / 2 < N + 2 by omega))
    omega

end FormalGauss

namespace CyclotomicAdic

variable {σ : Type*}

/-- A series in `X = q - 1` of polynomials as a series in `ħ`, `q = exp ħ`. -/
def toHbarPolynomial (R : PowerSeries (MvPolynomial σ ℚ)) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.subst (PowerSeries.exp (MvPolynomial σ ℚ) - 1) R

/-- The coefficient at `ħ ^ d` is a finite combination. -/
theorem coeff_toHbarPolynomial (R : PowerSeries (MvPolynomial σ ℚ)) (d : ℕ) :
    PowerSeries.coeff d (toHbarPolynomial R) = ∑ q ∈ range (d + 1), PowerSeries.coeff q R *
      MvPolynomial.C (PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ q)) := by
  have hmap : PowerSeries.exp (MvPolynomial σ ℚ) - 1 =
      PowerSeries.map MvPolynomial.C (PowerSeries.exp ℚ - 1) := by
    rw [map_sub, map_one, PowerSeries.map_exp]
  rw [toHbarPolynomial, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (show
    PowerSeries.constantCoeff (PowerSeries.exp (MvPolynomial σ ℚ) - 1) = 0 by simp))]
  refine (finsum_eq_finsetSum_of_support_subset _ fun q hq => ?_).trans
    (sum_congr rfl fun q _ => by rw [smul_eq_mul, hmap, ← map_pow, PowerSeries.coeff_map])
  by_contra hqd
  refine right_ne_zero_of_mul (show PowerSeries.coeff q R *
    PowerSeries.coeff d ((PowerSeries.exp (MvPolynomial σ ℚ) - 1) ^ q) ≠ 0 by simpa using hq) ?_
  exact PowerSeries.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) q) d (by simpa using hqd)

variable [Fintype σ]

/-- The term `(exp ħ - 1) ^ q P` of a series in `ħ`. -/
def hbarTerm (q : ℕ) (P : MvPolynomial σ ℚ) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ q) * PowerSeries.C P

omit [Fintype σ] in
/-- The monomials of a term begin at its power and lie in its polynomial. -/
theorem coeff_hbarTerm_ne_zero {q : ℕ} {P : MvPolynomial σ ℚ} {d : ℕ} {e : σ →₀ ℕ}
    (h : (PowerSeries.coeff d (hbarTerm q P)).coeff e ≠ 0) : q ≤ d ∧ P.coeff e ≠ 0 := by
  rw [hbarTerm, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, MvPolynomial.coeff_C_mul] at h
  refine ⟨?_, right_ne_zero_of_mul h⟩
  by_contra hqd
  exact left_ne_zero_of_mul h (PowerSeries.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) q) d (by omega))

omit [Fintype σ] in
/-- A term whose degree is at most twice the power has finite moments. -/
theorem isSummable_hbarTerm {q : ℕ} {P : MvPolynomial σ ℚ}
    (hP : ∀ e, P.coeff e ≠ 0 → e.degree ≤ 2 * q) : IsSummable (hbarTerm q P) :=
  isSummable_of_bounded (2 * q) fun d e he => by
    obtain ⟨hqd, hc⟩ := coeff_hbarTerm_ne_zero he
    have := hP e hc
    exact ⟨by omega, this⟩

variable (c : σ → ℚ) (b : σ → ℚ)

/-- The moments of a term are the combination of those of its monomials. -/
theorem moments_expLinear_mul_hbarTerm (q : ℕ) (P : MvPolynomial σ ℚ)
    (hP : ∀ e, P.coeff e ≠ 0 → e.degree ≤ 2 * q) :
    moments c (expLinear b * hbarTerm q P) =
      ∑ u ∈ P.support, PowerSeries.C (P.coeff u) *
        moments c (expLinear b * hbarTerm q (MvPolynomial.monomial u 1)) := by
  classical
  suffices h : ∀ s ⊆ P.support,
      IsSummable (expLinear b * hbarTerm q (∑ u ∈ s, MvPolynomial.monomial u (P.coeff u))) ∧
      moments c (expLinear b * hbarTerm q (∑ u ∈ s, MvPolynomial.monomial u (P.coeff u))) =
        ∑ u ∈ s, PowerSeries.C (P.coeff u) *
          moments c (expLinear b * hbarTerm q (MvPolynomial.monomial u 1)) by
    conv_lhs => rw [P.as_sum]
    exact (h P.support subset_rfl).2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨isSummable_of_bounded 0 fun d e he => by simp [hbarTerm] at he,
      by simp [hbarTerm]⟩
  | insert u s hu ih =>
    intro hs
    obtain ⟨hsum, heq⟩ := ih fun x hx => hs (mem_insert_of_mem hx)
    have hmono : IsSummable (expLinear b * hbarTerm q (MvPolynomial.monomial u (1 : ℚ))) :=
      (isExpType_expLinear b).mul_isSummable (isSummable_hbarTerm fun e he => by
        rw [MvPolynomial.coeff_monomial] at he
        split_ifs at he with h
        · exact h ▸ hP u (MvPolynomial.mem_support_iff.1 (hs (mem_insert_self u s)))
        · exact absurd rfl he)
    have hone : IsSummable (expLinear b * hbarTerm q (MvPolynomial.monomial u (P.coeff u))) :=
      (isExpType_expLinear b).mul_isSummable (isSummable_hbarTerm fun e he => by
        rw [MvPolynomial.coeff_monomial] at he
        split_ifs at he with h
        · exact h ▸ hP u (MvPolynomial.mem_support_iff.1 (hs (mem_insert_self u s)))
        · exact absurd rfl he)
    have hsplit : ∀ A B, expLinear b * hbarTerm q (A + B) =
        expLinear b * hbarTerm q A + expLinear b * hbarTerm q B := fun A B => by
      simp only [hbarTerm, map_add, mul_add]
    rw [sum_insert hu, sum_insert hu, hsplit]
    refine ⟨⟨fun d e he => ?_, fun N => ?_⟩, ?_⟩
    · rw [map_add, MvPolynomial.coeff_add] at he
      rcases ne_or_eq ((PowerSeries.coeff d (expLinear b *
          hbarTerm q (MvPolynomial.monomial u (P.coeff u)))).coeff e) 0 with h1 | h1
      · exact hone.1 d e h1
      · exact hsum.1 d e (by simpa [h1] using he)
    · obtain ⟨D, hD⟩ := hone.2 N
      obtain ⟨D', hD'⟩ := hsum.2 N
      refine ⟨max D D', fun e he => ?_⟩
      rw [map_add, MvPolynomial.coeff_add] at he
      rcases ne_or_eq ((PowerSeries.coeff (N + e.degree / 2) (expLinear b *
          hbarTerm q (MvPolynomial.monomial u (P.coeff u)))).coeff e) 0 with h1 | h1
      · exact (hD e h1).trans (le_max_left _ _)
      · exact (hD' e (by simpa [h1] using he)).trans (le_max_right _ _)
    · rw [moments_add hone hsum, heq, ← moments_map_C_mul hmono, PowerSeries.map_C]
      refine congrArg₂ (· + ·) (congrArg (moments c) ?_) rfl
      simp only [hbarTerm]
      rw [show MvPolynomial.monomial u (P.coeff u) =
        MvPolynomial.C (P.coeff u) * MvPolynomial.monomial u 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one], map_mul]
      ring

variable [DecidableEq σ]

/-- The series in `X` of the moments of a monomial at a power of `X`. -/
def monomialSeries (f e : σ → ℤ) (q : ℕ) (u : σ →₀ ℕ) : PowerSeries ℚ :=
  fromHbar (moments (fun j => -1 / (2 * (f j : ℚ)))
    (expLinear (fun j => (e j : ℚ)) * hbarTerm q (MvPolynomial.monomial u (1 : ℚ))))

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- A monomial at a power of `ζ - 1` at least half its degree. -/
theorem isCongr_pow_mul_boxSum_monomial (hp2 : p ≠ 2) {f : σ → ℤ}
    (hf : ∀ j, (f j : ZMod p) ≠ 0) (e : σ → ℤ) {q : ℕ} {u : σ →₀ ℕ} (hu : u.degree ≤ 2 * q)
    {N : ℕ} (hN : N + u.degree + 1 ≤ (p - 1) / 2) :
    IsCongr p ζ N (monomialSeries f e q u)
      ((ζ - 1) ^ q * boxSum hζ f e fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j) := by
  set c : σ → ℚ := fun j => -1 / (2 * (f j : ℚ)) with hc
  set k := u.degree with hk
  set T := boxSum hζ f e fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  have h5 : 3 ≤ p := by have := hp.out.two_le; omega
  set Lq := PowerSeries.mk fun i => PowerSeries.coeff (i + 1) hbarX with hLqdef
  have hL0 : PowerSeries.constantCoeff hbarX = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hLq : hbarX = PowerSeries.X * Lq := by
    ext i
    rcases i with _ | i
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hL0
    · simp [hLqdef, PowerSeries.coeff_succ_X_mul]
  have hLq0 : PowerSeries.constantCoeff Lq = 1 := by
    have h := congrArg (PowerSeries.coeff 1) toHbar_hbarX
    rw [coeff_toHbar, sum_range_succ, range_one, sum_singleton,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_add, pow_one] at h
    rw [hLqdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simpa [PowerSeries.coeff_exp] using h
  set lq := partialSum ζ (p - 2) Lq
  have hlam : hbarValue p ζ = (ζ - 1) * lq := by
    rw [hbarValue, partialSum, show p - 1 = p - 2 + 1 by omega, sum_range_succ',
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, Rat.cast_zero, zero_mul, add_zero]
    simp only [lq, partialSum, hLqdef, PowerSeries.coeff_mk, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hlq : IsCongr p ζ (p - 2) Lq lq := isCongr_partialSum fun i hi => by
    simpa [hLqdef] using isPIntegral_coeff_hbarX (p := p) (i := i + 1) (by omega)
  obtain ⟨hlq0, hinv⟩ := hlq.inv_of_constantCoeff hζ (by omega) (by
    rw [hLq0, Rat.num_one]
    exact_mod_cast fun hd => hp.out.ne_one (Nat.dvd_one.1 (by exact_mod_cast hd)))
  set A := fromHbar (moments c (expLinear (fun j => (e j : ℚ)) *
    (PowerSeries.X ^ k * PowerSeries.C (MvPolynomial.monomial u (1 : ℚ))))) with hA
  have h1 := (((isCongr_X_pow_mul_iff hz (m := q)).2
    (isCongr_boxSum_monomial hζ hp2 hf e u)).mono (M := (p - 1) / 2) (Nat.le_add_right _ _)).mul
    ((hinv.mono (M := (p - 1) / 2) (by omega)).pow k)
  have hser : PowerSeries.X ^ q * A * Lq⁻¹ ^ k = PowerSeries.X ^ k * monomialSeries f e q u := by
    have hmono : IsSummable (hbarTerm q (MvPolynomial.monomial u (1 : ℚ))) :=
      isSummable_hbarTerm fun v hv => by
        rw [MvPolynomial.coeff_monomial] at hv
        split_ifs at hv with h
        · exact h ▸ hu
        · exact absurd rfl hv
    have hmono' : IsSummable (PowerSeries.X ^ k *
        PowerSeries.C (MvPolynomial.monomial u (1 : ℚ))) :=
      isSummable_of_bounded k fun d v hv => by
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at hv
        split_ifs at hv with h1 h2
        · rw [MvPolynomial.coeff_monomial] at hv
          split_ifs at hv with h3
          · subst h3; exact ⟨by omega, le_rfl⟩
          · exact absurd rfl hv
        · exact absurd (MvPolynomial.coeff_zero v) hv
        · exact absurd (MvPolynomial.coeff_zero v) hv
    have heq : PowerSeries.X ^ q * A = hbarX ^ k * monomialSeries f e q u := by
      refine toHbar_injective ?_
      rw [map_mul, map_mul, map_pow, map_pow, toHbar_hbarX, toHbar_apply PowerSeries.X,
        PowerSeries.subst_X hasSubst_expSubOne, hA, monomialSeries, toHbar_fromHbar,
        toHbar_fromHbar, ← moments_map_C_mul ((isExpType_expLinear _).mul_isSummable hmono'),
        ← moments_map_C_mul ((isExpType_expLinear _).mul_isSummable hmono), ← hc, hbarTerm,
        map_pow, map_pow, PowerSeries.map_X]
      refine congrArg (moments c) ?_
      ring
    rw [heq, hLq, mul_pow, show PowerSeries.X ^ k * Lq ^ k * monomialSeries f e q u * Lq⁻¹ ^ k =
      PowerSeries.X ^ k * monomialSeries f e q u * (Lq * Lq⁻¹) ^ k by ring,
      PowerSeries.mul_inv_cancel _ (by rw [hLq0]; exact one_ne_zero), one_pow, mul_one]
  rw [← hA, hser, hlam, mul_pow, show (ζ - 1) ^ q * ((ζ - 1) ^ u.degree * lq ^ u.degree * T) *
      lq⁻¹ ^ k = (ζ - 1) ^ k * ((ζ - 1) ^ q * T) * (lq * lq⁻¹) ^ k by rw [← hk]; ring,
    mul_inv_cancel₀ hlq0, one_pow, mul_one,
    show (p - 1) / 2 = ((p - 1) / 2 - k) + k by omega] at h1
  exact ((isCongr_X_pow_mul_iff hz).1 h1).mono (by omega)

/-- **The congruence of box sums.** For a series `R` in `X = q - 1` of polynomials with finite
moments, the series that becomes the moments at `q = exp ħ` is congruent to every fixed order, at
all large primes, to the box sum of every function congruent to the values of `R` at every order. -/
theorem exists_isCongr_boxSum (f e : σ → ℤ) (hf : ∀ j, f j ≠ 0)
    (R : PowerSeries (MvPolynomial σ ℚ)) (hR : IsSummable R) :
    ∃ F : PowerSeries ℚ,
      toHbar F = moments (fun j => -1 / (2 * (f j : ℚ)))
        (expLinear (fun j => (e j : ℚ)) * toHbarPolynomial R) ∧
      ∀ N, ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p → ∀ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
        (y : (σ → ℤ) → ℂ), (∀ a ∈ Fintype.piFinset fun _ : σ => range p, ∀ n,
          IsCongr p ζ n (PowerSeries.map (MvPolynomial.eval fun j => (a j : ℚ)) R)
            (y fun j => a j)) →
        IsCongr p ζ N F (boxSum hζ f e y) := by
  set c : σ → ℚ := fun j => -1 / (2 * (f j : ℚ)) with hc
  set b : σ → ℚ := fun j => (e j : ℚ) with hb
  refine ⟨fromHbar (moments c (expLinear b * toHbarPolynomial R)), toHbar_fromHbar _, fun N => ?_⟩
  choose D hD using hR.2
  set B : ℕ → ℕ := fun M => M + ∑ L ∈ range (M + 1), D L + 1 with hBdef
  have hB : ∀ M q u, (PowerSeries.coeff q R).coeff u ≠ 0 → q - u.degree / 2 ≤ M → q < B M :=
    fun M q u hu hle => by
      have h1 := hR.1 q u hu
      have h2 := hD (q - u.degree / 2) u (by rwa [Nat.sub_add_cancel (by omega)])
      have h3 := single_le_sum (f := D) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (show q - u.degree / 2 < M + 1 by omega))
      simp only [hBdef]
      omega
  have hBmono : Monotone (fun M => range (B M)) := fun M M' h => range_subset_range.2 (by
    have := sum_le_sum_of_subset (f := D) (range_subset_range.2 (show M + 1 ≤ M' + 1 by omega))
    simp only [hBdef]; omega)
  have hsum : ∀ q, IsSummable (expLinear b * hbarTerm q (PowerSeries.coeff q R)) := fun q =>
    (isExpType_expLinear b).mul_isSummable (isSummable_hbarTerm fun u hu => hR.1 q u hu)
  obtain ⟨-, hmom⟩ := coeff_moments_eq_sum (c := c) (R := expLinear b * toHbarPolynomial R)
    (J := fun M => range (B M)) (F := fun q => expLinear b * hbarTerm q (PowerSeries.coeff q R))
    hBmono (fun d => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mul]
      rw [sum_comm]
      refine sum_congr rfl fun ij hij => ?_
      rw [coeff_toHbarPolynomial, mul_sum]
      refine (sum_congr rfl fun q _ => by
        rw [hbarTerm, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]; ring).trans
        (sum_subset (range_subset_range.2 ?_) fun q _ hq => ?_)
      · have := mem_antidiagonal.1 hij
        simp only [hBdef]; omega
      · rw [hbarTerm, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
          PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) q)
            ij.2
            (by simpa using hq), map_zero, zero_mul, mul_zero])
    hsum fun q d u hu => by
      obtain ⟨a, a', v, v', haa, hvv, hv, hv'⟩ := (isExpType_expLinear b).exists_of_coeff_mul hu
      obtain ⟨hqa, hc'⟩ := coeff_hbarTerm_ne_zero hv'
      exact mem_range.2 (hB _ q v' hc' (by omega))
  refine ⟨4 * (N + 2 * B N) + 8 + ∑ j, (f j).natAbs +
    ∑ q ∈ range (B N), ∑ u ∈ (PowerSeries.coeff q R).support,
      ((PowerSeries.coeff q R).coeff u).den, fun p _ hp0 ζ hζ y hy => ?_⟩
  have hp2 : p ≠ 2 := by omega
  have hf' : ∀ j, (f j : ZMod p) ≠ 0 := fun j h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hf j)) (Int.natCast_dvd.1 h)
    have h2 := single_le_sum (f := fun j => (f j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (Fact.out : p.Prime).one_lt)
  set h := (p - 1) / 2 with hh
  set D' := B N + N + Fintype.card σ * h with hD'
  have hmain : IsCongr p ζ N (∑ q ∈ range (B N), ∑ u ∈ (PowerSeries.coeff q R).support,
        PowerSeries.C ((PowerSeries.coeff q R).coeff u) * monomialSeries f e q u)
      (∑ q ∈ range (B N), ∑ u ∈ (PowerSeries.coeff q R).support,
        (((PowerSeries.coeff q R).coeff u : ℚ) : ℂ) *
          ((ζ - 1) ^ q * boxSum hζ f e fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j)) := by
    refine isCongr_sum _ _ _ fun q hq => isCongr_sum _ _ _ fun u hu => ?_
    have hne := MvPolynomial.mem_support_iff.1 hu
    have hdeg := hR.1 q u hne
    refine (isCongr_C fun hd => ?_).mul (isCongr_pow_mul_boxSum_monomial hζ hp2 hf' e hdeg (by
      have := mem_range.1 hq; omega))
    have h1 := Nat.le_of_dvd (Rat.den_pos _) hd
    have h2 := single_le_sum (f := fun u => ((PowerSeries.coeff q R).coeff u).den)
      (fun _ _ => Nat.zero_le _) hu
    have h3 := single_le_sum (f := fun q => ∑ u ∈ (PowerSeries.coeff q R).support,
      ((PowerSeries.coeff q R).coeff u).den) (fun _ _ => Nat.zero_le _) hq
    omega
  choose! r hr hre using fun a ha => (hy a ha D').2
  have hint : ∀ q, ∀ a ∈ Fintype.piFinset fun _ : σ => range p,
      IsPIntegral p (MvPolynomial.eval (fun j => (a j : ℚ)) (PowerSeries.coeff q R)) :=
    fun q a ha => by simpa using (hy a ha (q + 1)).1 q q.lt_succ_self
  set T : ℕ → ℂ := fun q => boxSum hζ f e fun a =>
    ((MvPolynomial.eval (fun j => (a j : ℚ)) (PowerSeries.coeff q R) : ℚ) : ℂ) with hT
  have hsplit : boxSum hζ f e y = ∑ q ∈ range D', (ζ - 1) ^ q * T q +
      (ζ - 1) ^ D' * boxSum hζ f e (fun a => r fun j => (a j).toNat) := by
    simp only [hT, boxSum, mul_div_assoc', ← sum_div, ← add_div, mul_sum]
    congr 1
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have := hre a ha
    rw [partialSum, sub_eq_iff_eq_add'] at this
    simp only [Int.toNat_natCast, Int.cast_natCast]
    rw [this, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun q _ => ?_
      rw [PowerSeries.coeff_map]; ring
    · ring
  have hlow : ∀ q ∈ range (B N), (ζ - 1) ^ q * T q = ∑ u ∈ (PowerSeries.coeff q R).support,
      (((PowerSeries.coeff q R).coeff u : ℚ) : ℂ) *
        ((ζ - 1) ^ q * boxSum hζ f e fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j) := fun q _ => by
    simp only [hT, boxSum, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [Int.cast_natCast]
    rw [MvPolynomial.eval_eq', Rat.cast_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    push_cast
    ring
  have hhigh : ∀ q ∈ Ico (B N) D', ∃ z ∈ localAdjoin p ζ, (ζ - 1) ^ q * T q = (ζ - 1) ^ N * z :=
    fun q hq => by
    have hqN : N ≤ q := by have := (mem_Ico.1 hq).1; simp only [hBdef] at this; omega
    have hk : (PowerSeries.coeff q R).totalDegree / 2 ≤ q - N := by
      by_contra hlt
      obtain ⟨u, hu, hmax⟩ : ∃ u ∈ (PowerSeries.coeff q R).support,
          (PowerSeries.coeff q R).totalDegree = u.degree := by
        have hne : (PowerSeries.coeff q R).support.Nonempty := by
          rw [nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
          intro h0; rw [h0] at hlt; simp at hlt
        obtain ⟨u, hu, hmax⟩ := exists_max_image _ (fun u : σ →₀ ℕ => u.degree) hne
        refine ⟨u, hu, le_antisymm (Finset.sup_le fun v hv => ?_) ?_⟩
        · rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← Finsupp.degree_eq_sum]; exact hmax v hv
        · have := MvPolynomial.le_totalDegree hu
          rwa [Finsupp.sum_fintype _ _ fun _ => rfl, ← Finsupp.degree_eq_sum] at this
      rw [hmax] at hlt
      have := hB N q u (MvPolynomial.mem_support_iff.1 hu) (by omega)
      have := (mem_Ico.1 hq).1
      omega
    refine ⟨_, mul_mem (pow_mem self_sub_one_mem (q - N - (PowerSeries.coeff q R).totalDegree / 2))
      (pow_mul_boxSum_mem hζ hp2 hf' e _ le_rfl (hint q)), ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    simp only [hT]
    congr 2
    omega
  choose! z hzm hze using hhigh
  choose w hw hwe using fun j => exists_inv_gaussSum hζ hp2 (hf' j)
  have hrest : ∃ x ∈ localAdjoin p ζ,
      (ζ - 1) ^ D' * boxSum hζ f e (fun a => r fun j => (a j).toNat) = (ζ - 1) ^ N * x := by
    refine ⟨(ζ - 1) ^ B N * ((∏ j, w j) * ∑ a ∈ Fintype.piFinset fun _ : σ => range p,
      character hζ ((∑ j, (f j * (a j : ℤ) ^ 2 + e j * a j) : ℤ) : ZMod p) * r a),
      mul_mem (pow_mem self_sub_one_mem _) (mul_mem (prod_mem fun j _ => hw j)
        (sum_mem fun a ha => mul_mem (adjoin_le_localAdjoin ?_) (hr a ha))), ?_⟩
    · rw [character_apply]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _
    have hprod : (∏ j, ∑ x, character hζ ((f j : ZMod p) * x ^ 2)) * ∏ j, w j =
        (ζ - 1) ^ (Fintype.card σ * h) := by
      rw [← prod_mul_distrib, prod_congr rfl fun j _ => hwe j, prod_const, card_univ, ← pow_mul,
        mul_comm]
    simp only [boxSum, Int.toNat_natCast]
    rw [hD', pow_add, ← hprod, mul_div_assoc', div_eq_iff
      (prod_ne_zero_iff.2 fun j _ => sum_addChar_sq_ne_zero hζ hp2 (hf' j))]
    rw [pow_add]
    ring
  obtain ⟨x, hx, hxe⟩ := hrest
  have htail : IsCongr p ζ N 0
      (∑ q ∈ Ico (B N) D', (ζ - 1) ^ q * T q + (ζ - 1) ^ N * x) :=
    isCongr_zero_iff.2 ⟨∑ q ∈ Ico (B N) D', z q + x, add_mem (sum_mem hzm) hx, by
      rw [mul_add, mul_sum, sum_congr rfl hze]⟩
  have hall := hmain.add htail
  rw [add_zero, ← sum_congr rfl hlow, ← add_assoc,
    sum_range_add_sum_Ico _ (show B N ≤ D' by omega), ← hxe, ← hsplit] at hall
  refine hall.of_coeff_eq fun i hi => ?_
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (coeff_eq_zero_of_toHbar (fun d hd => ?_) i hi))
  have hC : ∀ a : ℚ, toHbar (PowerSeries.C a) = PowerSeries.C a := fun a => by
    rw [toHbar_apply, PowerSeries.subst_C]
    rfl
  rw [map_sub, map_sub, sub_eq_zero, toHbar_fromHbar, hmom d, map_sum, map_sum]
  refine (sum_congr rfl fun q _ => ?_).trans
    (sum_subset (hBmono hd.le) fun q _ hq => ?_).symm
  · rw [moments_expLinear_mul_hbarTerm c b q _ fun u hu => hR.1 q u hu, map_sum]
    simp only [map_mul, hC, monomialSeries, toHbar_fromHbar, ← hc, ← hb]
  · by_contra hne
    have hfin : ∃ v, (PowerSeries.coeff (d + v.degree / 2)
        (expLinear b * hbarTerm q (PowerSeries.coeff q R))).coeff v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hne (by rw [coeff_moments_eq (D := 0) fun e he => absurd (hnone e) he]
                    exact sum_eq_zero fun e _ => by rw [hnone e, mul_zero])
    obtain ⟨v, hv⟩ := hfin
    obtain ⟨a, a', v₁, v₂, haa, hvv, hv₁, hv₂⟩ :=
      (isExpType_expLinear b).exists_of_coeff_mul hv
    obtain ⟨hqa, hc'⟩ := coeff_hbarTerm_ne_zero hv₂
    exact hq (mem_range.2 (hB d q v₂ hc' (by omega)))

end CyclotomicAdic

end
