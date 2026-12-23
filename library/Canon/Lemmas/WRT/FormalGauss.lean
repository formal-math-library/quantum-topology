/-
Formal Gaussian moments of series of polynomials.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Formal Gaussian moments

A series `R = ∑ ħ ^ d R_d` of polynomials over a field, in variables `n_i`, is integrated against the formal
Gaussian with variances `c_i / ħ`: a monomial of degree `2 j` lowers the power of `ħ` by `j`.
This makes sense when every monomial of `R_d` has degree at most `2 d` and, at each excess
`d - j`, only finitely many monomials occur. An exponential `exp (ħ ∑ a_i n_i)` goes to
`exp (ħ ∑ c_i a_i ² / 2)`.

## Main definitions and results

* `FormalGauss.moments`: the moments.
* `FormalGauss.moments_expLinear`: the moments of an exponential.
* `FormalGauss.coeff_moments_eq_sum`: the moments of a locally finite sum.
-/

noncomputable section

open Finset MvPolynomial Nat

namespace FormalGauss

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-- The moment of a monomial: `∏ (e_i - 1)!! c_i ^ (e_i / 2)` if all exponents are even. -/
def pairing (c : σ → K) (e : σ →₀ ℕ) : K :=
  ∏ i, if Even (e i) then (e i)! / (e i / 2)! * (c i / 2) ^ (e i / 2) else 0

/-- The formal Gaussian moments of a series of polynomials. -/
def moments (c : σ → K) (R : PowerSeries (MvPolynomial σ K)) : PowerSeries K :=
  PowerSeries.mk fun N =>
    ∑ᶠ e : σ →₀ ℕ, pairing c e * (PowerSeries.coeff (N + e.degree / 2) R).coeff e

/-- Every monomial at `ħ ^ d` has degree at most `d`, as in an exponential. -/
def IsExpType (R : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ d e, (PowerSeries.coeff d R).coeff e ≠ 0 → e.degree ≤ d

/-- The moments of `R` are finite sums: monomials at `ħ ^ d` have degree at most `2 d`, and at
every excess the degrees are bounded. -/
def IsSummable (R : PowerSeries (MvPolynomial σ K)) : Prop :=
  (∀ d e, (PowerSeries.coeff d R).coeff e ≠ 0 → e.degree ≤ 2 * d) ∧
    ∀ N, ∃ D, ∀ e, (PowerSeries.coeff (N + e.degree / 2) R).coeff e ≠ 0 → e.degree ≤ D

/-- The exponents of degree at most `D`. -/
def exponents (σ : Type*) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  open scoped Classical in (range (D + 1)).biUnion fun n => (univ : Finset σ).finsuppAntidiag n

/-- The exponents up to a degree. -/
theorem mem_exponents {D : ℕ} {e : σ →₀ ℕ} : e ∈ exponents σ D ↔ e.degree ≤ D := by
  classical
  simp [exponents, Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]

variable {c : σ → K} {R S : PowerSeries (MvPolynomial σ K)}

/-- A coefficient of the moments is a finite sum when the degrees are bounded. -/
theorem coeff_moments_eq {N D : ℕ}
    (h : ∀ e, (PowerSeries.coeff (N + e.degree / 2) R).coeff e ≠ 0 → e.degree ≤ D) :
    PowerSeries.coeff N (moments c R) =
      ∑ e ∈ exponents σ D, pairing c e * (PowerSeries.coeff (N + e.degree / 2) R).coeff e := by
  rw [moments, PowerSeries.coeff_mk]
  exact finsum_eq_finsetSum_of_support_subset _ fun e he =>
    mem_exponents.2 (h e (right_ne_zero_of_mul he))

omit [Fintype σ] in
/-- A series of exponential type can be integrated. -/
theorem IsExpType.isSummable (h : IsExpType R) : IsSummable R :=
  ⟨fun d e he => (h d e he).trans (by omega), fun N => ⟨2 * N, fun e he => by
    have := h _ e he; omega⟩⟩

omit [Fintype σ] in
/-- Sums keep exponential type. -/
theorem IsExpType.add (h : IsExpType R) (h' : IsExpType S) : IsExpType (R + S) := fun d e he => by
  rw [map_add, MvPolynomial.coeff_add] at he
  rcases ne_or_eq ((PowerSeries.coeff d R).coeff e) 0 with h1 | h1
  · exact h d e h1
  · exact h' d e (by simpa [h1] using he)

omit [Fintype σ] in
/-- Negatives keep exponential type. -/
theorem IsExpType.neg (h : IsExpType R) : IsExpType (-R) := fun d e he => h d e (by simpa using he)

omit [Fintype σ] in
/-- Products keep exponential type. -/
theorem IsExpType.mul (h : IsExpType R) (h' : IsExpType S) : IsExpType (R * S) := fun d e he => by
  classical
  rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at he
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨u, v⟩, huv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h1 := h a u (left_ne_zero_of_mul hne')
  have h2 := h' b v (right_ne_zero_of_mul hne')
  rw [HasAntidiagonal.mem_antidiagonal] at hab huv
  rw [← huv, map_add]
  simp only at hab h1 h2 ⊢
  omega

omit [Fintype σ] in
/-- A series of constants has exponential type. -/
theorem isExpType_map_C (s : PowerSeries K) :
    IsExpType (PowerSeries.map (MvPolynomial.C : K →+* MvPolynomial σ K) s) := fun d e he => by
  classical
  rw [PowerSeries.coeff_map, MvPolynomial.coeff_C] at he
  split_ifs at he with h
  · simp [← h]
  · exact absurd rfl he

omit [Fintype σ] in
/-- One has exponential type. -/
theorem isExpType_one : IsExpType (1 : PowerSeries (MvPolynomial σ K)) := by
  simpa using isExpType_map_C (σ := σ) (K := K) 1

omit [Fintype σ] in
/-- Finite products keep exponential type. -/
theorem IsExpType.prod {ι : Type*} {s : Finset ι} {F : ι → PowerSeries (MvPolynomial σ K)}
    (h : ∀ i ∈ s, IsExpType (F i)) : IsExpType (∏ i ∈ s, F i) :=
  prod_induction _ IsExpType (fun _ _ => IsExpType.mul) isExpType_one h

/-- The moments are additive. -/
theorem moments_add (h : IsSummable R) (h' : IsSummable S) :
    moments c (R + S) = moments c R + moments c S := by
  ext N
  obtain ⟨D, hD⟩ := h.2 N
  obtain ⟨D', hD'⟩ := h'.2 N
  have hmax : ∀ e, (PowerSeries.coeff (N + e.degree / 2) (R + S)).coeff e ≠ 0 →
      e.degree ≤ max D D' := fun e he => by
    rw [map_add, MvPolynomial.coeff_add] at he
    rcases ne_or_eq ((PowerSeries.coeff (N + e.degree / 2) R).coeff e) 0 with h1 | h1
    · exact (hD e h1).trans (le_max_left _ _)
    · exact (hD' e (by simpa [h1] using he)).trans (le_max_right _ _)
  rw [map_add, coeff_moments_eq hmax, coeff_moments_eq fun e he => (hD e he).trans (le_max_left D D'),
    coeff_moments_eq fun e he => (hD' e he).trans (le_max_right D D'), ← sum_add_distrib]
  simp only [map_add, MvPolynomial.coeff_add, mul_add]

/-- The moments commute with a change of the field of coefficients. -/
theorem moments_map {L : Type*} [Field L] (f : K →+* L) (c : σ → K)
    (R : PowerSeries (MvPolynomial σ K)) :
    moments (f ∘ c) (PowerSeries.map (MvPolynomial.map f) R) =
      PowerSeries.map f (moments c R) := by
  ext N
  have hp : ∀ e : σ →₀ ℕ, pairing (f ∘ c) e = f (pairing c e) := fun e => by
    simp [pairing, apply_ite f, map_ofNat]
  simp only [moments, PowerSeries.coeff_mk, PowerSeries.coeff_map, MvPolynomial.coeff_map, hp,
    ← map_mul]
  refine (AddMonoidHom.map_finsum_of_injective f.toAddMonoidHom f.injective _).symm

/-- The moments of zero vanish. -/
@[simp]
theorem moments_zero : moments c (0 : PowerSeries (MvPolynomial σ K)) = 0 := by
  ext N
  simp [moments]

/-- A factor without variables comes out of the moments. -/
theorem moments_map_C_mul (h : IsSummable R) (s : PowerSeries K) :
    moments c (PowerSeries.map MvPolynomial.C s * R) = s * moments c R := by
  ext N
  choose D hD using h.2
  set M := ∑ b ∈ range (N + 1), D b with hM
  have hterm : ∀ e : σ →₀ ℕ,
      (PowerSeries.coeff (N + e.degree / 2) (PowerSeries.map MvPolynomial.C s * R)).coeff e =
        ∑ ab ∈ antidiagonal N, PowerSeries.coeff ab.1 s *
          (PowerSeries.coeff (ab.2 + e.degree / 2) R).coeff e := fun e => by
    simp only [PowerSeries.coeff_mul, MvPolynomial.coeff_sum, PowerSeries.coeff_map,
      MvPolynomial.coeff_C_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (sum_subset_zero_on_sdiff (range_subset_range.2 (by omega)) (fun a ha => ?_)
      fun a ha => ?_).symm
    · rw [Finset.mem_sdiff, mem_range, mem_range] at ha
      by_contra hne
      have := h.1 _ e (right_ne_zero_of_mul hne)
      simp only at this
      omega
    · rw [mem_range] at ha
      simp only
      congr 4
      omega
  have hle : ∀ e : σ →₀ ℕ, (PowerSeries.coeff (N + e.degree / 2)
      (PowerSeries.map MvPolynomial.C s * R)).coeff e ≠ 0 → e.degree ≤ M := fun e he => by
    rw [hterm] at he
    obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    exact (hD b e (right_ne_zero_of_mul hne)).trans (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by have := mem_antidiagonal.1 hab; simp only at this; omega)))
  rw [coeff_moments_eq hle, PowerSeries.coeff_mul]
  simp only [hterm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ab hab => ?_
  rw [coeff_moments_eq (D := M) fun e he => (hD _ e he).trans (single_le_sum
      (fun _ _ => Nat.zero_le _) (mem_range.2 (by have := mem_antidiagonal.1 hab; omega))), mul_sum]
  exact sum_congr rfl fun e _ => by ring

variable [CharZero K]

/-- The exponential `exp (ħ ∑ a_i n_i)`. -/
def expLinear (a : σ → K) : PowerSeries (MvPolynomial σ K) :=
  PowerSeries.rescale (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i)
    (PowerSeries.exp (MvPolynomial σ K))

/-- The exponential of a sum of linear forms is the product. -/
theorem expLinear_add (a b : σ → K) : expLinear (a + b) = expLinear a * expLinear b := by
  rw [expLinear, expLinear, expLinear, PowerSeries.exp_mul_exp_eq_exp_add, ← sum_add_distrib]
  simp [add_mul]

/-- The exponential of zero is one. -/
theorem expLinear_zero : expLinear (0 : σ → K) = 1 := by
  simp [expLinear]

/-- The coefficients of the exponential of a linear form. -/
theorem coeff_coeff_expLinear (a : σ → K) (d : ℕ) (e : σ →₀ ℕ) :
    (PowerSeries.coeff d (expLinear a)).coeff e =
      if e.degree = d then ∏ i, a i ^ e i / (e i)! else 0 := by
  classical
  have hmon : ∀ k : σ → ℕ, ∏ i, (MvPolynomial.C (a i) * MvPolynomial.X i) ^ k i =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) (∏ i, a i ^ k i) := fun k => by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, map_prod,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [mul_pow]
  rw [expLinear, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Finset.sum_pow_eq_sum_piAntidiag,
    sum_mul, MvPolynomial.coeff_sum]
  simp only [hmon]
  have hnat : ∀ n : ℕ, (n : MvPolynomial σ K) = MvPolynomial.C (n : K) := fun n => by simp
  simp only [hnat, IsScalarTower.algebraMap_apply ℚ K (MvPolynomial σ K),
    MvPolynomial.algebraMap_eq, eq_ratCast, MvPolynomial.C_mul_monomial,
    mul_comm (MvPolynomial.monomial _ _) (MvPolynomial.C _), MvPolynomial.coeff_monomial]
  by_cases hd : e.degree = d
  · rw [if_pos hd, sum_eq_single (⇑e)]
    · rw [if_pos (by ext i; simp), prod_div_distrib]
      have hms := Nat.multinomial_spec univ (⇑e)
      rw [Finsupp.degree_eq_sum] at hd
      rw [hd] at hms
      have hne : ((∏ i, (e i)! : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _)
      rw [← hms]
      push_cast at hne ⊢
      have : (Nat.multinomial univ ⇑e : K) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos univ ⇑e).ne'
      field_simp
    · intro k _ hk
      exact if_neg fun h => hk (by rw [← h]; rfl)
    · intro hk
      exact absurd (by simpa [Finsupp.degree_eq_sum] using hd) hk
  · rw [if_neg hd]
    refine sum_eq_zero fun k hk => if_neg fun h => hd ?_
    rw [← h, Finsupp.degree_eq_sum]
    simpa using (mem_piAntidiag.1 hk).1

/-- The exponential of a linear form has exponential type. -/
theorem isExpType_expLinear (a : σ → K) : IsExpType (expLinear a) := fun d e he => by
  rw [coeff_coeff_expLinear] at he
  split_ifs at he with h
  · exact h.le
  · exact absurd rfl he

/-- The moments of an exponential. -/
theorem moments_expLinear (c a : σ → K) :
    moments c (expLinear a) =
      PowerSeries.rescale (∑ i, c i * a i ^ 2 / 2) (PowerSeries.exp K) := by
  classical
  ext N
  rw [coeff_moments_eq (D := 2 * N) fun e he => by
    have := isExpType_expLinear a _ e he; omega, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Finset.sum_pow_eq_sum_piAntidiag, sum_mul]
  simp only [coeff_coeff_expLinear, pairing]
  refine (sum_bij_ne_zero (fun k _ _ => Finsupp.equivFunOnFinite.symm fun i => 2 * k i)
    (fun k hk _ => mem_exponents.2 ?_) (fun k _ _ k' _ _ h => ?_) (fun e he hne => ?_)
    fun k hk _ => ?_).symm
  · rw [Finsupp.degree_eq_sum, ← (mem_piAntidiag.1 hk).1, mul_sum]
    simp
  · funext i
    simpa using DFunLike.congr_fun h i
  · have hdeg : e.degree = N + e.degree / 2 := by
      by_contra hd; exact hne (by rw [if_neg hd, mul_zero])
    have hev : ∀ i, Even (e i) := fun i => by
      by_contra hi
      exact hne (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (if_neg hi)) _)
    have hk : (fun i => e i / 2) ∈ piAntidiag univ N := mem_piAntidiag.2 ⟨by
      have h2 : e.degree = 2 * ∑ i, e i / 2 := by
        rw [Finsupp.degree_eq_sum, mul_sum]
        exact sum_congr rfl fun i _ => (Nat.two_mul_div_two_of_even (hev i)).symm
      omega, by simp⟩
    have he' : Finsupp.equivFunOnFinite.symm (fun i => 2 * (e i / 2)) = e := by
      ext i; simp [Nat.two_mul_div_two_of_even (hev i)]
    refine ⟨_, hk, fun h0 => hne ?_, he'⟩
    rw [if_pos hdeg, ← prod_mul_distrib]
    have hprod : ∏ i, (c i * a i ^ 2 / 2) ^ (e i / 2) = 0 := by
      simpa [(Nat.multinomial_pos _ _).ne', factorial_ne_zero] using h0
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hprod
    refine prod_eq_zero (mem_univ i) ?_
    obtain ⟨hi0, hi1⟩ := pow_eq_zero_iff'.1 hi
    have hei : e i ≠ 0 := fun h => hi1 (by simp [h])
    rcases mul_eq_zero.1 (by linear_combination 2 * hi0 : c i * a i ^ 2 = 0) with hc | ha
    · simp [hc, hev i, hi1]
    · simp [pow_eq_zero_iff two_ne_zero |>.1 ha, hei]
  · have hd : (Finsupp.equivFunOnFinite.symm fun i => 2 * k i).degree = 2 * N := by
      rw [Finsupp.degree_eq_sum, ← (mem_piAntidiag.1 hk).1, mul_sum]
      simp
    rw [if_pos (by omega)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, even_two_mul, if_true,
      Nat.mul_div_cancel_left _ two_pos, ← prod_mul_distrib]
    have hms := Nat.multinomial_spec univ k
    rw [(mem_piAntidiag.1 hk).1] at hms
    rw [← hms]
    push_cast [eq_ratCast]
    simp only [one_div]
    rw [mul_inv, ← prod_inv_distrib, ← mul_assoc]
    have : (Nat.multinomial univ k : K) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos univ k).ne'
    rw [show (Nat.multinomial univ k : K) * (∏ i, (c i * a i ^ 2 / 2) ^ k i) *
        (∏ i, ((k i)! : K)⁻¹) * (Nat.multinomial univ k : K)⁻¹ =
        (∏ i, (c i * a i ^ 2 / 2) ^ k i) * ∏ i, ((k i)! : K)⁻¹ by field_simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h2 : (((2 * k i)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero _)
    rw [show (a i) ^ (2 * k i) = (a i ^ 2) ^ k i from pow_mul _ _ _]
    field_simp
    ring

omit [CharZero K] in
/-- The moments of a sum that is finite at every power of `ħ`, the term `q` beginning at the
excess at which `q` enters the index sets. -/
theorem coeff_moments_eq_sum {ι : Type*} {F : ι → PowerSeries (MvPolynomial σ K)}
    {J : ℕ → Finset ι} (hJ : Monotone J)
    (hF : ∀ d, PowerSeries.coeff d R = ∑ q ∈ J d, PowerSeries.coeff d (F q))
    (hq : ∀ q, IsSummable (F q))
    (hw : ∀ q d e, (PowerSeries.coeff d (F q)).coeff e ≠ 0 → q ∈ J (d - e.degree / 2)) :
    IsSummable R ∧ ∀ N, PowerSeries.coeff N (moments c R) =
      ∑ q ∈ J N, PowerSeries.coeff N (moments c (F q)) := by
  choose D hD using fun q => (hq q).2
  have hterm : ∀ N (e : σ →₀ ℕ), (PowerSeries.coeff (N + e.degree / 2) R).coeff e =
      ∑ q ∈ J N, (PowerSeries.coeff (N + e.degree / 2) (F q)).coeff e := fun N e => by
    rw [hF, MvPolynomial.coeff_sum]
    refine (sum_subset (hJ (Nat.le_add_right _ _)) fun q _ hq' => ?_).symm
    by_contra hne
    exact hq' (by simpa using hw q _ e hne)
  have hle : ∀ N (e : σ →₀ ℕ), (PowerSeries.coeff (N + e.degree / 2) R).coeff e ≠ 0 →
      e.degree ≤ ∑ q ∈ J N, D q N := fun N e he => by
    rw [hterm] at he
    obtain ⟨q, hqJ, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    exact (hD q N e hne).trans (single_le_sum (f := fun q => D q N) (fun _ _ => Nat.zero_le _) hqJ)
  refine ⟨⟨fun d e he => ?_, fun N => ⟨_, hle N⟩⟩, fun N => ?_⟩
  · rw [hF, MvPolynomial.coeff_sum] at he
    obtain ⟨q, -, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    exact (hq q).1 d e hne
  · rw [coeff_moments_eq (hle N)]
    simp only [hterm, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q hqJ => (coeff_moments_eq fun e he => (hD q N e he).trans
      (single_le_sum (f := fun q => D q N) (fun _ _ => Nat.zero_le _) hqJ)).symm

end FormalGauss

end
