/-
Polynomial expansions in `q - 1` from those in `ħ` and from Laurent polynomials.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.PolynomialSum
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Expansions of box functions

A series of polynomials in `ħ` with finite moments is the image at `q = exp ħ` of one in
`X = q - 1` with finite moments, with the same values. At a primitive root of unity of prime order
a Laurent polynomial in `q` is congruent to its series in `X` at every order.

## Main results

* `CyclotomicAdic.toHbarPolynomial_fromHbarPolynomial`
* `CyclotomicAdic.isSummable_fromHbarPolynomial`
* `CyclotomicAdic.isCongr_laurent`
* `CyclotomicAdic.isCongr_eval_of_laurent`
-/

noncomputable section

open Finset OhtsukiGauss OhtsukiLaplace FormalGauss

namespace CyclotomicAdic

variable {σ : Type*}

/-- A series in `ħ` of polynomials as one in `X = q - 1`. -/
def fromHbarPolynomial (R : PowerSeries (MvPolynomial σ ℚ)) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.subst (PowerSeries.map MvPolynomial.C hbarX) R

/-- The series for `ħ` has no constant term. -/
theorem constantCoeff_hbarX : PowerSeries.constantCoeff hbarX = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

/-- The change back may be substituted. -/
theorem hasSubst_map_C_hbarX :
    PowerSeries.HasSubst (PowerSeries.map (MvPolynomial.C (σ := σ)) hbarX) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_hbarX, map_zero])

/-- The coefficient at `X ^ d` is a finite combination. -/
theorem coeff_fromHbarPolynomial (R : PowerSeries (MvPolynomial σ ℚ)) (d : ℕ) :
    PowerSeries.coeff d (fromHbarPolynomial R) = ∑ q ∈ range (d + 1), PowerSeries.coeff q R *
      MvPolynomial.C (PowerSeries.coeff d (hbarX ^ q)) := by
  rw [fromHbarPolynomial, PowerSeries.coeff_subst' hasSubst_map_C_hbarX]
  refine (finsum_eq_finsetSum_of_support_subset _ fun q hq => ?_).trans
    (sum_congr rfl fun q _ => by rw [smul_eq_mul, ← map_pow, PowerSeries.coeff_map])
  by_contra hqd
  refine right_ne_zero_of_mul (show PowerSeries.coeff q R *
    PowerSeries.coeff d ((PowerSeries.map MvPolynomial.C hbarX) ^ q) ≠ 0 by simpa using hq) ?_
  rw [← map_pow, PowerSeries.coeff_map, PowerSeries.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 constantCoeff_hbarX) q) d (by simpa using hqd),
    map_zero]

/-- The change back is a right inverse. -/
theorem toHbarPolynomial_fromHbarPolynomial (R : PowerSeries (MvPolynomial σ ℚ)) :
    toHbarPolynomial (fromHbarPolynomial R) = R := by
  have hE : PowerSeries.HasSubst (PowerSeries.exp (MvPolynomial σ ℚ) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [toHbarPolynomial, fromHbarPolynomial,
    PowerSeries.subst_comp_subst_apply hasSubst_map_C_hbarX hE]
  have h : PowerSeries.subst (PowerSeries.exp (MvPolynomial σ ℚ) - 1)
      (PowerSeries.map (MvPolynomial.C (σ := σ)) hbarX) = PowerSeries.X := by
    ext d : 1
    have h1 := coeff_toHbarPolynomial (σ := σ) (PowerSeries.map MvPolynomial.C hbarX) d
    rw [toHbarPolynomial] at h1
    rw [h1]
    have h2 := congrArg (fun G => MvPolynomial.C (σ := σ) (PowerSeries.coeff d G)) toHbar_hbarX
    simp only [coeff_toHbar, map_sum, map_mul, ← PowerSeries.coeff_map, PowerSeries.map_X] at h2
    exact h2
  rw [h, PowerSeries.X_subst]

/-- The change back keeps the moments finite. -/
theorem isSummable_fromHbarPolynomial {R : PowerSeries (MvPolynomial σ ℚ)} (hR : IsSummable R) :
    IsSummable (fromHbarPolynomial R) := by
  classical
  have key : ∀ d e, (PowerSeries.coeff d (fromHbarPolynomial R)).coeff e ≠ 0 →
      ∃ q ≤ d, (PowerSeries.coeff q R).coeff e ≠ 0 := fun d e he => by
    rw [coeff_fromHbarPolynomial, MvPolynomial.coeff_sum] at he
    obtain ⟨q, hq, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    rw [mul_comm, MvPolynomial.coeff_C_mul] at hne
    exact ⟨q, Nat.lt_succ_iff.1 (mem_range.1 hq), right_ne_zero_of_mul hne⟩
  choose D hD using hR.2
  refine ⟨fun d e he => ?_, fun N => ⟨∑ M ∈ range (N + 1), D M, fun e he => ?_⟩⟩
  · obtain ⟨q, hq, hne⟩ := key d e he
    have := hR.1 q e hne
    omega
  · obtain ⟨q, hq, hne⟩ := key _ e he
    have := hR.1 q e hne
    refine (hD (q - e.degree / 2) e (by rwa [Nat.sub_add_cancel (by omega)])).trans
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

/-- The values of the series in `X` are those of the series in `ħ`, changed back. -/
theorem map_eval_fromHbarPolynomial (a : σ → ℚ) (R : PowerSeries (MvPolynomial σ ℚ)) :
    PowerSeries.map (MvPolynomial.eval a) (fromHbarPolynomial R) =
      fromHbar (PowerSeries.map (MvPolynomial.eval a) R) := by
  ext d
  have hL : PowerSeries.HasSubst hbarX :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_hbarX
  rw [PowerSeries.coeff_map, coeff_fromHbarPolynomial, map_sum, fromHbar,
    PowerSeries.coeff_subst' hL]
  refine ((finsum_eq_finsetSum_of_support_subset _ fun q hq => ?_).trans
    (sum_congr rfl fun q _ => ?_)).symm
  · by_contra hqd
    refine right_ne_zero_of_mul (show
      PowerSeries.coeff q (PowerSeries.map (MvPolynomial.eval a) R) *
      PowerSeries.coeff d (hbarX ^ q) ≠ 0 by simpa using hq) ?_
    exact PowerSeries.X_pow_dvd_iff.1
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 constantCoeff_hbarX) q) d (by simpa using hqd)
  · rw [map_mul, MvPolynomial.eval_C, PowerSeries.coeff_map, smul_eq_mul]

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

include hζ in
/-- At every order an integral power of `ζ` is congruent to that power of `1 + X`. -/
theorem isCongr_zpow (n : ℕ) (k : ℤ) : IsCongr p ζ n (qPow (k : ℚ)) (ζ ^ k) := by
  have h1 : IsCongr p ζ (n + 2) (1 + PowerSeries.X) ζ := by
    refine ⟨fun i _ => ?_, 0, zero_mem _, ?_⟩
    · rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      split_ifs <;> simp [IsPIntegral, hp.out.ne_one]
    · rw [mul_zero, sub_eq_zero, partialSum, sum_range_succ', sum_range_succ',
        sum_eq_zero fun i _ => by simp [PowerSeries.coeff_one, PowerSeries.coeff_X]]
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · have h := (h1.pow j).mono (M := n) (by omega)
    rwa [← PowerSeries.binomialSeries_nat (R := ℚ), ← zpow_natCast,
      ← Int.cast_natCast (R := ℚ)] at h
  · have h2 := (h1.pow j).inv_of_constantCoeff hζ (by omega) (by
      simp only [map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
        Rat.num_one]
      exact_mod_cast fun hd => hp.out.ne_one (Nat.dvd_one.1 (by exact_mod_cast hd)))
    have hq : ((1 : PowerSeries ℚ) + PowerSeries.X) ^ j * qPow (((-(j : ℤ)) : ℤ) : ℚ) = 1 := by
      rw [← PowerSeries.binomialSeries_nat (R := ℚ), ← PowerSeries.binomialSeries_add]
      simp
    have heq : ((1 + PowerSeries.X : PowerSeries ℚ) ^ j)⁻¹ = qPow (((-(j : ℤ)) : ℤ) : ℚ) :=
      (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (by rw [mul_comm]; exact hq)
    have h3 := h2.2.mono (M := n) (by omega)
    rwa [heq, ← zpow_natCast, ← zpow_neg] at h3

include hζ in
/-- **At every order a Laurent polynomial in `q` at `ζ` is congruent to its series in `X`.** -/
theorem isCongr_laurent {φ : LaurentPolynomial ℤ →+* PowerSeries ℚ}
    (hφ : ∀ k : ℤ, φ (LaurentPolynomial.T k) = qPow (k : ℚ)) {ψ : LaurentPolynomial ℤ →+* ℂ}
    (hψ : ∀ k : ℤ, ψ (LaurentPolynomial.T k) = ζ ^ k) (n : ℕ) (Y : LaurentPolynomial ℤ) :
    IsCongr p ζ n (φ Y) (ψ Y) := by
  induction Y using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
  | C_mul_T k a =>
    rw [map_mul, map_mul, hφ, hψ]
    refine IsCongr.mul ?_ (isCongr_zpow hζ n k)
    rw [show φ (LaurentPolynomial.C a) = PowerSeries.C ((a : ℚ)) by
        rw [← RingHom.comp_apply φ, eq_intCast (φ.comp LaurentPolynomial.C), map_intCast],
      show ψ (LaurentPolynomial.C a) = (((a : ℚ)) : ℂ) by
        rw [← RingHom.comp_apply ψ, eq_intCast (ψ.comp LaurentPolynomial.C), Rat.cast_intCast]]
    exact isCongr_C (isPIntegral_intCast a)

include hζ in
/-- **The hypothesis of the box congruence from a series in `ħ`.** When a Laurent polynomial in
`q = exp ħ` expands to a value of `R`, then `(ζ - 1) ^ k` times its value at `ζ` is congruent at
every order to the value of `(exp ħ - 1) ^ k R` as a series in `X`. -/
theorem isCongr_eval_of_laurent {φ : LaurentPolynomial ℤ →+* PowerSeries ℚ}
    (hφ : ∀ k : ℤ, φ (LaurentPolynomial.T k) = PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ))
    {ψ : LaurentPolynomial ℤ →+* ℂ} (hψ : ∀ k : ℤ, ψ (LaurentPolynomial.T k) = ζ ^ k)
    {R : PowerSeries (MvPolynomial σ ℚ)} {a : σ → ℚ} {Y : LaurentPolynomial ℤ}
    (hY : PowerSeries.map (MvPolynomial.eval a) R = φ Y) (k n : ℕ) :
    IsCongr p ζ n (PowerSeries.map (MvPolynomial.eval a) (fromHbarPolynomial
        (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ k) * R)))
      ((ζ - 1) ^ k * ψ Y) := by
  let φ' : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
    (PowerSeries.substAlgHom (R := ℚ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_hbarX)).toRingHom.comp φ
  have hφ' : ∀ x, φ' x = fromHbar (φ x) := fun x =>
    congrFun (PowerSeries.coe_substAlgHom (R := ℚ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_hbarX)) (φ x)
  have hT : ∀ k : ℤ, φ' (LaurentPolynomial.T k) = qPow (k : ℚ) := fun k =>
    toHbar_injective (by rw [hφ', toHbar_fromHbar, hφ, toHbar_qPow])
  have hser : PowerSeries.map (MvPolynomial.eval a) (fromHbarPolynomial
      (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ k) * R)) =
      PowerSeries.X ^ k * φ' Y := by
    refine toHbar_injective ?_
    have hmap : PowerSeries.map (MvPolynomial.eval a)
        (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ k)) =
        (PowerSeries.exp ℚ - 1) ^ k := by
      ext d
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, MvPolynomial.eval_C]
    rw [map_eval_fromHbarPolynomial, toHbar_fromHbar, map_mul, hmap, hY, map_mul, map_pow,
      toHbar_apply PowerSeries.X, PowerSeries.subst_X hasSubst_expSubOne, hφ', toHbar_fromHbar]
  rw [hser]
  exact ((isCongr_X_pow_mul_iff (sub_ne_zero.2 (hζ.ne_one hp.out.one_lt))).2
    (isCongr_laurent hζ hT hψ n Y)).mono (Nat.le_add_right _ _)

end CyclotomicAdic

end
