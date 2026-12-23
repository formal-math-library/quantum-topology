/-
Efimov's integrality theorem for the motivic series of a symmetric quiver.
-/
import Canon.Lemmas.QuiverSeries.Integrality
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integrality of the Donaldson–Thomas invariants of a symmetric quiver

Let `q` be transcendental in a field `K` of characteristic zero and `C` a symmetric integer matrix.
The motivic series `P = ∑ (-q) ^ (d C d) x ^ d / ∏ (q² ; q²) (d i)` satisfies one functional
equation at each vertex (`QuiverSeries.IsMotivic`). For every exponent `g • d₀`, with `d₀`
primitive, the Möbius sum of the logarithmic derivative of `P`, times `q⁻¹ - q`, is the degree
times a Laurent polynomial in `q` with integer coefficients: this is Efimov's integrality theorem.
-/

noncomputable section

namespace QuiverSeries

open MvPowerSeries Finset
open scoped ArithmeticFunction.Moebius

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]

/-- The quadratic form of a matrix at an exponent. -/
def quadForm (C : σ → σ → ℤ) (d : σ →₀ ℕ) : ℤ := ∑ i, ∑ j, C i j * d i * d j

/-- `(q² ; q²) n`. -/
def qFactorial (q : Kˣ) (n : ℕ) : K := ∏ j ∈ range n, (1 - (q : K) ^ (2 * (j + 1)))

/-- The functional equations of the motivic series of `C`, normalised at zero. -/
structure IsMotivic (q : Kˣ) (C : σ → σ → ℤ) (P : MvPowerSeries σ K) : Prop where
  constantCoeff : MvPowerSeries.constantCoeff P = 1
  single : ∀ i, P - shift q (Pi.single i 1) P =
    MvPowerSeries.C (((-q) ^ C i i : Kˣ) : K) * X i * shift q (C i) P

omit [DecidableEq σ] in
/-- The change of the quadratic form at a unit step. -/
theorem quadForm_add_single {C : σ → σ → ℤ} (hC : ∀ i j, C i j = C j i) (d : σ →₀ ℕ) (i : σ) :
    quadForm C (d + Finsupp.single i 1) = quadForm C d + 2 * pairing (C i) d + C i i := by
  classical
  have e : ∀ j, ((d + Finsupp.single i 1 : σ →₀ ℕ) j : ℤ) = d j + (if i = j then 1 else 0) := by
    intro j; simp [Finsupp.single_apply]
  simp only [quadForm, pairing, e, mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, Finset.sum_ite_eq, mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  simp only [hC _ i]
  ring

/-- The series with coefficients `(-q) ^ (d C d) / ∏ (q² ; q²) (d i)` is motivic. -/
theorem isMotivic_of_coeff (q : Kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (q : K) ^ n ≠ 1) {C : σ → σ → ℤ}
    (hC : ∀ i j, C i j = C j i) {P : MvPowerSeries σ K}
    (hP : ∀ d, coeff d P = (((-q) ^ quadForm C d : Kˣ) : K) / ∏ i, qFactorial q (d i)) :
    IsMotivic q C P := by
  have hne : ∀ n, qFactorial q n ≠ 0 := fun n => prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr
    (hq _ (by omega)).symm
  refine ⟨?_, fun i => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hP]
    simp [quadForm, qFactorial]
  ext d
  rw [map_sub, coeff_shift, mul_assoc, coeff_C_mul, X_def, coeff_monomial_mul, one_mul]
  have hpair : pairing (Pi.single i 1 : σ → ℤ) d = d i := by
    simp [pairing, Pi.single_apply]
  rw [hpair]
  by_cases h : Finsupp.single i 1 ≤ d
  · rw [if_pos h, coeff_shift]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single i 1 := ⟨_, (tsub_add_cancel_of_le h).symm⟩
    rw [add_tsub_cancel_right, hP, hP, quadForm_add_single hC]
    have hprod : ∏ j, qFactorial q ((e + Finsupp.single i 1 : σ →₀ ℕ) j) =
        (1 - (q : K) ^ (2 * (e i + 1))) * ∏ j, qFactorial q (e j) := by
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => qFactorial q (e j))
        (mem_univ i), ← mul_assoc]
      congr 1
      · simp [qFactorial, prod_range_succ, mul_comm]
      · exact prod_congr rfl fun j hj => by
          simp [(mem_erase.mp hj).1]
    have hq1 : (1 - (q : K) ^ (2 * (e i + 1))) ≠ 0 := sub_ne_zero.mpr (hq _ (by omega)).symm
    have hneg : (-q) ^ (2 * pairing (C i) e) = q ^ (2 * pairing (C i) e) := by
      rw [zpow_mul, zpow_mul]
      congr 1
      ext
      simp
    rw [hprod, zpow_add, zpow_add, hneg, Units.val_mul, Units.val_mul]
    have h2 : ((q ^ (2 * (((e + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℤ)) : Kˣ) : K) =
        (q : K) ^ (2 * (e i + 1)) := by
      rw [show (2 : ℤ) * (((e + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℤ) =
        ((2 * (e i + 1) : ℕ) : ℤ) by simp]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [h2]
    have hpne : ∏ j, qFactorial q (e j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hne _
    field_simp
  · rw [if_neg h, mul_zero]
    have : d i = 0 := by
      by_contra h0
      exact h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    simp [this]

variable {q : Kˣ} {C : σ → σ → ℤ} {P : MvPowerSeries σ K}

/-- The ratio `P(q^(2v) x) / P(x)`. -/
def ratio (q : Kˣ) (P : MvPowerSeries σ K) (v : σ → ℤ) : MvPowerSeries σ K :=
  shift q v P * inv1 P

/-- The ratios of a motivic series form a ratio system. -/
theorem IsMotivic.isRatioSystem (h : IsMotivic q C P) : IsRatioSystem q C (ratio q P) where
  constantCoeff v := by
    simp [ratio, inv1, shift, constantCoeff_rescale, h.constantCoeff]
  zero := by rw [ratio, shift_zero, mul_inv1 h.constantCoeff]
  add u w := by
    simp only [ratio, map_mul, shift_shift]
    have : shift q u P * shift q u (inv1 P) = 1 := by
      rw [← map_mul, mul_inv1 h.constantCoeff, map_one]
    linear_combination (-(shift q (u + w) P * inv1 P)) * this
  single i := by
    simp only [ratio]
    linear_combination (-inv1 P) * h.single i + mul_inv1 h.constantCoeff

/-- A ratio system over a field, with the unit vectors determined by the others through integral
equations, has coefficients in `ℤ[q, q⁻¹]`. -/
theorem IsRatioSystem.exists_preimage {R : (σ → ℤ) → MvPowerSeries σ K}
    (h : IsRatioSystem q C R) (hinj : Function.Injective (evalAt q)) :
    ∃ R₀ : (σ → ℤ) → MvPowerSeries σ (LaurentPolynomial ℤ),
      IsRatioSystem qUnit C R₀ ∧ ∀ v, MvPowerSeries.map (evalAt q) (R₀ v) = R v := by
  have hshift : ∀ v F, MvPowerSeries.map (evalAt q) (shift qUnit v F) =
      shift q v (MvPowerSeries.map (evalAt q) (σ := σ) F) := fun v F => by
    rw [map_shift, map_qUnit]
  have hneg : Units.map (evalAt q : LaurentPolynomial ℤ →* K) (-qUnit) = -q :=
    Units.ext (by simp [qUnit_val, evalAt_T])
  have key : ∀ n v, ∃ F, MvPowerSeries.map (evalAt q) F - R v ∈ tail n := by
    intro n
    induction n with
    | zero => exact fun v => ⟨0, mem_tail_zero _⟩
    | succ n ih =>
      refine induction_single ⟨1, by simp [h.zero]⟩ (fun i => ?_) ?_ ?_
      · obtain ⟨F, hF⟩ := ih (C i)
        refine ⟨1 - MvPowerSeries.C (((-qUnit) ^ C i i : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) * X i * F, ?_⟩
        have e : evalAt q (((-qUnit) ^ C i i : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
            (((-q) ^ C i i : Kˣ) : K) :=
          (congrArg Units.val (map_zpow (Units.map (evalAt q : LaurentPolynomial ℤ →* K))
            (-qUnit) (C i i))).trans (by rw [hneg])
        rw [h.single, map_sub, map_one, map_mul, map_mul, map_C, map_X, e,
          show ∀ a x f r : MvPowerSeries σ K, (1 - a * x * f) - (1 - a * x * r) =
            a * (-(x * (f - r))) from fun _ _ _ _ => by ring, add_comm n 1]
        exact Ideal.mul_mem_left _ _ (neg_mem (mul_mem_tail (X_mem_tail i) hF))
      · rintro u w ⟨F, hF⟩ ⟨G, hG⟩
        refine ⟨F * shift qUnit u G, ?_⟩
        rw [h.add, map_mul, hshift, show MvPowerSeries.map (evalAt q) F *
          shift q u (MvPowerSeries.map (evalAt q) G) - R u * shift q u (R w) =
          (MvPowerSeries.map (evalAt q) F - R u) * shift q u (MvPowerSeries.map (evalAt q) G) +
          R u * (shift q u (MvPowerSeries.map (evalAt q) G - R w)) by rw [map_sub]; ring]
        exact add_mem (Ideal.mul_mem_right _ _ hF)
          (Ideal.mul_mem_left _ _ (rescale_mem_tail _ hG))
      · rintro a ⟨F, hF⟩
        have hF1 : MvPowerSeries.constantCoeff F = 1 := by
          have := hF 0 (by simp)
          rw [map_sub, coeff_zero_eq_constantCoeff, constantCoeff_map, h.constantCoeff,
            sub_eq_zero] at this
          exact hinj (this.trans (map_one _).symm)
        set G := shift qUnit (-a) F
        have hG1 : MvPowerSeries.constantCoeff G = 1 := by
          simp [G, shift, constantCoeff_rescale, hF1]
        refine ⟨inv1 G, ?_⟩
        have e1 : R (-a) * shift q (-a) (R a) = 1 := by rw [← h.add, neg_add_cancel, h.zero]
        have e2 : MvPowerSeries.map (evalAt q) G * MvPowerSeries.map (evalAt q) (inv1 G) = 1 := by
          rw [← map_mul, mul_inv1 hG1, map_one]
        have hG : MvPowerSeries.map (evalAt q) G - shift q (-a) (R a) ∈ tail (n + 1) := by
          rw [hshift, ← map_sub]
          exact rescale_mem_tail _ hF
        rw [show MvPowerSeries.map (evalAt q) (inv1 G) - R (-a) =
          -(MvPowerSeries.map (evalAt q) (inv1 G) * R (-a) *
            (MvPowerSeries.map (evalAt q) G - shift q (-a) (R a))) by
          linear_combination (-MvPowerSeries.map (evalAt q) (inv1 G)) * e1 + R (-a) * e2]
        exact neg_mem (Ideal.mul_mem_left _ _ hG)
  have hrange : ∀ v d, ∃ r, evalAt q r = coeff d (R v) := fun v d => by
    obtain ⟨F, hF⟩ := key (d.degree + 1) v
    have := hF d (by omega)
    rw [map_sub, coeff_map, sub_eq_zero] at this
    exact ⟨_, this⟩
  choose R₀ hR₀ using hrange
  let R₁ : (σ → ℤ) → MvPowerSeries σ (LaurentPolynomial ℤ) := fun v => R₀ v
  have hR₁ : ∀ v, MvPowerSeries.map (evalAt q) (R₁ v) = R v := fun v => by
    ext d; rw [coeff_map]; exact hR₀ v d
  have hi : Function.Injective (MvPowerSeries.map (evalAt q) :
      MvPowerSeries σ (LaurentPolynomial ℤ) → MvPowerSeries σ K) := fun F G hFG => by
    ext1 d
    exact hinj (by rw [← coeff_map, ← coeff_map, hFG])
  refine ⟨R₁, ⟨fun v => ?_, hi ?_, fun u w => hi ?_, fun i => hi ?_⟩, hR₁⟩
  · exact hinj (by rw [← constantCoeff_map, hR₁, h.constantCoeff, map_one])
  · rw [hR₁, h.zero, map_one]
  · rw [hR₁, map_mul, hshift, hR₁, hR₁, h.add]
  · rw [hR₁, h.single, map_sub, map_one, map_mul, map_mul, map_C, map_X, hR₁]
    congr 4
    rw [← hneg, ← map_zpow]
    rfl

omit [DecidableEq σ] in
/-- The logarithmic derivative of a ratio, coefficientwise. -/
theorem coeff_logDeriv_ratio (hP : MvPowerSeries.constantCoeff P = 1) (v : σ → ℤ)
    (d : σ →₀ ℕ) : coeff d (logDeriv (ratio q P v)) =
      (((q ^ (2 * pairing v d) : Kˣ) : K) - 1) * coeff d (logDeriv P) := by
  have hi : MvPowerSeries.constantCoeff (inv1 P) = 1 := by simp [inv1]
  have hinv : logDeriv (inv1 P) = -logDeriv P := by
    rw [eq_neg_iff_add_eq_zero, ← logDeriv_mul hi hP, mul_comm, mul_inv1 hP, logDeriv_one]
  have hs : logDeriv (shift q v P) = shift q v (logDeriv P) := logDeriv_rescale _ hP
  rw [ratio, logDeriv_mul (by rw [shift, constantCoeff_rescale, hP]) hi, hinv, hs, map_add,
    map_neg, coeff_shift]
  ring

omit [DecidableEq σ] in
/-- Every nonzero exponent is a multiple of one that pairs to one with an integer vector. -/
theorem exists_primitive {d : σ →₀ ℕ} (hd : d ≠ 0) :
    ∃ (g : ℕ) (d₀ : σ →₀ ℕ) (v : σ → ℤ), g ≠ 0 ∧ d = g • d₀ ∧ pairing v d₀ = 1 := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal
    (Ideal.span (Set.range fun i => (d i : ℤ)))).principal
  have hdvd : ∀ i, a.natAbs ∣ d i := fun i => by
    have : (d i : ℤ) ∈ Ideal.span (Set.range fun i => (d i : ℤ)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [ha, Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    refine ⟨c.natAbs, ?_⟩
    have := congrArg Int.natAbs hc
    simp only [smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [← this, mul_comm]
  have hmem : ((a.natAbs : ℤ)) ∈ Ideal.span (Set.range fun i => (d i : ℤ)) := by
    rw [ha]
    exact Ideal.mem_span_singleton.mpr (Int.dvd_natAbs.mpr dvd_rfl)
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have hg : a.natAbs ≠ 0 := fun h0 => hd (Finsupp.ext fun i => by
    simpa [h0] using hdvd i)
  refine ⟨a.natAbs, d.mapRange (fun n => n / a.natAbs) (Nat.zero_div _), w, hg, ?_, ?_⟩
  · ext i; simp [Nat.mul_div_cancel' (hdvd i)]
  · refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg : ((a.natAbs : ℕ) : ℤ) ≠ 0) ?_
    rw [mul_one]
    conv_rhs => rw [← hw]
    rw [pairing, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapRange_apply, mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i)]

/-- Efimov's integrality theorem: for a motivic series `P`, the Möbius sum of its logarithmic
derivative times `q⁻¹ - q` is the degree times an integer Laurent polynomial in `q`. -/
theorem IsMotivic.exists_laurentPolynomial [CharZero K] (h : IsMotivic q C P)
    (hinj : Function.Injective (evalAt q)) (ψ : ℕ → K →+* K)
    (hψ : ∀ s, s ≠ 0 → ψ s q = (q : K) ^ s) {g : ℕ} (hg : g ≠ 0) {d₀ : σ →₀ ℕ} {v : σ → ℤ}
    (hv : pairing v d₀ = 1) :
    ∃ Ω : LaurentPolynomial ℤ,
      ((q : K)⁻¹ - q) * ∑ s ∈ g.divisors, μ s • ψ s (coeff ((g / s) • d₀) (logDeriv P)) =
        ((g • d₀).degree : K) * evalAt q Ω := by
  obtain ⟨R₀, hR₀, hmap⟩ := h.isRatioSystem.exists_preimage hinj
  set r : ℕ → LaurentPolynomial ℤ := fun m => rho R₀ v (m • d₀) with hr
  have hd₀ : d₀ ≠ 0 := by rintro rfl; simp [pairing] at hv
  have he : d₀.degree ≠ 0 := fun h0 => hd₀ ((Finsupp.degree_eq_zero_iff d₀).mp h0)
  obtain ⟨W, hW⟩ := exists_moebiusSum_eq hg he r (fun p ν m hp hν => by
      have hdiv := prime_pow_dvd_logDeriv hp (hR₀.constantCoeff v) (d := m • d₀)
        (by rwa [map_nsmul, smul_eq_mul])
      rw [map_sub] at hdiv
      convert hdiv using 2
      split_ifs with hpm
      · obtain ⟨c, rfl⟩ := hpm
        rw [mul_smul, coeff_expand_smul, coeff_map, Nat.mul_div_cancel_left _ hp.pos]
      · obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ d₀ i := by
          by_contra hall
          push Not at hall
          have hp1 : (p : ℤ) ∣ pairing v d₀ :=
            dvd_sum fun i _ => dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hall i)) _
          rw [hv] at hp1
          exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hp1))
        rw [coeff_expand_of_not_dvd p hp.ne_zero _ (i := i)]
        simpa [hp.dvd_mul, hpm] using hi)
    (fun x k m hk hx => by
      simp only [hr, mul_smul]
      exact evalAt_rho_nsmul hk hx hR₀ v (m • d₀))
  refine ⟨W, ?_⟩
  have hrho : ∀ m, evalAt q (r m) =
      ((q : K) ^ (2 * m) - 1) * coeff (m • d₀) (logDeriv P) := fun m => by
    rw [hr, ← coeff_map, ← logDeriv_map _ (hR₀.constantCoeff v), hmap,
      coeff_logDeriv_ratio h.constantCoeff, pairing_nsmul, hv, mul_one,
      show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      Units.val_pow_eq_pow_val]
  have hcomm : ∀ s, s ≠ 0 → ∀ a, evalAt q (adams s a) = ψ s (evalAt q a) := fun s hs a => by
    refine DFunLike.congr_fun (f := (evalAt q).comp (adams s)) (g := (ψ s).comp (evalAt q))
      (ringHom_ext_T ?_) a
    simp [evalAt_adams, evalAt_T, hψ s hs]
  have hsum : evalAt q (moebiusSum g r) = ((q : K) ^ (2 * g) - 1) *
      ∑ s ∈ g.divisors, μ s • ψ s (coeff ((g / s) • d₀) (logDeriv P)) := by
    rw [moebiusSum, map_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hsg := Nat.dvd_of_mem_divisors hs
    have hs0 : s ≠ 0 := fun h0 => hg (Nat.eq_zero_of_zero_dvd (h0 ▸ hsg))
    rw [map_zsmul, hcomm s hs0, hrho, map_mul, map_sub, map_pow, hψ s hs0, map_one, ← pow_mul,
      mul_left_comm s 2, Nat.mul_div_cancel' hsg, mul_smul_comm]
  have hT2 : ((q : K) ^ (2 * g) - 1) ≠ 0 := by
    intro h0
    have h2 : evalAt q ((LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ^ g - 1) = 0 := by
      rw [map_sub, map_pow, map_one, evalAt_T]
      simpa [pow_mul, zpow_two, sq] using h0
    have h3 := hinj (h2.trans (map_zero (evalAt q)).symm)
    have h4 := congrArg (evalAt (Units.mk0 (2 : ℚ) two_ne_zero)) h3
    rw [map_sub, map_pow, map_one, evalAt_T, map_zero, sub_eq_zero] at h4
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h4
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2 ^ (2 : ℤ)) hg).ne' h4
  have := congrArg (evalAt q) hW
  simp only [map_mul, map_sub, map_pow, map_natCast, map_one, evalAt_T, hsum] at this
  rw [map_nsmul, smul_eq_mul]
  refine mul_left_cancel₀ hT2 ?_
  simp only [zpow_neg_one, zpow_one, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] at this
  rw [show (q : K) ^ (2 : ℤ) = (q : K) ^ (2 : ℕ) from zpow_natCast _ 2, ← pow_mul] at this
  linear_combination this

end QuiverSeries
