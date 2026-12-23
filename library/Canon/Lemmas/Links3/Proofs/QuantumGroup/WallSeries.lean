import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationAxis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportStep
import Canon.Published3.Cluster.QuantumDilogarithm

/-!
# The series of a wall is the quantum dilogarithm

The series that the proofs attach to the wall of a mutation live on the axis of the mutated index,
and there they are the quantum dilogarithm.  The polynomials that the wall multiplies by are finite
`q`-Pochhammer symbols, with coefficients the Gaussian binomial coefficients.
-/

noncomputable section

open Canon.QuantumSeed Canon Finset PowerSeries

namespace Published3.Links.WallSeries

section Coefficients

variable {k : Type*} [CommRing k] (v : kˣ) (d : ℤ)

/-- **The coefficients of a wall are Gaussian binomial coefficients**, up to a power of the
variable. -/
theorem wallCoeff_eq_qBinomial (j t : ℕ) :
    wallCoeff v d j t = ((v ^ (d * j * t) : kˣ) : k) * QuantumGroup.qBinomial (v ^ d) j t := by
  induction j generalizing t with
  | zero => cases t <;> simp [wallCoeff, QuantumGroup.qBinomial]
  | succ j ih =>
    cases t with
    | zero => simp [wallCoeff_zero, QuantumGroup.qBinomial]
    | succ t =>
      have h₁ : v ^ (2 * d * (t + 1)) * v ^ (d * j * (t + 1 : ℕ)) =
          v ^ (d * (j + 1 : ℕ) * (t + 1 : ℕ)) * (v ^ d) ^ ((t : ℤ) + 1) := by
        rw [← zpow_mul, ← zpow_add, ← zpow_add]
        congr 1
        push_cast
        ring
      have h₂ : v ^ (d * (2 * t + 1)) * v ^ (d * j * t) =
          v ^ (d * (j + 1 : ℕ) * (t + 1 : ℕ)) * (v ^ d) ^ (-((j : ℤ) - t)) := by
        rw [← zpow_mul, ← zpow_add, ← zpow_add]
        congr 1
        push_cast
        ring
      have h₁' := congrArg Units.val h₁
      have h₂' := congrArg Units.val h₂
      rw [Units.val_mul, Units.val_mul] at h₁' h₂'
      rw [wallCoeff, ih, ih, QuantumGroup.qBinomial_succ_succ']
      linear_combination QuantumGroup.qBinomial (v ^ d) j (t + 1) * h₁' +
        QuantumGroup.qBinomial (v ^ d) j t * h₂'

/-- The coefficients of a wall are those of a `q`-Pochhammer symbol. -/
theorem mk_wallCoeff (j : ℕ) : PowerSeries.mk (wallCoeff v d j) = Ring.qPochhammer
    (-(PowerSeries.C ((v ^ d : kˣ) : k) * X)) (PowerSeries.C ((v ^ (2 * d) : kˣ) : k)) j := by
  induction j with
  | zero =>
    ext t
    simp [wallCoeff, Ring.qPochhammer, PowerSeries.coeff_one]
  | succ j ih =>
    have hr : Ring.qPochhammer (-(PowerSeries.C ((v ^ d : kˣ) : k) * X))
        (PowerSeries.C ((v ^ (2 * d) : kˣ) : k)) (j + 1) =
          rescale ((v ^ (2 * d) : kˣ) : k) (PowerSeries.mk (wallCoeff v d j)) *
            (1 + PowerSeries.C ((v ^ d : kˣ) : k) * X) := by
      have hC : ∀ a b : k, rescale a (PowerSeries.C b) = PowerSeries.C b := fun a b => by
        ext l
        rw [coeff_rescale, PowerSeries.coeff_C]
        split_ifs with h <;> simp [h]
      rw [ih, Ring.qPochhammer, prod_range_succ', Ring.qPochhammer, map_prod]
      refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (by ring)
      rw [map_sub, map_one, map_mul, map_neg, map_mul, map_pow, hC, hC, rescale_X]
      ring
    rw [hr, mul_add, mul_one, mul_left_comm]
    ext t
    cases t with
    | zero =>
      rw [map_add, PowerSeries.coeff_C_mul, coeff_zero_mul_X, coeff_rescale, coeff_mk, coeff_mk,
        wallCoeff]
      simp
    | succ t =>
      rw [map_add, PowerSeries.coeff_C_mul, coeff_succ_mul_X, coeff_rescale, coeff_rescale,
        coeff_mk, coeff_mk, coeff_mk, wallCoeff]
      have h₁ : v ^ (2 * d * (t + 1)) = (v ^ (2 * d)) ^ (t + 1) := by
        rw [← zpow_natCast, ← zpow_mul]
        push_cast
        rfl
      have h₂ : v ^ (d * (2 * t + 1)) = v ^ d * (v ^ (2 * d)) ^ t := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1
        ring
      rw [h₁, h₂, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_assoc]

end Coefficients

/-- **The polynomial of a conjugation by a wall is a `q`-Pochhammer symbol.** -/
theorem wallPolynomial_eq_qPochhammer (u : (RatFunc ℚ)ˣ) (s : ℕ) :
    wallPolynomial u s = Ring.qPochhammer
      (-(Polynomial.C ((u ^ (1 - s : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * Polynomial.X))
      (Polynomial.C ((u ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)) s := by
  refine prod_congr rfl fun i _ => ?_
  rw [neg_mul, sub_neg_eq_add, mul_right_comm, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← pow_mul, ← zpow_natCast, ← zpow_add]
  congr 5
  push_cast
  ring

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex) (i : ex)

/-- The pairing of a degree with a basis vector. -/
theorem seriesPairing_basis (n : ex →₀ ℕ) (j : ex) :
    seriesPairing S.B S.Λ n (Pi.single (j : ι) 1) = n j * S.compatDiag j := by
  induction n using Finsupp.induction with
  | zero => simp
  | single_add a l n _ _ ih =>
    rw [seriesPairing_add, seriesPairing_single, seriesPairing_seed, ih]
    rcases eq_or_ne a j with rfl | h
    · simp
      ring
    · simp [h, Subtype.coe_injective.ne h]

/-- **The series of a wall are the quantum dilogarithms along the axis of the mutated index.** -/
theorem isWallSeries_iff (E : (ex →₀ ℕ) → RatFunc ℚ) :
    S.IsWallSeries i E ↔ (∀ n, E n ≠ 0 → n = Finsupp.single i (n i)) ∧
      IsQuantumDilogarithm ((qUnit ^ S.compatDiag i : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        (axisSeries i E) := by
  classical
  set c : RatFunc ℚ := ((qUnit ^ S.compatDiag i : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hc
  have hp : ∀ (l : ℕ) (x : ι → ℤ), seriesPairing S.B S.Λ (Finsupp.single i l) x =
      l * (x i * S.compatDiag i) := fun l x => by rw [seriesPairing_single, seriesPairing_seed]
  have htwist : ∀ x : ι → ℤ, x i = -1 → axisSeries i (seriesTwist S.B S.Λ x E) =
      rescale (c ^ 2) (axisSeries i E) := fun x hx => by
    ext l
    rw [coeff_rescale, coeff_axisSeries, coeff_axisSeries, seriesTwist, hp, hx, hc,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul]
    congr 3
    push_cast
    ring
  have hfactor : axisSeries i (seriesMonomial 0 + c • seriesMonomial (Finsupp.single i 1)) =
      1 + PowerSeries.C c * X := by
    ext l
    rw [coeff_axisSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_X]
    simp [seriesMonomial, Pi.single_apply, Finsupp.single_eq_zero,
      (Finsupp.single_injective i).eq_iff]
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      have e := congrFun (h.twist_eq_self (Pi.single (j : ι) 1)
        (Pi.single_eq_of_ne (Subtype.coe_injective.ne hj.symm) 1)) n
      rw [seriesTwist, seriesPairing_basis] at e
      have e' : qUnit ^ (-2 * (n j * S.compatDiag j)) = 1 :=
        Units.ext (mul_right_cancel₀ hn (e.trans (one_mul _).symm))
      rw [Finsupp.single_eq_of_ne hj]
      by_contra h0
      exact qUnit_zpow_ne_one (by simp [h0, (S.compatDiag_pos j).ne']) e'
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero, h.apply_zero]
    · have hx := S.exchangeNeg_apply_self i
      rw [← htwist _ hx, h.twist_eq_mul _ hx, axisSeries_mul S.B S.Λ i S.Λ_skew, hfactor]
  · rintro ⟨hE, h0, h1⟩
    refine ⟨?_, fun x hx => funext fun n => ?_, fun x hx => funext fun n => ?_⟩
    · rwa [← coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero] at h0
    · rw [seriesTwist]
      by_cases hn : E n = 0
      · rw [hn, mul_zero]
      · rw [hE n hn, hp, hx]
        simp
    · by_cases hn : n = Finsupp.single i (n i)
      · have e := congrArg (coeff (n i)) ((htwist x hx).trans (h1.trans
          ((congrArg (· * axisSeries i E) hfactor.symm).trans
            (axisSeries_mul S.B S.Λ i S.Λ_skew _ E).symm)))
        rwa [coeff_axisSeries, coeff_axisSeries, ← hn] at e
      · have hEn : E n = 0 := by_contra fun h' => hn (hE n h')
        rw [seriesTwist, hEn, mul_zero, seriesMul]
        refine (sum_eq_zero fun p hp' => by_contra fun hne => hn ?_).symm
        replace hp' : p.1 + p.2 = n := (@mem_antidiagonal _ _ (_) _ _).1 hp'
        have h2 := hE p.2 (right_ne_zero_of_mul hne)
        have h1 : p.1 = Finsupp.single i (p.1 i) := by
          by_contra h'
          refine right_ne_zero_of_mul (left_ne_zero_of_mul hne) ?_
          have ha : p.1 ≠ 0 := fun e => h' (by simp [e])
          have hb : p.1 ≠ Finsupp.single i 1 := fun e => h' (by simp [e])
          simp [seriesMonomial, ha, hb]
        rw [← hp', h1, h2]
        simp

/-- **The polynomials of a wall are `q`-Pochhammer symbols along the axis of the mutated index.** -/
theorem axisSeries_wallPoly (j : ℕ) :
    (∀ n, S.wallPoly i j n ≠ 0 → n = Finsupp.single i (n i)) ∧
      axisSeries i (S.wallPoly i j) = Ring.qPochhammer
        (-(PowerSeries.C ((qUnit ^ S.compatDiag i : (RatFunc ℚ)ˣ) : RatFunc ℚ) * X))
        (PowerSeries.C ((qUnit ^ (2 * S.compatDiag i) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) j := by
  have key : ∀ n, S.wallPoly i j n = ∑ r ∈ range (j + 1),
      wallCoeff qUnit (S.compatDiag i) j r * if n = Finsupp.single i r then 1 else 0 := fun n => by
    simp [wallPoly, seriesMonomial, Pi.single_apply]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [key] at hn
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero hn
    have e : n = Finsupp.single i r := by_contra fun h => hr (by rw [if_neg h, mul_zero])
    rw [e]
    simp
  · rw [← mk_wallCoeff]
    ext l
    rw [coeff_axisSeries, key, coeff_mk]
    simp only [(Finsupp.single_injective i).eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_range]
    split_ifs with h
    · rfl
    · exact (wallCoeff_eq_zero _ _ (by omega)).symm

end Published3.Links.WallSeries
