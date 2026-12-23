/-
The ring of convergent series in one variable inside ℂ{x, y}, and Weierstrass polynomials.
-/
import Canon.Lemmas.PlaneCurve.GermAlgebra
import Canon.Lemmas.SkeinStructure.PlaneGerm.Division
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Weierstrass polynomials

The series free of `y` form a discrete valuation ring `ℂ{x}` inside `ℂ{x, y}`.  A series regular
of order `n` in `y` is a unit times a monic polynomial of degree `n` over `ℂ{x}` whose lower
coefficients vanish at the origin, and it leaves a quotient which is finite over `ℂ{x}`.

## Main definitions

* `SkeinStructure.PlaneGerm.xSeries`: the subalgebra `ℂ{x}`.
* `SkeinStructure.PlaneGerm.toSeries`: a polynomial over `ℂ{x}` as a series, the variable `↦ y`.
* `SkeinStructure.PlaneGerm.IsYRegular n g`: `g(0, y)` has order `n`.

## Main results

* `SkeinStructure.PlaneGerm.exists_weierstrass`: the Weierstrass polynomial.
* `SkeinStructure.PlaneGerm.exists_pow_mul_isYRegular`: splitting off the power of `x`.
* `SkeinStructure.PlaneGerm.finite_quotient_of_isYRegular`: finiteness over `ℂ{x}`.
-/

open MvPowerSeries Finset PlaneCurve

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneGerm

/-- The convergent series which do not involve `y`. -/
def xSeries : Subalgebra ℂ convergentSeries where
  carrier := {g | ∀ d, d 1 ≠ 0 → coeff d g.1 = 0}
  mul_mem' {f g} hf hg d hd := by
    classical
    rw [Subalgebra.coe_mul, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, Finsupp.add_apply] at hd
    by_cases h : p.1 1 = 0
    · rw [hg p.2 (by omega), mul_zero]
    · rw [hf p.1 h, zero_mul]
  add_mem' {f g} hf hg d hd := by rw [Subalgebra.coe_add, map_add, hf d hd, hg d hd, add_zero]
  algebraMap_mem' c d hd := by
    classical
    rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply, coeff_C,
      if_neg (fun h => hd (by simp [h]))]

/-- `ℂ{x}` has no zero divisors. -/
instance isDomain_xSeries : IsDomain xSeries :=
  have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  Function.Injective.isDomain
    (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom)
    (Subtype.val_injective.comp Subtype.val_injective)

/-- The variable `x` as an element of `ℂ{x}`. -/
def xVar : xSeries :=
  ⟨PlaneCurve.X 0, fun d hd => by
    classical
    rw [PlaneCurve.X, MvPowerSeries.coeff_X, if_neg]
    rintro rfl
    simp at hd⟩

/-- An exponent free of `y` is a power of `x`. -/
theorem eq_single_zero {d : Fin 2 →₀ ℕ} (h : d 1 = 0) : d = Finsupp.single 0 (d 0) :=
  Finsupp.ext fun i => by fin_cases i <;> simp [h]

/-- An exponent free of `x` is a power of `y`. -/
theorem eq_single_one {d : Fin 2 →₀ ℕ} (h : d 0 = 0) : d = Finsupp.single 1 (d 1) :=
  Finsupp.ext fun i => by fin_cases i <;> simp [h]

/-- A power of a variable as a monomial. -/
theorem coe_X_pow (i : Fin 2) (k : ℕ) :
    ((PlaneCurve.X i ^ k : convergentSeries) : MvPowerSeries (Fin 2) ℂ) =
      monomial (Finsupp.single i k) (1 : ℂ) := by
  rw [SubmonoidClass.coe_pow, PlaneCurve.X, MvPowerSeries.X_pow_eq]

/-- The coefficients from the exponent `k` of `x` on, moved down, form a convergent series. -/
theorem isConvergent_shift (k : ℕ) (g : convergentSeries) :
    IsConvergent (fun d => coeff (d + Finsupp.single 0 k) g.1 : MvPowerSeries (Fin 2) ℂ) := by
  obtain ⟨R, hR, C, hC⟩ := g.2
  refine ⟨R, hR, C / R ^ k, fun d => ?_⟩
  show ‖coeff (d + Finsupp.single 0 k) g.1‖ * R ^ (d 0 + d 1) ≤ _
  rw [le_div_iff₀ (pow_pos hR k), mul_assoc, ← pow_add]
  refine le_of_eq_of_le ?_ (hC (d + Finsupp.single 0 k))
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, Nat.add_right_comm]

/-- A series whose coefficients below `x^k` vanish is `x^k` times the shifted series. -/
theorem eq_pow_mul_shift (k : ℕ) (g : convergentSeries) (h : ∀ d, d 0 < k → coeff d g.1 = 0) :
    g = PlaneCurve.X 0 ^ k * ⟨_, isConvergent_shift k g⟩ := by
  classical
  refine Subtype.ext (MvPowerSeries.ext fun d => ?_)
  rw [Subalgebra.coe_mul, coe_X_pow, coeff_monomial_mul, one_mul]
  by_cases hd : d 0 < k
  · rw [h d hd, if_neg (fun hle => by simpa using (hle 0).trans_lt hd)]
  · rw [if_pos (Finsupp.single_le_iff.2 (not_lt.1 hd))]
    show _ = coeff (d - Finsupp.single 0 k + Finsupp.single 0 k) g.1
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (not_lt.1 hd))]

/-- The part free of `y` of a series is convergent. -/
theorem isConvergent_atYZero (g : convergentSeries) (j : ℕ) :
    IsConvergent
      (fun d => if d 1 = 0 then coeff (d + Finsupp.single 1 j) g.1 else 0 :
        MvPowerSeries (Fin 2) ℂ) := by
  obtain ⟨R, hR, C, hC⟩ := g.2
  have hb := bound_divY j hR hC
  refine ⟨R, hR, C / R ^ j, fun d => ?_⟩
  show ‖if d 1 = 0 then _ else 0‖ * R ^ (d 0 + d 1) ≤ _
  split_ifs
  · exact hb d
  · simpa using (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans (hb 0)

/-- The coefficient of `y^j`, a series in `x`. -/
def yCoeff (g : convergentSeries) (j : ℕ) : xSeries :=
  ⟨⟨_, isConvergent_atYZero g j⟩, fun d hd => by
    show (if d 1 = 0 then _ else 0) = 0
    rw [if_neg hd]⟩

/-- The coefficients of the coefficient of `y^j`. -/
theorem coeff_yCoeff (g : convergentSeries) (j : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (yCoeff g j).1.1 = if d 1 = 0 then coeff (d + Finsupp.single 1 j) g.1 else 0 := rfl

/-- A series in `x` with non-zero constant term is a unit of `ℂ{x}`. -/
theorem isUnit_of_coeff_zero_ne_zero {a : xSeries} (h : coeff 0 a.1.1 ≠ 0) : IsUnit a := by
  classical
  obtain ⟨v, hv⟩ := (isUnit_of_constantCoeff_ne_zero (f := a.1) h).exists_right_inv
  refine IsUnit.of_mul_eq_one (yCoeff v 0) 
    (Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_)))
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coeff_mul]
  by_cases hd : d 1 = 0
  · rw [← show (a.1 * v).1 = (1 : xSeries).1.1 from congrArg Subtype.val hv, Subalgebra.coe_mul,
      coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, Finsupp.add_apply] at hd
    rw [coeff_yCoeff, if_pos (by omega), Finsupp.single_zero, add_zero]
  · rw [(1 : xSeries).2 d hd]
    refine sum_eq_zero fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, Finsupp.add_apply] at hd
    by_cases h1 : p.1 1 = 0
    · rw [coeff_yCoeff, if_neg (by omega), mul_zero]
    · rw [a.2 p.1 h1, zero_mul]

/-- A non-zero series in `x` is a power of `x` times a unit. -/
theorem exists_pow_mul_unit {a : xSeries} (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : xSeriesˣ), a = xVar ^ k * u := by
  classical
  have hex : ∃ i, coeff (Finsupp.single 0 i) a.1.1 ≠ 0 := by
    by_contra h
    push Not at h
    refine ha (Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_)))
    by_cases hd : d 1 = 0
    · rw [eq_single_zero hd, h]
      simp
    · rw [a.2 d hd]
      simp
  set k := Nat.find hex
  have hlow : ∀ d, d 0 < k → coeff d a.1.1 = 0 := fun d hd => by
    by_cases h1 : d 1 = 0
    · rw [eq_single_zero h1]
      exact not_not.1 (Nat.find_min hex hd)
    · exact a.2 d h1
  let b : xSeries := ⟨⟨_, isConvergent_shift k a.1⟩, fun d hd => by
    show coeff (d + Finsupp.single 0 k) a.1.1 = 0
    exact a.2 _ (by simpa using hd)⟩
  have hb : IsUnit b := isUnit_of_coeff_zero_ne_zero (by
    show coeff (0 + Finsupp.single 0 k) a.1.1 ≠ 0
    rw [zero_add]
    exact Nat.find_spec hex)
  exact ⟨k, hb.unit, Subtype.ext (eq_pow_mul_shift k a.1 hlow)⟩

/-- The variable `x` is irreducible in `ℂ{x}`. -/
theorem irreducible_xVar : Irreducible xVar := by
  classical
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have h0 := h.map (constantCoeff.comp
      (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom))
    simp [xVar, PlaneCurve.X] at h0
  · by_contra hne
    push Not at hne
    have ha : coeff 0 a.1.1 = 0 := by
      by_contra h; exact hne.1 (isUnit_of_coeff_zero_ne_zero h)
    have hb : coeff 0 b.1.1 = 0 := by
      by_contra h; exact hne.2 (isUnit_of_coeff_zero_ne_zero h)
    have h1 : coeff (Finsupp.single (0 : Fin 2) 1) (a.1.1 * b.1.1) = 1 := by
      rw [← show (xVar).1.1 = a.1.1 * b.1.1 from congrArg (fun t : xSeries => t.1.1) hab]
      simp [xVar, PlaneCurve.X]
    rw [coeff_mul, sum_eq_zero] at h1
    · exact zero_ne_one h1
    · intro p hp
      have hp' := mem_antidiagonal.1 hp
      have e0 : p.1 0 + p.2 0 = 1 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) hp'
      have e1 : p.1 1 + p.2 1 = 0 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) hp'
      rcases Nat.eq_zero_or_pos (p.1 0) with h0 | h0
      · rw [show p.1 = 0 from Finsupp.ext fun i => by fin_cases i <;> simp <;> omega, ha, zero_mul]
      · rw [show p.2 = 0 from Finsupp.ext fun i => by fin_cases i <;> simp <;> omega, hb, mul_zero]

/-- `ℂ{x}` is a discrete valuation ring. -/
instance isDiscreteValuationRing_xSeries : IsDiscreteValuationRing xSeries :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨xVar, irreducible_xVar, fun {a} ha => by
      obtain ⟨k, u, h⟩ := exists_pow_mul_unit ha
      exact ⟨k, u, h.symm⟩⟩

/-- A polynomial over `ℂ{x}` as a series, the variable going to `y`. -/
def toSeries : Polynomial xSeries →ₐ[xSeries] convergentSeries :=
  Polynomial.aeval (PlaneCurve.X 1)

/-- The coefficients of the series of a polynomial. -/
theorem coeff_toSeries (p : Polynomial xSeries) (d : Fin 2 →₀ ℕ) :
    coeff d (toSeries p).1 = coeff (Finsupp.single 0 (d 0)) (p.coeff (d 1)).1.1 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, map_add, hp, hq, Polynomial.coeff_add, Subalgebra.coe_add,
      Subalgebra.coe_add, map_add]
  | monomial j a =>
    rw [toSeries, Polynomial.aeval_monomial, Subalgebra.coe_mul, coe_X_pow, mul_comm,
      coeff_monomial_mul, one_mul, Polynomial.coeff_monomial]
    by_cases hj : j = d 1
    · subst hj
      rw [if_pos rfl, if_pos (Finsupp.single_le_iff.2 le_rfl),
        show d - Finsupp.single 1 (d 1) = Finsupp.single 0 (d 0) from
          Finsupp.ext fun i => by fin_cases i <;> simp]
      rfl
    · rw [if_neg hj]
      simp only [ZeroMemClass.coe_zero, map_zero]
      split_ifs with hle
      · refine a.2 _ ?_
        have := Finsupp.single_le_iff.1 hle
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · rfl

/-- A series of degree less than `n` in `y` is the series of a polynomial of degree less than
`n`. -/
theorem exists_toSeries_eq {n : ℕ} {t : convergentSeries} (ht : ∀ d, n ≤ d 1 → coeff d t.1 = 0) :
    ∃ p : Polynomial xSeries, toSeries p = t ∧ p.degree < n := by
  classical
  refine ⟨∑ j ∈ range n, Polynomial.monomial j (yCoeff t j),
    Subtype.ext (MvPowerSeries.ext fun d => ?_), ?_⟩
  · rw [coeff_toSeries, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [sum_ite_eq']
    split_ifs with h
    · rw [coeff_yCoeff, if_pos (by simp)]
      congr 2
      exact Finsupp.ext fun i => by fin_cases i <;> simp
    · rw [ht d (by simpa using h)]
      simp
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
    exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 hj))

/-- `g(0, y)` has order `n`. -/
def IsYRegular (n : ℕ) (g : convergentSeries) : Prop :=
  (∀ j < n, coeff (Finsupp.single (1 : Fin 2) j) g.1 = 0) ∧
    coeff (Finsupp.single (1 : Fin 2) n) g.1 ≠ 0

/-- A non-zero series is a power of `x` times a series which is regular in `y`. -/
theorem exists_pow_mul_isYRegular {f : convergentSeries} (hf : f ≠ 0) :
    ∃ (k n : ℕ) (g : convergentSeries), IsYRegular n g ∧ f = PlaneCurve.X 0 ^ k * g := by
  classical
  have hex : ∃ k, ∃ j, coeff (Finsupp.single 0 k + Finsupp.single 1 j) f.1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hf (Subtype.ext (MvPowerSeries.ext fun d => ?_))
    rw [show d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) from
      Finsupp.ext fun i => by fin_cases i <;> simp, h]
    simp
  set k := Nat.find hex
  have hj : ∃ j, coeff (Finsupp.single 0 k + Finsupp.single 1 j) f.1 ≠ 0 := Nat.find_spec hex
  have hlow : ∀ d, d 0 < k → coeff d f.1 = 0 := fun d hd => by
    by_contra h
    refine Nat.find_min hex hd ⟨d 1, ?_⟩
    rwa [show Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d from
      Finsupp.ext fun i => by fin_cases i <;> simp]
  refine ⟨k, Nat.find hj, ⟨_, isConvergent_shift k f⟩, ⟨fun j h => ?_, ?_⟩,
    eq_pow_mul_shift k f hlow⟩
  · show coeff (Finsupp.single 1 j + Finsupp.single 0 k) f.1 = 0
    rw [add_comm]
    exact not_not.1 (Nat.find_min hj h)
  · show coeff (Finsupp.single 1 (Nat.find hj) + Finsupp.single 0 k) f.1 ≠ 0
    rw [add_comm]
    exact Nat.find_spec hj

/-- **The Weierstrass polynomial.**  A series regular of order `n` in `y` is a unit times a monic
polynomial of degree `n` over `ℂ{x}` whose lower coefficients vanish at the origin. -/
theorem exists_weierstrass {n : ℕ} {g : convergentSeries} (hg : IsYRegular n g) :
    ∃ W : Polynomial xSeries, W.Monic ∧ W.natDegree = n ∧
      (∀ j < n, coeff 0 (W.coeff j).1.1 = 0) ∧ Associated g (toSeries W) := by
  classical
  obtain ⟨q, t, hqt, ht⟩ := exists_division n hg.1 hg.2 (PlaneCurve.X 1 ^ n)
  obtain ⟨r, hr, hrdeg⟩ := exists_toSeries_eq ht
  have hprod : ∀ j ≤ n, coeff (Finsupp.single (1 : Fin 2) j) (q.1 * g.1) =
      if j = n then coeff 0 q.1 * coeff (Finsupp.single (1 : Fin 2) n) g.1 else 0 := by
    intro j hj
    rw [coeff_mul]
    have hmem : ∀ p ∈ antidiagonal (Finsupp.single (1 : Fin 2) j),
        p.2 = Finsupp.single 1 (p.2 1) ∧ p.2 1 ≤ j := fun p hp => by
      have h := mem_antidiagonal.1 hp
      have e0 : p.1 0 + p.2 0 = 0 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      have e1 : p.1 1 + p.2 1 = j := by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      exact ⟨eq_single_one (by omega), by omega⟩
    split_ifs with h
    · subst h
      refine (sum_eq_single ((0 : Fin 2 →₀ ℕ), Finsupp.single (1 : Fin 2) j) (fun p hp hne => ?_)
        (by simp))
      obtain ⟨he, hle⟩ := hmem p hp
      rw [he, hg.1 (p.2 1) ?_, mul_zero]
      refine lt_of_le_of_ne hle fun heq => hne ?_
      have h := mem_antidiagonal.1 hp
      rw [he, heq] at h
      exact Prod.ext (add_eq_right.1 h) (by rw [he, heq])
    · refine sum_eq_zero fun p hp => ?_
      obtain ⟨he, hle⟩ := hmem p hp
      rw [he, hg.1 (p.2 1) (by omega), mul_zero]
  have ht' : ∀ j < n, coeff (Finsupp.single (1 : Fin 2) j) t.1 = 0 := fun j hj => by
    have h := congrArg (coeff (Finsupp.single (1 : Fin 2) j)) (congrArg Subtype.val hqt)
    rw [coe_X_pow, coeff_monomial, if_neg (fun h => hj.ne (Finsupp.single_injective _ h)),
      Subalgebra.coe_add, map_add, Subalgebra.coe_mul, hprod j hj.le, if_neg hj.ne, zero_add] at h
    exact h.symm
  have hq : IsUnit q := isUnit_of_constantCoeff_ne_zero (fun h0 => by
    have h := congrArg (coeff (Finsupp.single (1 : Fin 2) n)) (congrArg Subtype.val hqt)
    rw [coe_X_pow, coeff_monomial, if_pos rfl, Subalgebra.coe_add, map_add, Subalgebra.coe_mul,
      hprod n le_rfl, if_pos rfl, ht _ (by simp)] at h
    rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, add_zero] at h
    exact one_ne_zero h)
  refine ⟨Polynomial.X ^ n - r, Polynomial.monic_X_pow_sub hrdeg, ?_, fun j hj => ?_,
    hq.unit, ?_⟩
  · refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hj.ne, zero_sub]
    simp only [NegMemClass.coe_neg, map_neg, neg_eq_zero]
    have h := coeff_toSeries r (Finsupp.single 1 j)
    rw [hr, ht' j hj] at h
    simpa using h.symm
  · rw [map_sub, map_pow, hr, IsUnit.unit_spec]
    show g * q = Polynomial.aeval _ Polynomial.X ^ n - t
    rw [Polynomial.aeval_X, hqt]
    ring

/-- Modulo a series regular of order `n` in `y`, every series is a polynomial of degree less than
`n` over `ℂ{x}`. -/
theorem exists_toSeries_add_mul {n : ℕ} {g : convergentSeries} (hg : IsYRegular n g)
    (h : convergentSeries) :
    ∃ (p : Polynomial xSeries) (q : convergentSeries), p.degree < n ∧ h = toSeries p + q * g := by
  obtain ⟨q, t, rfl, ht⟩ := exists_division n hg.1 hg.2 h
  obtain ⟨p, rfl, hp⟩ := exists_toSeries_eq ht
  exact ⟨p, q, hp, add_comm _ _⟩

/-- A quotient by an ideal which contains a series regular in `y` is finite over `ℂ{x}`. -/
theorem finite_quotient_of_isYRegular {n : ℕ} {g : convergentSeries} (hg : IsYRegular n g)
    {I : Ideal convergentSeries} (hgI : g ∈ I) :
    Module.Finite xSeries (convergentSeries ⧸ I) := by
  classical
  refine ⟨⟨(range n).image fun j => Ideal.Quotient.mkₐ xSeries I (PlaneCurve.X 1 ^ j), ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective xSeries I z
  obtain ⟨p, q, hp, rfl⟩ := exists_toSeries_add_mul hg h
  have hq : Ideal.Quotient.mkₐ xSeries I (q * g) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_left q hgI)
  rw [map_add, hq, add_zero, p.as_sum_support, map_sum, map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [toSeries, Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 (mem_image.2 ⟨j, ?_, rfl⟩)))
  exact mem_range.2 (WithBot.coe_lt_coe.1
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.1 hj)).trans_lt hp))

end SkeinStructure.PlaneGerm
