/-
The Milnor number of a reduced plane curve germ is finite.
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The Milnor number of a reduced germ is finite

Let `f ∈ ℂ{x, y}` be squarefree with `f(0) = 0`, write `f = x^k g` with `g` regular in `y`, and
let `P` be a prime ideal containing both derivatives of `f`.  If `x ∉ P` the quotient by `P` is a
domain finite over `ℂ{x}`, on which the derivation `V_y ∂_x - V_x ∂_y`, `V` the minimal polynomial
of `y`, is defined and kills the class of `f`; so that class is a constant, hence zero, and `P`
contains `g` and its derivative, hence, as the Weierstrass polynomial is squarefree, a power of
`x`.  So `P` contains `x` and then `y`.

## Main results

* `SkeinStructure.PlaneGerm.exists_ne_zero_mem_span_partialDeriv`: a squarefree series regular in
  `y` and its derivative in `y` span an ideal which meets `ℂ{x}`.
* `SkeinStructure.PlaneGerm.finite_milnor`: the Milnor algebra is finite-dimensional.
-/

open MvPowerSeries Finset PlaneCurve
open Polynomial (aeval)

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneGerm

/-- `ℂ{x}` has characteristic zero. -/
instance charZero_xSeries : CharZero xSeries :=
  charZero_of_injective_algebraMap (R := ℂ) (RingHom.injective _)

/-- A partial derivative of a sum. -/
theorem partialDeriv_add (i : Fin 2) (f g : convergentSeries) :
    partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g :=
  Subtype.ext (map_add (MvPowerSeries.pderiv ℂ i) f.1 g.1)

/-- The Leibniz rule. -/
theorem partialDeriv_mul (i : Fin 2) (f g : convergentSeries) :
    partialDeriv i (f * g) = f * partialDeriv i g + g * partialDeriv i f :=
  Subtype.ext ((MvPowerSeries.pderiv ℂ i).leibniz f.1 g.1)

/-- The derivative of a power. -/
theorem partialDeriv_pow (i : Fin 2) (f : convergentSeries) (j : ℕ) :
    partialDeriv i (f ^ j) = j * f ^ (j - 1) * partialDeriv i f :=
  Subtype.ext (((MvPowerSeries.pderiv ℂ i).leibniz_pow f.1 j).trans (by
    simp [nsmul_eq_mul, smul_eq_mul, partialDeriv, mul_assoc]))

/-- The derivative in `y` of a series in `x` vanishes. -/
theorem partialDeriv_one_coe (a : xSeries) : partialDeriv 1 a.1 = 0 :=
  Subtype.ext (MvPowerSeries.ext fun d => by
    show coeff d (MvPowerSeries.pderiv ℂ 1 a.1.1) = _
    rw [MvPowerSeries.coeff_pderiv, a.2 _ (by simp), zero_mul]
    simp)

/-- The derivative of a series in `x`. -/
def xDeriv (a : xSeries) : xSeries :=
  ⟨partialDeriv 0 a.1, fun d hd => by
    show coeff d (MvPowerSeries.pderiv ℂ 0 a.1.1) = 0
    rw [MvPowerSeries.coeff_pderiv, a.2 _ (by simpa using hd), zero_mul]⟩

/-- The derivative of a constant vanishes. -/
theorem xDeriv_one : xDeriv 1 = 0 :=
  Subtype.ext (Subtype.ext MvPowerSeries.pderiv_one)

/-- A series in `x` with zero derivative is a constant. -/
theorem eq_algebraMap_of_xDeriv_eq_zero {a : xSeries} (h : xDeriv a = 0) :
    ∃ c : ℂ, a = algebraMap ℂ xSeries c := by
  classical
  refine ⟨coeff 0 a.1.1, Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_))⟩
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.coeff_C]
  split_ifs with hd
  · rw [hd]
    rfl
  · by_cases h1 : d 1 = 0
    · obtain ⟨k, hk⟩ : ∃ k, d 0 = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
        hd (Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1])
      have h2 : coeff (Finsupp.single 0 k) (MvPowerSeries.pderiv ℂ 0 a.1.1) = 0 :=
        congrArg (fun t : xSeries => coeff (Finsupp.single 0 k) t.1.1) h |>.trans (by simp)
      rw [MvPowerSeries.coeff_pderiv, ← Finsupp.single_add, ← hk, ← eq_single_zero h1] at h2
      exact (mul_eq_zero.1 h2).resolve_right (by
        simpa using (Nat.cast_add_one_ne_zero k : (k : ℂ) + 1 ≠ 0))
    · exact a.2 d h1

/-- The polynomial with the derivatives of the coefficients below the degree. -/
def coeffDeriv (m : Polynomial xSeries) : Polynomial xSeries :=
  ∑ j ∈ range m.natDegree, Polynomial.monomial j (xDeriv (m.coeff j))

/-- The derivatives of the coefficients. -/
theorem coeff_coeffDeriv (m : Polynomial xSeries) {j : ℕ} (hj : j < m.natDegree) :
    (coeffDeriv m).coeff j = xDeriv (m.coeff j) := by
  simp [coeffDeriv, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj]

/-- The derivative in `y` of a value of a polynomial over `ℂ{x}`. -/
theorem partialDeriv_one_aeval (g : convergentSeries) (m : Polynomial xSeries) :
    partialDeriv 1 (aeval g m) = aeval g (Polynomial.derivative m) * partialDeriv 1 g := by
  induction m using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, partialDeriv_add, hp, hq, add_mul]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      partialDeriv_mul, partialDeriv_pow, map_mul, map_natCast,
      show algebraMap xSeries convergentSeries a = a.1 from rfl, partialDeriv_one_coe]
    ring

/-- The derivative in `x` of a value of a monic polynomial over `ℂ{x}`. -/
theorem partialDeriv_zero_aeval (g : convergentSeries) {m : Polynomial xSeries} (hm : m.Monic) :
    partialDeriv 0 (aeval g m) =
      aeval g (coeffDeriv m) + aeval g (Polynomial.derivative m) * partialDeriv 0 g := by
  have key : ∀ j a, partialDeriv 0 (aeval g (Polynomial.monomial j a)) =
      aeval g (Polynomial.monomial j (xDeriv a)) +
        aeval g (Polynomial.derivative (Polynomial.monomial j a)) * partialDeriv 0 g := by
    intro j a
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, map_mul, map_natCast]
    rw [partialDeriv_mul, partialDeriv_pow,
      show algebraMap xSeries convergentSeries (xDeriv a) = partialDeriv 0 a.1 from rfl,
      show algebraMap xSeries convergentSeries a = a.1 from rfl]
    ring
  have hsum : ∀ S : Finset ℕ, 
      partialDeriv 0 (aeval g (∑ j ∈ S, Polynomial.monomial j (m.coeff j))) =
      aeval g (∑ j ∈ S, Polynomial.monomial j (xDeriv (m.coeff j))) +
        aeval g (Polynomial.derivative (∑ j ∈ S, Polynomial.monomial j (m.coeff j))) *
          partialDeriv 0 g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty, map_zero, zero_mul, add_zero]
      exact Subtype.ext (map_zero (MvPowerSeries.pderiv ℂ 0))
    | insert j S hj ih =>
      simp only [sum_insert hj, map_add, partialDeriv_add, key, ih]
      ring
  have h := hsum (range (m.natDegree + 1))
  rw [← m.as_sum_range, sum_range_succ, Polynomial.coeff_natDegree, hm.leadingCoeff, xDeriv_one,
    map_zero, add_zero] at h
  exact h

/-- The derivative in `y` lowers the order in `y` by one. -/
theorem isYRegular_partialDeriv {n : ℕ} {g : convergentSeries} (hg : IsYRegular (n + 1) g) :
    IsYRegular n (partialDeriv 1 g) := by
  have hc : ∀ j, coeff (Finsupp.single (1 : Fin 2) j) (partialDeriv 1 g).1 =
      coeff (Finsupp.single (1 : Fin 2) (j + 1)) g.1 * (j + 1) := fun j => by
    show coeff _ (MvPowerSeries.pderiv ℂ 1 g.1) = _
    rw [MvPowerSeries.coeff_pderiv, ← Finsupp.single_add]
    simp
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hc, hg.1 _ (by omega), zero_mul]
  · rw [hc]
    exact mul_ne_zero hg.2 (Nat.cast_add_one_ne_zero n)

/-- A prime ideal which contains `x` and a series regular in `y` contains `(x, y)`. -/
theorem origin_le_of_X_zero_mem {P : Ideal convergentSeries} (hP : P.IsPrime) {n : ℕ}
    {g : convergentSeries} (hg : IsYRegular n g) (hgP : g ∈ P) (hx : PlaneCurve.X 0 ∈ P) :
    origin ≤ P := by
  obtain ⟨W, hW, hdeg, hlow, u, hu⟩ := exists_weierstrass hg
  have hWP : aeval (PlaneCurve.X 1) W ∈ P := by
    have h := P.mul_mem_right (u : convergentSeries) hgP
    rwa [hu] at h
  rw [Polynomial.aeval_eq_sum_range, hdeg, sum_range_succ, ← hdeg, Polynomial.coeff_natDegree,
    hW.leadingCoeff, one_smul, hdeg] at hWP
  have hsum : ∑ j ∈ range n, W.coeff j • (PlaneCurve.X 1 : convergentSeries) ^ j ∈ P := by
    refine P.sum_mem fun j hj => ?_
    obtain ⟨k, v, hk⟩ : ∃ (k : ℕ) (v : xSeries), W.coeff j = xVar ^ (k + 1) * v := by
      rcases eq_or_ne (W.coeff j) 0 with h0 | h0
      · exact ⟨0, 0, by rw [h0, mul_zero]⟩
      · obtain ⟨k, v, hk⟩ := exists_pow_mul_unit h0
        rcases k with _ | k
        · refine absurd (hlow j (mem_range.1 hj)) ?_
          rw [hk, pow_zero, one_mul]
          exact fun h => (v.isUnit.map (MvPowerSeries.constantCoeff.comp
            (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom))).ne_zero h
        · exact ⟨k, v, hk⟩
    show (W.coeff j).1 * _ ∈ P
    refine P.mul_mem_right _ ?_
    rw [hk]
    exact P.mul_mem_right _ (Ideal.pow_mem_of_mem P hx _ (Nat.succ_pos k))
  have hy : (PlaneCurve.X 1 : convergentSeries) ^ n ∈ P := (P.add_mem_iff_right hsum).1 hWP
  refine Ideal.span_le.2 fun z hz => ?_
  rcases hz with rfl | hz
  · exact hx
  · rw [Set.mem_singleton_iff.1 hz]
    exact hP.mem_of_pow_mem n hy

/-- The Weierstrass polynomial of a squarefree series is squarefree over the fractions. -/
theorem squarefree_map_weierstrass {n : ℕ} {g : convergentSeries} (hsq : Squarefree g)
    {W : Polynomial xSeries} (hW : W.Monic) (hdeg : W.natDegree = n)
    (hlow : ∀ j < n, coeff 0 (W.coeff j).1.1 = 0) (hass : Associated g (toSeries W)) :
    Squarefree (W.map (algebraMap xSeries (FractionRing xSeries))) := by
  classical
  obtain ⟨u, hu⟩ := hass
  let ε : xSeries →+* ℂ := MvPowerSeries.constantCoeff.comp
    (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom)
  let K := FractionRing xSeries
  have hred : W.map ε = Polynomial.X ^ n := by
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy j n with h | h | h
    · rw [if_neg h.ne]
      exact hlow j h
    · subst h
      rw [if_pos rfl, ← hdeg, Polynomial.coeff_natDegree, hW.leadingCoeff, map_one]
    · rw [if_neg h.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ h), map_zero]
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero ((hW.map _).ne_zero)]
  intro Q hQ hdvd
  obtain ⟨Q', hQ'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hW
    ((dvd_mul_right Q Q).trans hdvd)
  set Q₁ := Q * Polynomial.C Q.leadingCoeff⁻¹ with hQ₁
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ.ne_zero
  have hmap : Q'.map (algebraMap xSeries K) = Q₁ := by
    exact ((congrArg (· * Polynomial.C Q.leadingCoeff⁻¹) hQ'.symm).trans (by
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, mul_one])).symm
  have hmon : Q'.Monic := by
    refine Polynomial.monic_of_injective (IsFractionRing.injective xSeries K) ?_
    rw [hmap]
    exact Polynomial.monic_mul_leadingCoeff_inv hQ.ne_zero
  have hass : Associated (Q₁ * Q₁) (Q * Q) :=
    Associated.mul_mul (associated_mul_unit_left Q _
      (Polynomial.isUnit_C.2 (inv_ne_zero hlc).isUnit))
      (associated_mul_unit_left Q _ (Polynomial.isUnit_C.2 (inv_ne_zero hlc).isUnit))
  have hd' : Q' * Q' ∣ W := by
    rw [← Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map (K := K) hW (hmon.mul hmon),
      Polynomial.map_mul, hmap]
    exact hass.dvd.trans hdvd
  have hunit : IsUnit (toSeries Q') := hsq _ (by
    have h := (map_mul toSeries Q' Q') ▸ map_dvd toSeries hd'
    exact h.trans (Associated.dvd ⟨u⁻¹, by rw [← hu, Units.mul_inv_cancel_right]⟩))
  have hdQ : Q'.natDegree ≠ 0 := by
    intro h0
    have h1 := Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective xSeries K) Q'
    rw [hmap, h0, hQ₁, Polynomial.natDegree_mul_C (inv_ne_zero hlc)] at h1
    exact absurd (h1 ▸ Irreducible.natDegree_pos hQ) (lt_irrefl 0)
  have hε : ε (Q'.coeff 0) = 0 := by
    have hd : Q'.map ε ∣ Polynomial.X ^ n :=
      hred ▸ Polynomial.map_dvd ε ((dvd_mul_right Q' Q').trans hd')
    obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X n).1 hd
    have he : Q'.map ε = Polynomial.X ^ i :=
      Polynomial.eq_of_monic_of_associated (hmon.map ε) (Polynomial.monic_X_pow i) hassoc
    have hi' : i = Q'.natDegree := by
      rw [← hmon.natDegree_map ε, he, Polynomial.natDegree_X_pow]
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_X_pow, if_neg (by omega)]
  refine (hunit.map (MvPowerSeries.constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero ?_
  show MvPowerSeries.coeff 0 (toSeries Q').1 = 0
  rw [coeff_toSeries]
  simpa [ε] using hε

/-- A polynomial which is separable over the fraction field generates with its derivative an ideal
which contains a non-zero constant. -/
theorem exists_mul_add_mul_derivative_eq_C {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {p : Polynomial A}
    (h : (p.map (algebraMap A K)).Separable) :
    ∃ (c : A) (a b : Polynomial A), c ≠ 0 ∧ 
      a * p + b * Polynomial.derivative p = Polynomial.C c := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (S := K) a
  obtain ⟨t, ht, htb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (S := K) b
  refine ⟨s * t, Polynomial.C t * IsLocalization.integerNormalization (nonZeroDivisors A) a,
    Polynomial.C s * IsLocalization.integerNormalization (nonZeroDivisors A) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht),
    Polynomial.map_injective _ (IsFractionRing.injective A K) ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    ← Polynomial.derivative_map, hsa, htb, ← algebraMap_smul K s a, ← algebraMap_smul K t b,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul, map_mul]
  linear_combination (Polynomial.C (algebraMap A K s) * Polynomial.C (algebraMap A K t)) * hab

/-- A squarefree series regular in `y` and its derivative in `y` have a non-zero combination in
`ℂ{x}`. -/
theorem exists_ne_zero_mem_span_partialDeriv {n : ℕ} {g : convergentSeries} (hg : IsYRegular n g)
    (hsq : Squarefree g) :
    ∃ c : xSeries, c ≠ 0 ∧ c.1 ∈ Ideal.span {g, partialDeriv 1 g} := by
  classical
  obtain ⟨W, hW, hdeg, hlow, u, hu⟩ := exists_weierstrass hg
  let K := FractionRing xSeries
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective xSeries K)
  have hsqK := squarefree_map_weierstrass hsq hW hdeg hlow ⟨u, hu⟩
  obtain ⟨c, a, b, hc0, hcomb⟩ :=
    exists_mul_add_mul_derivative_eq_C (PerfectField.separable_iff_squarefree.2 hsqK)
  refine ⟨c, hc0, ?_⟩
  have h1 : g ∈ Ideal.span {g, partialDeriv 1 g} := Ideal.subset_span (Set.mem_insert _ _)
  have h2 : partialDeriv 1 g ∈ Ideal.span {g, partialDeriv 1 g} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hWd : toSeries (Polynomial.derivative W) = partialDeriv 1 (g * u) := by
    rw [hu, toSeries, partialDeriv_one_aeval,
      show partialDeriv 1 (PlaneCurve.X 1) = 1 from Subtype.ext MvPowerSeries.pderiv_X_self,
      mul_one]
  have hc := congrArg toSeries hcomb
  rw [map_add, map_mul, map_mul, hWd, ← hu, partialDeriv_mul] at hc
  rw [show toSeries (Polynomial.C c) = c.1 from Polynomial.aeval_C _ _] at hc
  rw [← hc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1)
      (Ideal.mul_mem_left _ _ h2)))

/-- A quotient of `ℂ{x, y}` by a prime ideal free of `x` contains `ℂ{x}`. -/
theorem algebraMap_quotient_injective {P : Ideal convergentSeries} (hP : P.IsPrime)
    (hx : PlaneCurve.X 0 ∉ P) :
    Function.Injective (algebraMap xSeries (convergentSeries ⧸ P)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hne
  obtain ⟨k, u, rfl⟩ := exists_pow_mul_unit hne
  have hmem : (xVar ^ k * (u : xSeries) : xSeries).1 ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 ha
  refine hx (hP.mem_of_pow_mem k ?_)
  exact (hP.mem_or_mem hmem).resolve_right fun hu =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hu (u.isUnit.map xSeries.val))

/-- A prime ideal free of `x` which contains a series regular in `y` contains a series `v` whose
derivative in `y` is outside it and whose gradient spans those of all its elements modulo it. -/
theorem exists_gradient_generator {P : Ideal convergentSeries} (hP : P.IsPrime)
    (hx : PlaneCurve.X 0 ∉ P) {n : ℕ} {h : convergentSeries} (hh : IsYRegular n h) (hhP : h ∈ P) :
    ∃ v ∈ P, partialDeriv 1 v ∉ P ∧
      ∀ z ∈ P, ∃ a : convergentSeries, ∀ i, partialDeriv i z - a * partialDeriv i v ∈ P := by
  classical
  let π := Ideal.Quotient.mkₐ xSeries P
  have : Module.Finite xSeries (convergentSeries ⧸ P) := finite_quotient_of_isYRegular hh hhP
  have : IsDomain (convergentSeries ⧸ P) := Ideal.Quotient.isDomain P
  have hker : ∀ z, π z = 0 ↔ z ∈ P := fun z => Ideal.Quotient.eq_zero_iff_mem
  have : FaithfulSMul xSeries (convergentSeries ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_quotient_injective hP hx)
  set ybar := π (PlaneCurve.X 1)
  have hint : IsIntegral xSeries ybar := IsIntegral.of_finite xSeries ybar
  set V := minpoly xSeries ybar with hVdef
  have haev : ∀ p : Polynomial xSeries, π (toSeries p) = aeval ybar p :=
    fun p => (Polynomial.aeval_algHom_apply π _ p).symm
  have hVP : toSeries V ∈ P := by
    rw [← hker, haev]
    exact minpoly.aeval _ _
  refine ⟨toSeries V, hVP, ?_, ?_⟩
  · rw [show partialDeriv 1 (toSeries V) = toSeries (Polynomial.derivative V) by
      rw [toSeries, partialDeriv_one_aeval,
        show partialDeriv 1 (PlaneCurve.X 1) = 1 from Subtype.ext MvPowerSeries.pderiv_X_self,
        mul_one], ← hker, haev]
    intro hz
    have hpos := minpoly.natDegree_pos hint
    rw [← hVdef] at hpos
    have hne : Polynomial.derivative V ≠ 0 := fun h0' => by
      have := Polynomial.derivative_eq_zero.1 h0'
      omega
    have hle : V.natDegree ≤ _ :=
      Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hint hz) hne
    have hlt := Polynomial.natDegree_derivative_lt (p := V) hpos.ne'
    omega
  · intro z hz
    obtain ⟨W, -, -, -, u, hu⟩ := exists_weierstrass hh
    have hWP : toSeries W ∈ P := hu ▸ P.mul_mem_right _ hhP
    obtain ⟨p, q, -, rfl⟩ := exists_toSeries_add_mul hh z
    have hq : q * h = q * ↑u⁻¹ * toSeries W := by
      rw [← hu]
      calc q * h = q * h * ((↑u⁻¹ : convergentSeries) * ↑u) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [hq] at hz ⊢
    set w := q * (↑u⁻¹ : convergentSeries)
    have hdvd : ∀ r : Polynomial xSeries, toSeries r ∈ P →
        ∃ s : convergentSeries, toSeries r = s * toSeries V := fun r hr => by
      obtain ⟨s, rfl⟩ : V ∣ r := minpoly.isIntegrallyClosed_dvd hint (by
        rw [← haev]; exact (hker _).2 hr)
      exact ⟨toSeries s, by rw [map_mul, mul_comm]⟩
    obtain ⟨s, hs⟩ := hdvd p ((P.add_mem_iff_left (P.mul_mem_left _ hWP)).1 hz)
    obtain ⟨t, ht⟩ := hdvd W hWP
    refine ⟨s + w * t, fun i => ?_⟩
    rw [hs, ht, ← mul_assoc, ← add_mul, partialDeriv_mul, add_sub_cancel_left]
    exact P.mul_mem_right _ hVP

/-- Modulo a prime ideal free of `x`, a series whose gradient is parallel to that of the branch
is a constant. -/
theorem exists_sub_algebraMap_mem {P : Ideal convergentSeries} (hP : P.IsPrime)
    (hx : PlaneCurve.X 0 ∉ P) {n : ℕ} {h : convergentSeries} (hh : IsYRegular n h) (hhP : h ∈ P)
    {v f : convergentSeries} (hv : partialDeriv 1 v ∉ P)
    (hspan : ∀ z ∈ P, ∃ a : convergentSeries, ∀ i, partialDeriv i z - a * partialDeriv i v ∈ P)
    (hJ : partialDeriv 1 v * partialDeriv 0 f - partialDeriv 0 v * partialDeriv 1 f ∈ P) :
    ∃ c : ℂ, f - algebraMap ℂ convergentSeries c ∈ P := by
  classical
  let π := Ideal.Quotient.mkₐ xSeries P
  have : Module.Finite xSeries (convergentSeries ⧸ P) := finite_quotient_of_isYRegular hh hhP
  have : IsDomain (convergentSeries ⧸ P) := Ideal.Quotient.isDomain P
  have hker : ∀ z, π z = 0 ↔ z ∈ P := fun z => Ideal.Quotient.eq_zero_iff_mem
  have : FaithfulSMul xSeries (convergentSeries ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_quotient_injective hP hx)
  have haev : ∀ (z : convergentSeries) (p : Polynomial xSeries), π (aeval z p) = aeval (π z) p :=
    fun z p => (Polynomial.aeval_algHom_apply π z p).symm
  let ψ : convergentSeries → convergentSeries ⧸ P := fun z =>
    π (partialDeriv 1 v) * π (partialDeriv 0 z) - π (partialDeriv 0 v) * π (partialDeriv 1 z)
  have ψP : ∀ z ∈ P, ψ z = 0 := fun z hz => by
    obtain ⟨a, ha⟩ := hspan z hz
    have he : ∀ i, π (partialDeriv i z) = π a * π (partialDeriv i v) := fun i => by
      have := (hker _).2 (ha i)
      rwa [map_sub, map_mul, sub_eq_zero] at this
    simp only [ψ, he]
    ring
  have ψf : ψ f = 0 := by
    have := (hker _).2 hJ
    rwa [map_sub, map_mul, map_mul] at this
  have hintf : IsIntegral xSeries (π f) := IsIntegral.of_finite xSeries _
  set m := minpoly xSeries (π f) with hm
  have hmP : aeval f m ∈ P := by rw [← hker, haev]; exact minpoly.aeval _ _
  have hψm : ψ (aeval f m) = π (partialDeriv 1 v) * aeval (π f) (coeffDeriv m) +
      aeval (π f) (Polynomial.derivative m) * ψ f := by
    simp only [ψ]
    rw [partialDeriv_zero_aeval f (minpoly.monic hintf : m.Monic), partialDeriv_one_aeval]
    simp only [map_add, map_mul, haev]
    ring
  rw [ψP _ hmP, ψf, mul_zero, add_zero] at hψm
  have hdm : aeval (π f) (coeffDeriv m) = 0 := (mul_eq_zero.1 hψm.symm).resolve_left
    fun h => hv ((hker _).1 h)
  have hcd : coeffDeriv m = 0 := by
    by_contra hne
    have h1 := Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hintf hdm) hne
    have hpos := minpoly.natDegree_pos hintf
    have h2 : (coeffDeriv m).natDegree < m.natDegree := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hne).2 ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj => ?_)
      exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 hj))
    rw [← hm] at h1
    omega
  have hconst : ∀ j, ∃ c : ℂ, m.coeff j = algebraMap ℂ xSeries c := fun j => by
    rcases lt_trichotomy j m.natDegree with hj | hj | hj
    · refine eq_algebraMap_of_xDeriv_eq_zero ?_
      rw [← coeff_coeffDeriv m hj, hcd, Polynomial.coeff_zero]
    · exact ⟨1, by rw [hj, Polynomial.coeff_natDegree,
        minpoly.monic hintf |>.leadingCoeff, map_one]⟩
    · exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]⟩
  obtain ⟨m₀, hm₀⟩ : m ∈ Polynomial.lifts (algebraMap ℂ xSeries) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun j => (hconst j).imp fun _ h => h.symm
  rw [Polynomial.coe_mapRingHom] at hm₀
  have hm₀mon : m₀.Monic := Polynomial.monic_of_injective (RingHom.injective _)
    (by rw [hm₀]; exact minpoly.monic hintf)
  have hirr : Irreducible m₀ := hm₀mon.irreducible_of_irreducible_map (algebraMap ℂ xSeries) m₀
    (by rw [hm₀]; exact minpoly.irreducible hintf)
  have hdeg1 : m₀.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ hirr
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg1, hm₀mon.leadingCoeff, map_one, one_mul,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] at hm₀
  refine ⟨-m₀.coeff 0, ?_⟩
  rw [← hm₀] at hmP
  simpa [sub_neg_eq_add, ← IsScalarTower.algebraMap_apply] using hmP

/-- The derivatives of a squarefree series through the origin are contained in no prime ideal
smaller than `(x, y)`. -/
theorem origin_le_of_partialDeriv_mem {f : convergentSeries}
    (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f) {P : Ideal convergentSeries}
    (hP : P.IsPrime) (h0 : partialDeriv 0 f ∈ P) (h1 : partialDeriv 1 f ∈ P) : origin ≤ P := by
  classical
  obtain ⟨k, n, g, hg, rfl⟩ := exists_pow_mul_isYRegular hf.ne_zero
  have hPorigin : ∀ z ∈ P, constantCoeff z.1 = 0 := fun z hz => by
    by_contra h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hz (isUnit_of_constantCoeff_ne_zero h))
  have hgsq : Squarefree g := hf.squarefree_of_dvd (dvd_mul_left _ _)
  have hk : k ≤ 1 := by
    by_contra hk
    have hu := hf (PlaneCurve.X 0) (dvd_mul_of_dvd_left (by
      rw [← sq]; exact pow_dvd_pow _ (by omega)) _)
    exact (hu.map (constantCoeff.comp convergentSeries.val.toRingHom)).ne_zero
      (by simp [PlaneCurve.X])
  have hD0X : partialDeriv 0 (PlaneCurve.X 0) = 1 := Subtype.ext MvPowerSeries.pderiv_X_self
  have hD1X : partialDeriv 1 (PlaneCurve.X 0) = 0 :=
    Subtype.ext (MvPowerSeries.pderiv_X_of_ne (by decide))
  have hn : k = 0 → ∃ m, n = m + 1 := fun hk0 => by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hg.2 ?_
    subst hk0 h
    simpa [coeff_zero_eq_constantCoeff_apply] using hf0
  rw [partialDeriv_mul, partialDeriv_pow, hD1X, mul_zero, mul_zero, add_zero] at h1
  rw [partialDeriv_mul, partialDeriv_pow, hD0X, mul_one] at h0
  by_cases hx : PlaneCurve.X 0 ∈ P
  · interval_cases k
    · obtain ⟨m, rfl⟩ := hn rfl
      exact origin_le_of_X_zero_mem hP (isYRegular_partialDeriv hg) (by simpa using h1) hx
    · refine origin_le_of_X_zero_mem hP hg ?_ hx
      simpa using (P.add_mem_iff_right 
        (P.mul_mem_right _ (Ideal.pow_mem_of_mem P hx 1 one_pos))).1 h0
  · refine absurd ?_ hx
    have hgy : partialDeriv 1 g ∈ P :=
      (hP.mem_or_mem h1).resolve_left fun h => hx (hP.mem_of_pow_mem k h)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      interval_cases k
      · exact hn rfl
      · refine Nat.exists_eq_succ_of_ne_zero fun h => hg.2 ?_
        subst h
        have := hPorigin _ h0
        simpa [PlaneCurve.X, coeff_zero_eq_constantCoeff_apply] using this
    obtain ⟨v, -, hv, hspan⟩ := exists_gradient_generator hP hx (isYRegular_partialDeriv hg) hgy
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem hP hx (isYRegular_partialDeriv hg) hgy
      (f := PlaneCurve.X 0 ^ k * g) hv hspan (P.sub_mem
        (P.mul_mem_left _ (by rw [partialDeriv_mul, partialDeriv_pow, hD0X, mul_one]; exact h0))
        (P.mul_mem_left _ (by
          rw [partialDeriv_mul, partialDeriv_pow, hD1X, mul_zero, mul_zero, add_zero]; exact h1)))
    have hc0 : c = 0 := by
      have := hPorigin _ hc
      rw [Subalgebra.coe_sub, map_sub, hf0, Subalgebra.coe_algebraMap,
        MvPowerSeries.algebraMap_apply, constantCoeff_C] at this
      simpa using this
    rw [hc0, map_zero, sub_zero] at hc
    have hgP : g ∈ P := (hP.mem_or_mem hc).resolve_left fun h => hx (hP.mem_of_pow_mem k h)
    obtain ⟨e, he, hemem⟩ := exists_ne_zero_mem_span_partialDeriv hg hgsq
    obtain ⟨j, v, rfl⟩ := exists_pow_mul_unit he
    have hmem : (xVar ^ j * (v : xSeries) : xSeries).1 ∈ P := by
      refine (Ideal.span_le.2 ?_) hemem
      exact Set.insert_subset hgP (Set.singleton_subset_iff.2 hgy)
    exact hP.mem_of_pow_mem j ((hP.mem_or_mem hmem).resolve_right fun hv =>
      hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hv (v.isUnit.map xSeries.val)))

/-- **The Milnor algebra of a reduced germ is finite-dimensional.** -/
theorem finite_milnor (f : convergentSeries) (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f}) := by
  set J := Ideal.span {partialDeriv 0 f, partialDeriv 1 f}
  have hle : origin ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJ, hP⟩ => origin_le_of_partialDeriv_mem hf0 hf hP
      (hJ (Ideal.subset_span (Set.mem_insert _ _)))
      (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_span ((Set.finite_singleton _).insert _))
  obtain ⟨V, hV, -, htop⟩ := exists_fg_le_adjoin_sup_pow N
  have : Module.Finite ℂ V := Module.Finite.iff_fg.2 hV
  refine Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ ℂ J).toLinearMap.comp V.subtype) fun t => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top : z ∈ ⊤))
  exact ⟨⟨v, hv⟩, Ideal.Quotient.eq.2 (by simpa using hN hr)⟩

end SkeinStructure.PlaneGerm
