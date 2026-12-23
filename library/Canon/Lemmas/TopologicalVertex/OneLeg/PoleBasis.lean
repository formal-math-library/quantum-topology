/-
The functions with one pole on the curve of the framed vertex with one leg.
-/
import Canon.Lemmas.Homfly.TorusKnot.Structure
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoordinate
import Canon.Lemmas.Homfly.TorusKnot.Junction
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The pole basis of the curve of one framed leg

On the curve with the coordinate `ζ = s V^(-F)`, `V = 1 - s`, the function `ξ 0 = s / (1 - b s)`,
`b = 1 - F`, and its images `ξ k` under `(ζ d/dζ)^k` have their only pole, of order `2 k + 1`, at
the ramification point `1 / b`.  Their differentials vanish at infinity, and the coefficient of
`ζ^(m-1) dζ` of `dξ k` is `m^(k+1)` times the disc factor `∏_{0<t<m} (t - F m) / t`.

## Main definitions

* `TopologicalVertex.OneLeg.poleNumer`, `TopologicalVertex.OneLeg.poleFun`: the numerators and
  the functions `ξ k`.
* `TopologicalVertex.OneLeg.discCoeff`: the disc factor.

## Main results

* `TopologicalVertex.OneLeg.opD_poleFun`: `ζ d/dζ` shifts the index.
* `TopologicalVertex.OneLeg.tendsto_deriv_poleFun`: the differentials vanish at infinity.
* `TopologicalVertex.OneLeg.zetaCoeff_deriv_poleFun`: their coefficients at the origin.
-/

noncomputable section

namespace TopologicalVertex.OneLeg

open Filter Homfly.TorusKnot TopologicalRecursion
open scoped Topology Nat

variable {F : ℂ}

/-- The numerator `N k` of `ξ k = N k / (1 - b s)^(2 k + 1)`, `b = 1 - F`. -/
def poleNumer (F : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.X
  | k + 1 => Polynomial.X * (1 - Polynomial.X) *
      (Polynomial.derivative (poleNumer F k) * (1 - Polynomial.C (1 - F) * Polynomial.X) +
        Polynomial.C ((2 * k + 1) * (1 - F)) * poleNumer F k)

/-- The function `ξ k`. -/
def poleFun (F : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  (poleNumer F k).eval s / (1 - (1 - F) * s) ^ (2 * k + 1)

/-- The disc factor `∏_{0 < t < m} (t - F m) / t`. -/
def discCoeff (F : ℂ) (m : ℕ) : ℂ :=
  (∏ t ∈ Finset.Ico 1 m, ((t : ℂ) - F * m)) / ((m - 1)! : ℂ)

/-- The degree of the numerator. -/
theorem natDegree_poleNumer_le (F : ℂ) : ∀ k, (poleNumer F k).natDegree ≤ 2 * k + 1
  | 0 => Polynomial.natDegree_X_le
  | k + 1 => by
    have h := natDegree_poleNumer_le F k
    have h1 : (Polynomial.X * (1 - Polynomial.X) : Polynomial ℂ).natDegree ≤ 2 := by
      compute_degree
    have h2 : (Polynomial.derivative (poleNumer F k) *
        (1 - Polynomial.C (1 - F) * Polynomial.X)).natDegree ≤ 2 * k + 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hd := Polynomial.natDegree_derivative_le (poleNumer F k)
      have hl : (1 - Polynomial.C (1 - F) * Polynomial.X).natDegree ≤ 1 := by compute_degree
      omega
    rw [poleNumer]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h3 := Polynomial.natDegree_add_le_of_degree_le h2
      ((Polynomial.natDegree_C_mul_le ((2 * k + 1) * (1 - F)) (poleNumer F k)).trans h)
    omega

/-- The numerator at the pole is not zero. -/
theorem eval_poleNumer_inv (hF : F ≠ 1) : ∀ k, (poleNumer F k).eval (1 - F)⁻¹ =
    (1 - F)⁻¹ * ∏ j ∈ Finset.range k, (2 * (j : ℂ) + 1) * (1 - (1 - F)⁻¹)
  | 0 => by simp [poleNumer]
  | k + 1 => by
    have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF.symm
    rw [poleNumer, Finset.prod_range_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, mul_inv_cancel₀ hb, sub_self, mul_zero, zero_add,
      eval_poleNumer_inv hF k]
    field_simp

/-- The functions are meromorphic. -/
theorem meromorphicAt_poleFun (F : ℂ) (k : ℕ) (s : ℂ) : MeromorphicAt (poleFun F k) s :=
  (AnalyticOnNhd.eval_polynomial _ s trivial).meromorphicAt.fun_div (AnalyticAt.meromorphicAt (by fun_prop))

/-- The functions are analytic off the ramification point. -/
theorem analyticAt_poleFun (k : ℕ) {s : ℂ} (hs : (1 - F) * s ≠ 1) :
    AnalyticAt ℂ (poleFun F k) s :=
  (AnalyticOnNhd.eval_polynomial _ s trivial).fun_div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs.symm))

/-- The derivative of the functions. -/
theorem hasDerivAt_poleFun (k : ℕ) {s : ℂ} (hs : (1 - F) * s ≠ 1) :
    HasDerivAt (poleFun F k) ((Polynomial.derivative (poleNumer F k) *
        (1 - Polynomial.C (1 - F) * Polynomial.X) +
      Polynomial.C ((2 * k + 1) * (1 - F)) * poleNumer F k).eval s /
        (1 - (1 - F) * s) ^ (2 * k + 2)) s := by
  have h0 : 1 - (1 - F) * s ≠ 0 := sub_ne_zero.2 hs.symm
  have hd := (((hasDerivAt_id' s).const_mul (1 - F)).const_sub 1).fun_pow (2 * k + 1)
  refine (((poleNumer F k).hasDerivAt s).fun_div hd (pow_ne_zero _ h0)).congr_deriv ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- The denominator of `ζ d/dζ` on this curve. -/
theorem kern_zero_eq {s : ℂ} (hs : s ≠ 1) : kern F 0 s = (1 - (1 - F) * s) / (1 - s) := by
  have : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
  simp only [kern, logDerivV, zero_mul, zero_div, add_zero]
  field_simp
  ring

/-- `ζ d/dζ` shifts the index. -/
theorem opD_poleFun (k : ℕ) {s : ℂ} (hs : s ≠ 1) (hb : (1 - F) * s ≠ 1) :
    opD F 0 (poleFun F k) s = poleFun F (k + 1) s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
  have h0 : 1 - (1 - F) * s ≠ 0 := sub_ne_zero.2 hb.symm
  rw [opD, (hasDerivAt_poleFun k hb).deriv, kern_zero_eq hs, poleFun, poleNumer]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]
  field_simp
  ring

/-- A rational function of degree less than `0` vanishes at infinity. -/
theorem tendsto_eval_div_pow {b : ℂ} (hb : b ≠ 0) {p : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree < N) :
    Tendsto (fun s => p.eval s / (1 - b * s) ^ N) (cocompact ℂ) (𝓝 0) := by
  have hinv : Tendsto (fun s : ℂ => s⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hd : Tendsto (fun s : ℂ => (s⁻¹ - b) ^ N) (cocompact ℂ) (𝓝 ((0 - b) ^ N)) :=
    (hinv.sub_const b).pow N
  have hn : Tendsto (fun s : ℂ => ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * (s⁻¹) ^ (N - i)) (cocompact ℂ) (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.range (p.natDegree + 1))
      (f := fun i => p.coeff i * (0 : ℂ) ^ (N - i)) fun i hi => by
        rw [zero_pow (by have := Finset.mem_range.1 hi; omega), mul_zero]]
    exact tendsto_finsetSum _ fun i _ => (hinv.pow _).const_mul _
  have h := hn.div hd (pow_ne_zero _ (by simpa using hb))
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with s hs
  replace hs : s ≠ 0 := hs
  have hN : s ^ N ≠ 0 := pow_ne_zero _ hs
  rw [Pi.div_apply, Polynomial.eval_eq_sum_range, ← mul_div_mul_left _ _ hN, Finset.mul_sum,
    ← mul_pow, mul_sub, mul_inv_cancel₀ hs, mul_comm s b]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
  rw [inv_pow, pow_sub₀ _ hs hi']
  field_simp

/-- The differentials vanish at infinity. -/
theorem tendsto_deriv_poleFun (hF : F ≠ 1) (k : ℕ) :
    Tendsto (deriv (poleFun F k)) (cocompact ℂ) (𝓝 0) := by
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF.symm
  refine (tendsto_eval_div_pow hb (p := Polynomial.derivative (poleNumer F k) *
      (1 - Polynomial.C (1 - F) * Polynomial.X) +
      Polynomial.C ((2 * k + 1) * (1 - F)) * poleNumer F k) (N := 2 * k + 2) ?_).congr' ?_
  · have h := natDegree_poleNumer_le F k
    refine (Polynomial.natDegree_add_le_of_degree_le (n := 2 * k + 1) ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans h)).trans_lt (by omega)
    refine Polynomial.natDegree_mul_le.trans ?_
    have hd := Polynomial.natDegree_derivative_le (poleNumer F k)
    have hl : (1 - Polynomial.C (1 - F) * Polynomial.X).natDegree ≤ 1 := by compute_degree
    omega
  · filter_upwards [(isCompact_singleton (x := (1 - F)⁻¹)).compl_mem_cocompact] with s hs
    exact ((hasDerivAt_poleFun k fun h => hs (eq_inv_of_mul_eq_one_right h)).deriv).symm

/-- The series of `(1 - s)^(a - 1)`. -/
theorem coeff_taylorSeries_vPow_div (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries fun s => vPow 0 a s / (1 - s)) =
      (∏ t ∈ Finset.Ico 1 (n + 1), ((t : ℂ) - a)) / (n ! : ℂ) := by
  have hone : AnalyticAt ℂ (fun s : ℂ => 1 - s) 0 := by fun_prop
  have han : AnalyticAt ℂ (fun s => vPow 0 a s / (1 - s)) 0 :=
    (analyticAt_vPow 0 a).fun_div hone (by simp)
  have hode : (fun s => (1 - s) * deriv (fun s => vPow 0 a s / (1 - s)) s) =ᶠ[𝓝 0]
      fun s => (1 - a) * (vPow 0 a s / (1 - s)) := by
    filter_upwards [eventually_hasDerivAt_vLog 0, hone.continuousAt.eventually_ne (show (1 : ℂ) - 0 ≠ 0 by simp)]
      with s hv hs
    simp only [vPow]
    rw [((((hv.const_mul a).cexp).fun_div ((hasDerivAt_id' s).const_sub 1) hs)).deriv]
    field_simp
    ring
  have hT := taylorSeries_congr hode
  rw [taylorSeries_mul hone han.deriv, taylorSeries_mul analyticAt_const han,
    taylorSeries_deriv, taylorSeries_const,
    show (fun s : ℂ => 1 - s) = fun s => 1 + (-1) * s from funext fun s => by ring,
    taylorSeries_add analyticAt_const (by fun_prop), taylorSeries_mul analyticAt_const (by fun_prop),
    taylorSeries_id, taylorSeries_const, taylorSeries_const] at hT
  induction n with
  | zero => simp [vPow, vLog]
  | succ n ih =>
    have hc := congrArg (PowerSeries.coeff n) hT
    rw [map_one, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at hc
    have h2 : PowerSeries.coeff n (PowerSeries.X *
        PowerSeries.derivative ℂ (taylorSeries fun s => vPow 0 a s / (1 - s))) =
        (n : ℂ) * PowerSeries.coeff n (taylorSeries fun s => vPow 0 a s / (1 - s)) := by
      rcases n with _ | n
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        ring
    rw [h2, ih] at hc
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), Nat.factorial_succ]
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp at hc ⊢
    linear_combination hc

/-- **The coefficients at the origin.**  The coefficient of `ζ^(m-1) dζ` of `dξ k` is `m^(k+1)`
times the disc factor for `m > 0`, and `0` otherwise. -/
theorem zetaCoeff_deriv_poleFun (F : ℂ) (k : ℕ) (m : ℤ) :
    zetaCoeff F 0 (deriv (poleFun F k)) m =
      if 0 < m then (m : ℂ) ^ (k + 1) * discCoeff F m.toNat else 0 := by
  set K := fun s => kern F 0 s / s * (s ^ m)⁻¹ * vPow 0 (F * m) s with hK
  set I := fun j => residue (fun s => poleFun F j s * K s) 0 with hI
  have hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 1 ∧ (1 - F) * s ≠ 1 :=
    mem_nhdsWithin_of_mem_nhds ((eventually_ne_nhds zero_ne_one).and
      (((continuous_const.mul continuous_id).continuousAt).eventually_ne (by simp)))
  have hstep : ∀ j, residue (fun s => opD F 0 (poleFun F j) s * K s) 0 = (m : ℂ) * I j := fun j =>
    residue_opD_mul (meromorphicAt_poleFun F j 0) m
  have hsucc : ∀ j, I (j + 1) = (m : ℂ) * I j := fun j => by
    rw [← hstep j]
    refine residue_congr (hb.mono fun s hs => ?_)
    simp only [opD_poleFun j hs.1 hs.2]
  have hpow : ∀ j, I j = (m : ℂ) ^ j * I 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [hsucc, ih, pow_succ]; ring
  have hz : zetaCoeff F 0 (deriv (poleFun F k)) m = (m : ℂ) * I k := by
    rw [← hstep k]
    refine residue_congr ?_
    filter_upwards [self_mem_nhdsWithin, eventually_isRegularPoint F 0 0] with s (hs : s ≠ 0) hr
    have := hr.2.2.2
    simp only [opD, hK]
    field_simp
  have han : AnalyticAt ℂ (fun s => vPow 0 (F * m) s / (1 - s)) 0 :=
    (analyticAt_vPow 0 _).fun_div (by fun_prop) (by simp)
  have h0 : I 0 = residue (fun s => vPow 0 (F * m) s / (1 - s) * (s ^ (m - 1 + 1))⁻¹) 0 := by
    refine residue_congr ?_
    filter_upwards [self_mem_nhdsWithin, hb] with s (hs : s ≠ 0) hs'
    have h1 : 1 - s ≠ 0 := sub_ne_zero.2 hs'.1.symm
    have h2 : 1 - (1 - F) * s ≠ 0 := sub_ne_zero.2 hs'.2.symm
    simp only [hK, poleFun, poleNumer, kern_zero_eq hs'.1, Polynomial.eval_X, sub_add_cancel,
      mul_zero, zero_add, pow_one]
    have h2' : 1 - s * (1 - F) ≠ 0 := by rwa [mul_comm]
    field_simp
  rw [hz, hpow, h0, residue_mul_inv_zpow han]
  rcases lt_or_ge 0 m with hm | hm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), show ((n + 1 : ℕ) : ℤ) - 1 = n by omega,
      Int.toNat_natCast, coeff_taylorSeries_vPow_div, Int.toNat_natCast, discCoeff,
      Nat.add_sub_cancel]
    push_cast
    ring
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

end TopologicalVertex.OneLeg
