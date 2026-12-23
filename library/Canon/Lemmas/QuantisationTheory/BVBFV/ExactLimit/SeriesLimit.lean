/-
Coefficientwise limits of products and quotients of series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.UpToConstant
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficientwise limits of products and quotients

Products of series converge coefficientwise with their factors, and series starting with one with
their logarithms.

The quotients of one series by the series of a family that does not converge may still have a
generalised limit, given by a limit functional.  It is one for every other family, too, whose
logarithms differ from those of the first by convergent series.

## Main definitions

* `QuantisationTheory.BVBFV.IsQuotientLimit`: generalised limits of quotients.

## Main results

* `QuantisationTheory.BVBFV.tendsto_seriesCoefficient_mul`: products.
* `QuantisationTheory.BVBFV.tendsto_seriesCoefficient_of_derivative`: exponentials.
* `QuantisationTheory.BVBFV.exists_isQuotientLimit`, `QuantisationTheory.BVBFV.IsQuotientLimit.congr`

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Topology
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {α : Type*} {f : Filter α}

/-- Limits of series in a window lie in it. -/
theorem seriesCoefficient_eq_zero_of_tendsto [f.NeBot] {a : α → StateRing} {a₀ : StateRing} {K : ℕ}
    {e : ℤ} (h : Tendsto (fun i => seriesCoefficient K e (a i)) f (𝓝 (seriesCoefficient K e a₀)))
    (h0 : ∀ i, seriesCoefficient K e (a i) = 0) : seriesCoefficient K e a₀ = 0 := by
  simp only [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **Products of series converge coefficientwise** if the factors do and the first ones have their
powers of `ħ` in one window. -/
theorem tendsto_seriesCoefficient_mul {w : ℕ → Finset ℤ} {a b : α → StateRing} {a₀ b₀ : StateRing}
    (ha : ∀ i K e, e ∉ w K → seriesCoefficient K e (a i) = 0)
    (ha₀ : ∀ K e, e ∉ w K → seriesCoefficient K e a₀ = 0) {K : ℕ}
    (h : ∀ k ≤ K, ∀ e, Tendsto (fun i => seriesCoefficient k e (a i)) f
      (𝓝 (seriesCoefficient k e a₀)))
    (h' : ∀ k ≤ K, ∀ e, Tendsto (fun i => seriesCoefficient k e (b i)) f
      (𝓝 (seriesCoefficient k e b₀))) (e : ℤ) :
    Tendsto (fun i => seriesCoefficient K e (a i * b i)) f
      (𝓝 (seriesCoefficient K e (a₀ * b₀))) := by
  rw [seriesCoefficient_mul ha₀]
  simp only [seriesCoefficient_mul (ha _)]
  refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun d _ => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  exact (h p.1 (by omega) d).mul (h' p.2 (by omega) _)

/-- The coefficients of the derivative. -/
theorem seriesCoefficient_derivative (a : StateRing) (K : ℕ) (e : ℤ) :
    seriesCoefficient K e (PowerSeries.derivative _ a) =
      (K + 1) * seriesCoefficient (K + 1) e a := by
  rw [seriesCoefficient, PowerSeries.coeff_derivative, seriesCoefficient, mul_comm,
    show ((K : LaurentPolynomial ℂ) + 1) = LaurentPolynomial.C ((K : ℂ) + 1) by simp,
    ← LaurentPolynomial.smul_eq_C_mul]
  rfl

/-- **Series starting with one converge coefficientwise with their logarithms.** -/
theorem tendsto_seriesCoefficient_of_derivative [f.NeBot] {q s : α → StateRing} {q₀ s₀ : StateRing}
    {w : ℕ → Finset ℤ} (hw : ∀ a K e, e ∉ w K → seriesCoefficient K e (s a) = 0)
    (hq : ∀ᶠ a in f, PowerSeries.derivative _ (q a) = q a * PowerSeries.derivative _ (s a))
    (hq₀ : PowerSeries.derivative _ q₀ = q₀ * PowerSeries.derivative _ s₀)
    (h1 : ∀ a, PowerSeries.constantCoeff (q a) = 1) (h1₀ : PowerSeries.constantCoeff q₀ = 1)
    (hs : ∀ K e, Tendsto (fun a => seriesCoefficient (K + 1) e (s a)) f
      (𝓝 (seriesCoefficient (K + 1) e s₀))) (K : ℕ) (e : ℤ) :
    Tendsto (fun a => seriesCoefficient K e (q a)) f (𝓝 (seriesCoefficient K e q₀)) := by
  have hD : ∀ a K e, e ∉ w (K + 1) →
      seriesCoefficient K e (PowerSeries.derivative _ (s a)) = 0 := fun a K e he => by
    rw [seriesCoefficient_derivative, hw _ _ _ he, mul_zero]
  have hlim : ∀ K e, Tendsto (fun a => seriesCoefficient K e (PowerSeries.derivative _ (s a))) f
      (𝓝 (seriesCoefficient K e (PowerSeries.derivative _ s₀))) := fun K e => by
    simp only [seriesCoefficient_derivative]
    exact (hs K e).const_mul _
  induction K using Nat.strong_induction_on generalizing e with
  | _ K ih =>
    rcases K with _ | K
    · simp only [seriesCoefficient, PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, h1₀]
      exact tendsto_const_nhds
    · have key := tendsto_seriesCoefficient_mul (w := fun K => w (K + 1)) (f := f) hD
        (fun K e he => seriesCoefficient_eq_zero_of_tendsto (hlim K e) fun a => hD a K e he)
        (b := q) (b₀ := q₀) (K := K) (fun k _ => hlim k)
        (fun k hk e => ih k (Nat.lt_succ_of_le hk) e) e
      rw [mul_comm, ← hq₀, seriesCoefficient_derivative] at key
      have hK : (K + 1 : ℂ) ≠ 0 := by exact_mod_cast K.succ_ne_zero
      have h := key.const_mul ((K + 1 : ℂ)⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul] at h
      refine h.congr' ?_
      filter_upwards [hq] with a ha
      rw [mul_comm (PowerSeries.derivative _ (s a)), ← ha, seriesCoefficient_derivative,
        ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

/-- The logarithm of a quotient. -/
theorem derivative_mul_of_mul_eq_one {c c' d r r' : StateRing}
    (hc : PowerSeries.derivative _ c = c * PowerSeries.derivative _ r)
    (hc' : PowerSeries.derivative _ c' = c' * PowerSeries.derivative _ r') (hd : c' * d = 1) :
    PowerSeries.derivative _ (c * d) = c * d * PowerSeries.derivative _ (r - r') := by
  have h := congrArg (PowerSeries.derivative (LaurentPolynomial ℂ)) hd
  rw [Derivation.leibniz, hc', Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  rw [Derivation.leibniz, hc, map_sub, smul_eq_mul, smul_eq_mul]
  linear_combination c * d * h - (c * PowerSeries.derivative _ d +
    c * d * PowerSeries.derivative _ r') * hd

/-- **A generalised limit of the quotients of a series `q₀` by the series `q a`**: for series `d a`
that make the products `q a * d a` tend to `q₀ * d₀`, the quotient by `d₀` of a value of a limit
functional. -/
def IsQuotientLimit (f : Filter α) (q : α → StateRing) (q₀ z : StateRing) : Prop :=
  ∃ (Λ : (α → ℂ) →ₗ[ℂ] ℂ) (w : ℕ → Finset ℤ) (d : α → StateRing) (c d₀ y : StateRing),
    IsLimitFunctional f Λ ∧ (∀ a K e, e ∉ w K → seriesCoefficient K e (d a) = 0) ∧
      IsFunctionalValue Λ d y ∧ c * d₀ = 1 ∧ c * y = z ∧
        ∀ K e, Tendsto (fun a => seriesCoefficient K e (q a * d a)) f
          (𝓝 (seriesCoefficient K e (q₀ * d₀)))

/-- The series one has no power of `ħ` but the zeroth. -/
theorem seriesCoefficient_one_eq_zero {K : ℕ} {e : ℤ} (he : e ∉ ({0} : Finset ℤ)) :
    seriesCoefficient K e 1 = 0 := by
  simp only [seriesCoefficient, PowerSeries.coeff_one]
  split_ifs
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (Finset.notMem_singleton.1 he)]
  · simp

/-- Limit functionals have the value one on the series one. -/
theorem isFunctionalValue_one [f.NeBot] {Λ : (α → ℂ) →ₗ[ℂ] ℂ} (hΛ : IsLimitFunctional f Λ) :
    IsFunctionalValue Λ (fun _ => 1) 1 := fun _ _ => (hΛ _ _ tendsto_const_nhds).symm

/-- One is a generalised limit of its quotients by one. -/
theorem isQuotientLimit_one [f.NeBot] : IsQuotientLimit f (fun _ => 1) 1 1 := by
  obtain ⟨Λ, hΛ⟩ := exists_isLimitFunctional f
  exact ⟨Λ, fun _ => {0}, fun _ => 1, 1, 1, 1, hΛ, fun _ _ _ he => seriesCoefficient_one_eq_zero he,
    isFunctionalValue_one hΛ, one_mul _, one_mul _, fun _ _ => tendsto_const_nhds⟩

/-- **Quotients of series that start with one have generalised limits**, which start with one and
have at most twice as many vertices as powers of `ħ` if the series have. -/
theorem exists_isQuotientLimit [f.NeBot] {q : α → StateRing} {q₀ : StateRing} {w : ℕ → Finset ℤ}
    (hq : ∀ a K e, e ∉ w K → seriesCoefficient K e (q a) = 0)
    (h1 : ∀ a, PowerSeries.constantCoeff (q a) = 1) (h1₀ : PowerSeries.constantCoeff q₀ = 1)
    (hb : ∀ a, HasOrderBound 0 (q a)) (hb₀ : HasOrderBound 0 q₀) :
    ∃ z, IsQuotientLimit f q q₀ z ∧ PowerSeries.constantCoeff z = 1 ∧ HasOrderBound 0 z := by
  have hinv : ∀ {x : StateRing}, PowerSeries.constantCoeff x = 1 → ∃ y, x * y = 1 := fun h =>
    (PowerSeries.isUnit_iff_constantCoeff.2 (by rw [h]; exact isUnit_one)).exists_right_inv
  choose d hd using fun a => hinv (h1 a)
  obtain ⟨d₀, hd₀⟩ := hinv h1₀
  -- only the powers of `ħ` within the bound are needed
  obtain ⟨w', hw'⟩ := exists_window_of_mul_eq_one fun K => (w K).filter fun e => (K : ℤ) ≤ 2 * e
  have hd' := fun a => hw' (q a) (d a) (fun K e he => by
    by_contra hne
    exact hne (hq a K e fun h => he (Finset.mem_filter.2 ⟨h, by simpa using hb a K e hne⟩)))
    (h1 a) (hd a)
  have hdb : ∀ a, HasOrderBound 0 (d a) := fun a K e hne => by
    by_contra hlt
    exact hne ((hd' a).1 K e fun he => hlt (by
      simpa using (hd' a).2 (fun K e he => (Finset.mem_filter.1 he).2) K e he))
  obtain ⟨Λ, hΛ⟩ := exists_isLimitFunctional f
  obtain ⟨F, -, hF⟩ := exists_isFunctionalValue (P := Empty) (Ω := Unit) (fun _ => w')
    (fun _ => IsFiniteLinear.eval []) Λ (F := fun a _ => d a) fun a _ => (hd' a).1
  have hd1 : ∀ a, PowerSeries.constantCoeff (d a) = 1 := fun a => by
    have := congrArg PowerSeries.constantCoeff (hd a)
    rwa [map_mul, h1, one_mul, map_one] at this
  refine ⟨q₀ * F [], ⟨Λ, w', d, q₀, d₀, F [], hΛ, fun a => (hd' a).1, hF (), hd₀, rfl,
    fun K e => ?_⟩, ?_, ?_⟩
  · simp only [hd, hd₀]
    exact tendsto_const_nhds
  · rw [map_mul, h1₀, one_mul]
    exact (hF ()).constantCoeff hΛ hd1
  · exact (hb₀.mul ((hF ()).hasOrderBound hdb)).mono (add_zero 0).le

/-- **Generalised limits of quotients by one family serve all others** whose logarithms differ from
its own by convergent series. -/
theorem IsQuotientLimit.congr [f.NeBot] {q q' r r' : α → StateRing} {q₀ q₀' r₀ r₀' z : StateRing}
    (h : IsQuotientLimit f q q₀ z)
    (hq : ∀ᶠ a in f, PowerSeries.derivative _ (q a) = q a * PowerSeries.derivative _ (r a))
    (hq' : ∀ᶠ a in f, PowerSeries.derivative _ (q' a) = q' a * PowerSeries.derivative _ (r' a))
    (hq₀ : PowerSeries.derivative _ q₀ = q₀ * PowerSeries.derivative _ r₀)
    (hq₀' : PowerSeries.derivative _ q₀' = q₀' * PowerSeries.derivative _ r₀')
    (h1 : ∀ a, PowerSeries.constantCoeff (q a) = 1)
    (h1' : ∀ a, PowerSeries.constantCoeff (q' a) = 1) (h1₀ : PowerSeries.constantCoeff q₀ = 1)
    (h1₀' : PowerSeries.constantCoeff q₀' = 1) {w : ℕ → Finset ℤ}
    (hw : ∀ a K e, e ∉ w K → seriesCoefficient K e (q a) = 0)
    (hw' : ∀ a K e, e ∉ w K → seriesCoefficient K e (q' a) = 0)
    (hr : ∀ a K e, e ∉ w K → seriesCoefficient K e (r a) = 0)
    (hr' : ∀ a K e, e ∉ w K → seriesCoefficient K e (r' a) = 0)
    (hlim : ∀ K e, Tendsto (fun a => seriesCoefficient K e (r' a) - seriesCoefficient K e (r a)) f
      (𝓝 (seriesCoefficient K e r₀' - seriesCoefficient K e r₀))) : IsQuotientLimit f q' q₀' z := by
  obtain ⟨Λ, u, b, c, b₀, y, hΛ, hb, hy, hc, hz, hqb⟩ := h
  have hinv : ∀ {x : StateRing}, PowerSeries.constantCoeff x = 1 → ∃ y, x * y = 1 ∧
      PowerSeries.constantCoeff y = 1 := fun {x} h => by
    obtain ⟨y, hy⟩ := (PowerSeries.isUnit_iff_constantCoeff.2
      (show IsUnit (PowerSeries.constantCoeff x) by rw [h]; exact isUnit_one)).exists_right_inv
    have := congrArg PowerSeries.constantCoeff hy
    rw [map_mul, h, one_mul, map_one] at this
    exact ⟨y, hy, this⟩
  choose d hd hd1 using fun a => hinv (h1 a)
  obtain ⟨d₀, hd₀, hd1₀⟩ := hinv h1₀
  obtain ⟨w', hww⟩ := exists_window_of_mul_eq_one w
  have hsub : ∀ (a b : StateRing) K e, seriesCoefficient K e (a - b) =
      seriesCoefficient K e a - seriesCoefficient K e b := fun a b K e => by
    simp only [seriesCoefficient, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  -- the quotients converge
  have hwd : ∀ a K e, e ∉ mulWindow w w' K → seriesCoefficient K e (q' a * d a) = 0 := fun a K e =>
    seriesCoefficient_mul_eq_zero (hw' a) (hww (q a) (d a) (hw a) (h1 a) (hd a)).1
  have hlim' := tendsto_seriesCoefficient_of_derivative (q := fun a => q' a * d a) (f := f)
    (s := fun a => r' a - r a) (w := w) (fun a K e he => by rw [hsub, hr' a K e he, hr a K e he,
      sub_zero])
    ((hq.and hq').mono fun a h => derivative_mul_of_mul_eq_one h.2 h.1 (hd a))
    (derivative_mul_of_mul_eq_one hq₀' hq₀ hd₀) (fun a => by rw [map_mul, h1', hd1, one_mul])
    (by rw [map_mul, h1₀', hd1₀, one_mul]) fun K e => by simpa only [hsub] using hlim (K + 1) e
  refine ⟨Λ, u, b, c, b₀, y, hΛ, hb, hy, hc, hz, fun K e => ?_⟩
  have h₁ : ∀ a, q' a * b a = q' a * d a * (q a * b a) := fun a => by
    linear_combination -(q' a * b a) * hd a
  rw [show q₀' * b₀ = q₀' * d₀ * (q₀ * b₀) by linear_combination -(q₀' * b₀) * hd₀]
  simp only [h₁]
  exact tendsto_seriesCoefficient_mul hwd (fun K e he =>
    seriesCoefficient_eq_zero_of_tendsto (hlim' K e) fun a => hwd a K e he) (fun k _ => hlim' k)
    (fun k _ => hqb k) e

/-- Generalised limits of quotients do not see the series outside the filter. -/
theorem IsQuotientLimit.congr_eventually {q q' : α → StateRing} {q₀ z : StateRing}
    (h : IsQuotientLimit f q q₀ z) (he : q =ᶠ[f] q') : IsQuotientLimit f q' q₀ z := by
  obtain ⟨Λ, w, d, c, d₀, y, hΛ, hw, hy, hc, hz, hq⟩ := h
  exact ⟨Λ, w, d, c, d₀, y, hΛ, hw, hy, hc, hz, fun K e => (hq K e).congr' (he.mono fun a ha => by
    rw [ha])⟩

end QuantisationTheory.BVBFV

end
