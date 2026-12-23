/-
The choice of constants in the Bernstein estimates of the positive Ricci flow.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constants of the derivative estimates

Pointwise inequalities between real numbers behind the bounds `|D^k Rm|² ≤ C R ^ (k + 2 - d)` of
a pinched Ricci flow in dimension three.  The letters stand for the values at a point of the
following functions: `R` the scalar curvature, `S` its heat operator `(∂ - Δ) R`, `q = |dR|²`,
`f = |D^k Rm|²`, `h` the quantity one order lower, `f'`, `h'` their heat operators and
`w = ⟨dR, dh⟩`.

* `Riemannian.PositiveRicci.exists_rpow_le_mul_add`: a lower power is absorbed by a higher one.
* `Riemannian.PositiveRicci.cross_term_le`, `grad_term_le`: two absorptions for the first
  derivative.
* `Riemannian.PositiveRicci.exists_const_first`: the constants for the first derivative.
* `Riemannian.PositiveRicci.exists_const_succ`: the constants for the higher derivatives.
-/

namespace Riemannian

namespace PositiveRicci

variable {ρ R : ℝ}

/-- Above a positive `ρ` a smaller power is bounded by a multiple of a larger one. -/
theorem rpow_le_const_mul (hρ : 0 < ρ) (hR : ρ ≤ R) {s t : ℝ} (hst : s ≤ t) :
    R ^ s ≤ ρ ^ (s - t) * R ^ t := by
  have hR0 : 0 < R := hρ.trans_le hR
  calc R ^ s = R ^ (s - t) * R ^ t := by rw [← Real.rpow_add hR0, sub_add_cancel]
    _ ≤ ρ ^ (s - t) * R ^ t := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hρ hR (by linarith)) (Real.rpow_nonneg hR0.le t)

/-- Above a positive `ρ` a smaller power is absorbed by a small multiple of a larger one and a
constant. -/
theorem exists_rpow_le_mul_add (hρ : 0 < ρ) {s t η : ℝ} (hst : s < t) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, ρ ≤ R → R ^ s ≤ η * R ^ t + C := by
  obtain ⟨R₀, hR₀⟩ : ∃ x, x = η ^ (1 / (s - t)) := ⟨_, rfl⟩
  have hR₀0 : 0 < R₀ := hR₀ ▸ Real.rpow_pos_of_pos hη _
  refine ⟨max (ρ ^ s) (R₀ ^ s), (Real.rpow_nonneg hρ.le s).trans (le_max_left _ _),
    fun R hR => ?_⟩
  have hR0 : 0 < R := hρ.trans_le hR
  have hnn : 0 ≤ η * R ^ t := mul_nonneg hη.le (Real.rpow_nonneg hR0.le t)
  rcases le_total R₀ R with h | h
  · have e : R₀ ^ (s - t) = η := by
      rw [hR₀, ← Real.rpow_mul hη.le, one_div, inv_mul_cancel₀ (sub_ne_zero.2 hst.ne),
        Real.rpow_one]
    have key := rpow_le_const_mul hR₀0 h hst.le
    rw [e] at key
    linarith [(Real.rpow_nonneg hρ.le s).trans (le_max_left (ρ ^ s) (R₀ ^ s))]
  · rcases le_total 0 s with hs | hs
    · linarith [Real.rpow_le_rpow hR0.le h hs, le_max_right (ρ ^ s) (R₀ ^ s)]
    · linarith [Real.rpow_le_rpow_of_nonpos hρ hR hs, le_max_left (ρ ^ s) (R₀ ^ s)]

/-- The cross term of the first derivative estimate is absorbed by the good term. -/
theorem cross_term_le {d c C C₀ D E K P f w : ℝ} (hR0 : 0 < R) (hc : 0 < c) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hf : 0 ≤ f) (hD : D = √(C * C₀)) (hP0 : P ≤ C₀ * R ^ (2 - d))
    (hE : R ^ (1 - d / 2) ≤ c / (4 * (D + 1)) * R + E) (hK : D * E ≤ c / 4 * K)
    (hw : w ^ 2 ≤ C * P * f ^ 2) : -2 * w ≤ c / 2 * (R + K) * f := by
  have hsqP : √(C * P) ≤ D * R ^ (1 - d / 2) := by
    rw [hD, show R ^ (1 - d / 2) = √(R ^ (2 - d)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]; ring_nf,
      ← Real.sqrt_mul' _ (Real.rpow_nonneg hR0.le _)]
    exact Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP0 hC)
  have hw' : -w ≤ √(C * P) * f := by
    refine (neg_le_abs w).trans ?_
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hw
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hD1 : D * (c / (4 * (D + 1))) ≤ c / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : D * R ^ (1 - d / 2) ≤ c / 4 * R + D * E := by
    linarith [mul_le_mul_of_nonneg_left hE hD0, mul_le_mul_of_nonneg_right hD1 hR0.le]
  linarith [mul_le_mul_of_nonneg_right (show √(C * P) ≤ c / 4 * (R + K) by linarith) hf]

/-- The gradient term of a power of the scalar curvature is absorbed by the good term. -/
theorem grad_term_le {d C A E K f q : ℝ} (hR0 : 0 < R) (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 ≤ C)
    (hA : 0 < A) (hf : 0 ≤ f) (hq : q ≤ C * f)
    (hE : R ^ (1 - d) ≤ 1 / (6 * A * (C + 1)) * R + E) (hK : 6 * A * C * E ≤ (C + 1) * K) :
    A * ((3 - d) * (2 - d) * R ^ (1 - d) * q) ≤ (C + 1) * (R + K) * f := by
  have h6 : (3 - d) * (2 - d) ≤ 6 := by nlinarith
  have h0 : 0 ≤ (3 - d) * (2 - d) := mul_nonneg (by linarith) (by linarith)
  have hRd := Real.rpow_nonneg hR0.le (1 - d)
  have a1 : (3 - d) * (2 - d) * (R ^ (1 - d) * q) ≤ 6 * (R ^ (1 - d) * (C * f)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hRd) h0).trans
      (mul_le_mul_of_nonneg_right h6 (mul_nonneg hRd (mul_nonneg hC hf)))
  have e1 : 6 * A * C * (1 / (6 * A * (C + 1))) ≤ C + 1 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA.le (sq_nonneg C), mul_nonneg hA.le hC]
  have h := mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hA.le) hC)
  have h2 : 6 * A * C * R ^ (1 - d) ≤ (C + 1) * (R + K) := by
    linarith [mul_le_mul_of_nonneg_right e1 hR0.le]
  linarith [mul_le_mul_of_nonneg_left a1 hA.le, mul_le_mul_of_nonneg_right h2 hf]

/-- The constants for the first derivative: with `P ≤ C₀ R ^ (2 - d)` in the place of the lower
order quantity, the heat operator of `f + N (R + K) P - A R ^ (3 - d)` is bounded above. -/
theorem exists_const_first (hρ : 0 < ρ) {d c C C₀ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∃ N A K B : ℝ, 0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ K ∧
      ∀ R S f P f' P' q w : ℝ, ρ ≤ R → 0 ≤ f → 0 ≤ P → P ≤ C₀ * R ^ (2 - d) →
        2 / 3 * R ^ 2 ≤ S → S ≤ C * R ^ 2 → q ≤ C * f →
        f' ≤ C * R * f → P' ≤ -c * f + C * R * P → w ^ 2 ≤ C * P * f ^ 2 →
        f' + N * ((R + K) * P' + P * S - 2 * w)
          - A * ((3 - d) * R ^ (2 - d) * S - (3 - d) * (2 - d) * R ^ (1 - d) * q) ≤ B := by
  obtain ⟨N, hN⟩ : ∃ x, x = 4 * (C + 1) / c := ⟨_, rfl⟩
  have hNc : N * c = 4 * (C + 1) := by rw [hN, div_mul_cancel₀ _ hc.ne']
  have hN0 : 0 < N := hN ▸ by positivity
  obtain ⟨A, hA⟩ : ∃ x, x = (2 * N * C * C₀ + 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ by positivity
  obtain ⟨D, hD⟩ : ∃ x, x = √(C * C₀) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  -- the two powers below `1`
  obtain ⟨E₁, hE₁0, hE₁⟩ := exists_rpow_le_mul_add hρ (s := 1 - d / 2) (t := 1)
    (η := c / (4 * (D + 1))) (by linarith) (by positivity)
  obtain ⟨E₂, hE₂0, hE₂⟩ := exists_rpow_le_mul_add hρ (s := 1 - d) (t := 1)
    (η := 1 / (6 * A * (C + 1))) (by linarith) (by positivity)
  obtain ⟨K, hK⟩ : ∃ x, x = max (4 * D * E₁ / c) (6 * A * C * E₂ / (C + 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ le_max_of_le_left (by positivity)
  have hK1 : 4 * D * E₁ / c ≤ K := hK ▸ le_max_left _ _
  have hK2 : 6 * A * C * E₂ / (C + 1) ≤ K := hK ▸ le_max_right _ _
  obtain ⟨E₃, hE₃0, hE₃⟩ := exists_rpow_le_mul_add hρ (s := 3 - d) (t := 4 - d)
    (η := 1 / (N * K * C * C₀ + 1)) (by linarith) (by positivity)
  refine ⟨N, A, K, N * K * C * C₀ * E₃, hN0.le, hA0.le, hK0, ?_⟩
  intro R S f P f' P' q w hR hf hP hP0 hS hS' hq hf' hP' hw
  have hR0 : 0 < R := hρ.trans_le hR
  have hRd := Real.rpow_nonneg hR0.le
  have hcross := cross_term_le (E := E₁) (K := K) hR0 hc hC hP hf hD hP0 (by simpa using hE₁ R hR)
    (by linarith [(div_le_iff₀ hc).1 hK1]) hw
  have hgrad := grad_term_le (A := A) (E := E₂) (K := K) hR0 hd hd1 hC hA0 hf hq (by simpa using hE₂ R hR)
    (by linarith [(div_le_iff₀ (by positivity)).1 hK2])
  -- the terms free of `f`
  have e4 : R ^ (4 - d) = R ^ 2 * R ^ (2 - d) := by
    rw [show (4 : ℝ) - d = 2 + (2 - d) by ring, Real.rpow_add hR0, Real.rpow_two]
  have e3 : R ^ (3 - d) = R * R ^ (2 - d) := by
    rw [show (3 : ℝ) - d = 1 + (2 - d) by ring, Real.rpow_add hR0, Real.rpow_one]
  have hmain : A * ((3 - d) * R ^ (2 - d) * S) ≥ 4 / 3 * A * R ^ (4 - d) := by
    have h1 : 2 * (R ^ (2 - d) * (2 / 3 * R ^ 2)) ≤ (3 - d) * (R ^ (2 - d) * S) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hS (hRd _))
        (mul_nonneg (hRd _) (by positivity)) (by linarith)
    rw [e4]
    linarith [mul_le_mul_of_nonneg_left h1 hA0.le]
  have hPterms : (R + K) * (C * R * P) + P * S
      ≤ 2 * C * C₀ * R ^ (4 - d) + K * C * C₀ * R ^ (3 - d) := by
    have h1 : P * S ≤ P * (C * R ^ 2) := mul_le_mul_of_nonneg_left hS' hP
    have h2 : 2 * C * R ^ 2 * P ≤ 2 * C * R ^ 2 * (C₀ * R ^ (2 - d)) :=
      mul_le_mul_of_nonneg_left hP0 (by positivity)
    have h3 : K * C * R * P ≤ K * C * R * (C₀ * R ^ (2 - d)) :=
      mul_le_mul_of_nonneg_left hP0 (by positivity)
    rw [e4, e3]
    linarith
  have hlow : N * K * C * C₀ * R ^ (3 - d) ≤ R ^ (4 - d) + N * K * C * C₀ * E₃ := by
    have h := mul_le_mul_of_nonneg_left (hE₃ R hR) (by positivity : (0 : ℝ) ≤ N * K * C * C₀)
    have e1 : N * K * C * C₀ * (1 / (N * K * C * C₀ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right e1 (hRd (4 - d))]
  -- collect
  have hP'' : N * ((R + K) * P') ≤ N * ((R + K) * (-c * f + C * R * P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP' (by linarith)) hN0.le
  have hgood : C * R * f + (C + 1) * (R + K) * f ≤ N * (c / 2) * (R + K) * f := by
    rw [show N * (c / 2) = 2 * (C + 1) by linarith]
    linarith [mul_nonneg (mul_nonneg hC hK0) hf, mul_nonneg (by linarith : (0 : ℝ) ≤ R + K) hf]
  have hAN : (2 * N * C * C₀ + 1) * R ^ (4 - d) ≤ 4 / 3 * A * R ^ (4 - d) :=
    mul_le_mul_of_nonneg_right (by linarith) (hRd _)
  linarith [mul_le_mul_of_nonneg_left hcross hN0.le, mul_le_mul_of_nonneg_left hPterms hN0.le]

/-- The constants for a derivative of order `k ≥ 2`, `p = k + 2 - d`: with `h ≤ C R ^ (p - 1)` of
order one lower, the heat operator of `f + N R h - A R ^ p` is bounded above. -/
theorem exists_const_succ (hρ : 0 < ρ) {d p C : ℝ} (hd : 0 < d) (hp : 1 < p) (hC : 0 ≤ C) :
    ∃ N A B : ℝ, 0 ≤ N ∧ 0 ≤ A ∧
      ∀ R S f h f' h' q w : ℝ, ρ ≤ R → 0 ≤ f → 0 ≤ h → h ≤ C * R ^ (p - 1) →
        2 / 3 * R ^ 2 ≤ S → S ≤ C * R ^ 2 → q ≤ C * R ^ (3 - d) →
        f' ≤ C * R * f + C * √f * R ^ ((p + 2 - d) / 2) →
        h' ≤ -2 * f + C * R ^ p →
        w ^ 2 ≤ C * R ^ (3 - d) * R ^ (p - 1) * f →
        f' + N * (R * h' + h * S - 2 * w)
          - A * (p * R ^ (p - 1) * S - p * (p - 1) * R ^ (p - 2) * q) ≤ B := by
  obtain ⟨N, hN⟩ : ∃ x, x = 2 * C + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ by positivity
  obtain ⟨A, hA⟩ : ∃ x, x = (2 * N * (C + C * C) + 2) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ by positivity
  obtain ⟨Q, hQ⟩ : ∃ x, x = C + N * C + A * p * (p - 1) * C := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ A * (p * (p - 1)) * C := by positivity
    nlinarith
  obtain ⟨E, hE0, hE⟩ := exists_rpow_le_mul_add hρ (s := p + 1 - d) (t := p + 1)
    (η := 1 / (3 * Q + 3)) (by linarith) (by positivity)
  refine ⟨N, A, Q * E, hN0.le, hA0.le, ?_⟩
  intro R S f h f' h' q w hR hf hh hh0 hS hS' hq hf' hh' hw
  have hR0 : 0 < R := hρ.trans_le hR
  have hRd := Real.rpow_nonneg hR0.le
  have hpull : ∀ e : ℝ, R * R ^ (e - 1) = R ^ e := fun e => by
    rw [Real.rpow_sub_one hR0.ne']
    field_simp
  -- `√f` against powers of `R`
  have hsplit : ∀ e : ℝ, √f * R ^ (e / 2) ≤ R * f + R ^ (e - 1) := by
    intro e
    have hsq : (√f * R ^ (e / 2)) ^ 2 = (R * f) * R ^ (e - 1) := by
      rw [mul_pow, Real.sq_sqrt hf, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, Nat.cast_ofNat,
        div_mul_cancel₀ e two_ne_zero, ← hpull e]
      ring
    nlinarith [sq_nonneg (R * f - R ^ (e - 1)), mul_nonneg hR0.le hf, hRd (e - 1)]
  have hw' : -2 * w ≤ R * f + C * R ^ (p + 1 - d) := by
    have e : R ^ (3 - d) * R ^ (p - 1) = R * R ^ (p + 1 - d) := by
      rw [← Real.rpow_add hR0, ← hpull (3 - d + (p - 1))]
      ring_nf
    have hw2 : (2 * w) ^ 2 ≤ 4 * (R * f) * (C * R ^ (p + 1 - d)) := by
      nlinarith [hw, congrArg (fun z => C * z * f) e]
    nlinarith [sq_nonneg (R * f - C * R ^ (p + 1 - d)), mul_nonneg hR0.le hf,
      mul_nonneg hC (hRd (p + 1 - d))]
  have hf'' : f' ≤ 2 * C * (R * f) + C * R ^ (p + 1 - d) := by
    have h1 := mul_le_mul_of_nonneg_left (hsplit (p + 2 - d)) hC
    rw [show p + 2 - d - 1 = p + 1 - d by ring] at h1
    nlinarith
  -- the powers of `R`
  have e1 : R * R ^ p = R ^ (p + 1) := by rw [Real.rpow_add hR0, Real.rpow_one]; ring
  have e2 : R ^ (p - 1) * R ^ 2 = R ^ (p + 1) := by
    rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add hR0, Real.rpow_two]
  have e3 : R ^ (p - 2) * R ^ (3 - d) = R ^ (p + 1 - d) := by
    rw [← Real.rpow_add hR0]; ring_nf
  have hhS : h * S ≤ C * C * R ^ (p + 1) := by
    calc h * S ≤ (C * R ^ (p - 1)) * (C * R ^ 2) := mul_le_mul hh0 hS'
          ((mul_nonneg (by norm_num) (sq_nonneg R)).trans hS) (mul_nonneg hC (hRd _))
      _ = _ := by rw [← e2]; ring
  have hmain : 2 / 3 * R ^ (p + 1) ≤ p * R ^ (p - 1) * S := by
    calc 2 / 3 * R ^ (p + 1) = 1 * R ^ (p - 1) * (2 / 3 * R ^ 2) := by rw [← e2]; ring
      _ ≤ p * R ^ (p - 1) * S := mul_le_mul (mul_le_mul_of_nonneg_right hp.le (hRd _)) hS
          (by positivity) (mul_nonneg (by linarith) (hRd _))
  have hgrad : p * (p - 1) * R ^ (p - 2) * q ≤ p * (p - 1) * C * R ^ (p + 1 - d) := by
    rw [← e3]
    have := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ p - 1))
        (hRd (p - 2)))
    linarith
  have hh'' : R * h' ≤ -2 * (R * f) + C * R ^ (p + 1) := by
    have := mul_le_mul_of_nonneg_left hh' hR0.le
    rw [← e1]
    linarith
  have hlow : 3 * Q * R ^ (p + 1 - d) ≤ R ^ (p + 1) + 3 * Q * E := by
    have h1 := mul_le_mul_of_nonneg_left (hE R hR) (by positivity : (0 : ℝ) ≤ 3 * Q)
    have e : 3 * Q * (1 / (3 * Q + 3)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right e (hRd (p + 1))]
  have hRp := hRd (p + 1)
  have hRpd := hRd (p + 1 - d)
  have hRf := mul_nonneg hR0.le hf
  have hNRf : N * (R * f) = (2 * C + 1) * (R * f) := by rw [hN]
  have hARp : A * R ^ (p + 1) = (2 * N * (C + C * C) + 2) * R ^ (p + 1) := by rw [hA]
  have hQR : Q * R ^ (p + 1 - d) = (C + N * C + A * p * (p - 1) * C) * R ^ (p + 1 - d) := by
    rw [hQ]
  linarith [mul_le_mul_of_nonneg_left hh'' hN0.le, mul_le_mul_of_nonneg_left hhS hN0.le,
    mul_le_mul_of_nonneg_left hw' hN0.le, mul_le_mul_of_nonneg_left hmain hA0.le,
    mul_le_mul_of_nonneg_left hgrad hA0.le, mul_nonneg (mul_nonneg hN0.le hC) hRp,
    mul_nonneg (mul_nonneg hN0.le (mul_nonneg hC hC)) hRp]

end PositiveRicci

end Riemannian
