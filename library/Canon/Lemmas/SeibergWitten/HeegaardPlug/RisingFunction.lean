/-
A function of two variables that grows along the lines behind the pages.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A function that grows behind the pages, in coordinates

Behind the pages the lines `y = const` come closer to each other like `exp (-2 t / μ)`, until the
time `D`, at which their distance is small like `μ²`. We find a function with support near `y = 0`
that has the slope `-1` in the time near `y = 0`. Its derivative across the lines is small where its
slope in the time is small, except for some times before the lines begin to come closer.

## Main result

* `SeibergWitten.HeegaardPlug.exists_strip_rise`: the function.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The estimate for a function in terms of the three parts `A`, `B`, `E` of its slope. -/
private theorem rise_le {A B E κ m s C₁ C₂ C₃ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : m ∈ Icc 0 1)
    (hs : s ∈ Icc 0 1) (h1 : κ ≤ C₁ * A) (h2 : m * (A + B) ≤ C₂) (h3 : |E| ≤ C₃ * s)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    m * (κ + (A + B + E) ^ 2) ≤ (C₁ + 2 * C₂ + 2 * C₃ + 1) *
      ((C₁ + 2 * C₂ + 2 * C₃ + 1) * s + (A + B + E)) := by
  have hE := abs_le.1 h3
  have h4 : m * κ ≤ C₁ * (A + B) := by
    calc m * κ ≤ m * (C₁ * A) := mul_le_mul_of_nonneg_left h1 hm.1
      _ ≤ 1 * (C₁ * A) := mul_le_mul_of_nonneg_right hm.2 (by positivity)
      _ ≤ C₁ * (A + B) := by nlinarith [mul_nonneg hC₁ hB]
  have h5 : m * (A + B) ^ 2 ≤ C₂ * (A + B) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (add_nonneg hA hB)]
  have h6 : m * E ^ 2 ≤ C₃ ^ 2 * s := by
    have h7 : E ^ 2 ≤ (C₃ * s) ^ 2 := sq_le_sq' hE.1 hE.2
    have h8 : (C₃ * s) ^ 2 ≤ C₃ ^ 2 * s := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
    exact (mul_le_of_le_one_left (sq_nonneg E) hm.2).trans (h7.trans h8)
  have h7 : m * (A + B + E) ^ 2 ≤ 2 * (m * (A + B) ^ 2) + 2 * (m * E ^ 2) := by
    nlinarith [mul_nonneg hm.1 (sq_nonneg (A + B - E))]
  have h8 : 0 ≤ A + B := add_nonneg hA hB
  have h9 : (C₁ + 2 * C₂) * E ≥ -((C₁ + 2 * C₂) * (C₃ * s)) := by nlinarith
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + 2 * C₂ + 2 * C₃ + 1 := ⟨_, rfl⟩
  rw [← hC]
  have h10 : C * (A + B + E) ≥ (C₁ + 2 * C₂) * (A + B) - C * (C₃ * s) := by
    nlinarith
  have h11 : C * (C₃ * s) + 2 * (C₃ ^ 2 * s) ≤ C * (C * s) := by
    have h12 : C * C₃ + 2 * C₃ ^ 2 ≤ C * C := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h12 hs.1]
  nlinarith

section Time

variable {μ D t c L : ℝ}

/-- A time that is short for small `μ`. -/
private theorem le_mul_sqrt (hμ : 0 < μ) (hD : 0 < D) (hc : μ ^ 2 * Real.exp (2 * D / μ) ≤ c) :
    D ≤ (3 / 2 * |c| + 1) * √μ := by
  have h1 : (2 * D / μ) ^ 4 / 24 ≤ Real.exp (2 * D / μ) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (2 * D / μ) (by positivity) 4
  have h2 : D ^ 4 ≤ 3 / 2 * |c| * μ ^ 2 := by
    have h3 := ((mul_le_mul_of_nonneg_left h1 (sq_nonneg μ)).trans hc).trans (le_abs_self c)
    have h4 : μ ^ 2 * ((2 * D / μ) ^ 4 / 24) = 2 / 3 * D ^ 4 / μ ^ 2 := by
      field_simp
      ring
    rw [h4, div_le_iff₀ (by positivity)] at h3
    linarith
  refine (pow_le_pow_iff_left₀ hD.le (by positivity) four_ne_zero).1 (h2.trans ?_)
  have h3 : √μ ^ 4 = μ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hμ.le]
  rw [mul_pow, h3]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg μ)
  calc 3 / 2 * |c| ≤ 3 / 2 * |c| + 1 := by linarith
    _ ≤ (3 / 2 * |c| + 1) ^ 4 := le_self_pow₀ (by linarith [abs_nonneg c]) four_ne_zero

/-- The rest of the time, with the factor by which the lines come closer to each other. -/
private theorem exp_mul_sq_le (hμ : 0 < μ) (hc : μ ^ 2 * Real.exp (2 * D / μ) ≤ c) (ht : t ≤ D)
    (hL : D - t ≤ L) :
    Real.exp (-2 * max t 0 / μ) * (1 + Real.exp (2 * t / μ)) ^ 2 * (D - t) ^ 2 ≤
      4 * (L ^ 2 + |c|) := by
  have h1 : (D - t) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 ht) hL 2
  rcases le_total t 0 with h2 | h2
  · have h3 : Real.exp (2 * t / μ) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)
    have h4 : (1 + Real.exp (2 * t / μ)) ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [max_eq_right h2, mul_zero, zero_div, Real.exp_zero, one_mul]
    calc _ ≤ 2 ^ 2 * L ^ 2 := mul_le_mul h4 h1 (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith [abs_nonneg c]
  · have h3 : 1 ≤ Real.exp (2 * t / μ) := Real.one_le_exp (by positivity)
    have h4 : Real.exp (-2 * t / μ) * Real.exp (2 * t / μ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      ring_nf
    have h5 : Real.exp (2 * t / μ) * (D - t) ^ 2 ≤ |c| := by
      have h5 : ((D - t) / μ) ^ 2 ≤ Real.exp (2 * ((D - t) / μ)) := by
        have h6 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 ht) hμ.le)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((D - t) / μ))) 2
        rwa [← Real.exp_nat_mul] at h6
      rw [div_pow, div_le_iff₀ (by positivity)] at h5
      calc _ ≤ Real.exp (2 * t / μ) * (Real.exp (2 * ((D - t) / μ)) * μ ^ 2) := by gcongr
        _ = μ ^ 2 * Real.exp (2 * D / μ) := by
          rw [← mul_assoc, ← Real.exp_add, mul_comm]
          ring_nf
        _ ≤ _ := hc.trans (le_abs_self c)
    rw [max_eq_left h2]
    calc _ ≤ Real.exp (-2 * t / μ) * (2 * Real.exp (2 * t / μ)) ^ 2 * (D - t) ^ 2 := by
          gcongr
          linarith
      _ = 4 * (Real.exp (-2 * t / μ) * Real.exp (2 * t / μ)) *
          (Real.exp (2 * t / μ) * (D - t) ^ 2) := by ring
      _ ≤ _ := by
        rw [h4]
        linarith [sq_nonneg L]

/-- The rest of the time where the lines come closer to each other. -/
private theorem exp_div_mul_le (hμ : 0 < μ) (hD : 0 < D) (ht : t ≤ D) :
    Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) * (D - t) ≤ D + μ := by
  have h1 : Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  rcases le_total 0 t with h2 | h2
  · exact (mul_le_of_le_one_left (sub_nonneg.2 ht) h1).trans (by linarith)
  · have h3 : Real.exp (2 * t / μ) * -t ≤ μ := by
      have h3 : -t / μ ≤ Real.exp (-t / μ) := by linarith [Real.add_one_le_exp (-t / μ)]
      rw [div_le_iff₀ hμ] at h3
      calc _ ≤ Real.exp (2 * t / μ) * (Real.exp (-t / μ) * μ) := by gcongr
        _ = Real.exp (t / μ) * μ := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
        _ ≤ μ := mul_le_of_le_one_left hμ.le (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg h2 hμ.le))
    have h4 : Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) ≤ Real.exp (2 * t / μ) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (2 * t / μ)])
    calc _ = Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) * D +
          Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) * -t := by ring
      _ ≤ 1 * D + Real.exp (2 * t / μ) * -t := by
        gcongr
        linarith
      _ ≤ _ := by linarith

end Time

/-- The estimate for the slopes. -/
private theorem slope_le {u u' s s' v v' a r κ g θ μ ρ ψ R K ℓ L y : ℝ} (hu : u ∈ Icc 0 1)
    (hs : s ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hu' : u' ∈ Icc 0 2) (hv' : v' ∈ Icc 0 2)
    (hψ : ψ ∈ Icc 0 1) (hy : y ^ 2 ≤ 2) (hμ : μ ∈ Ioc 0 1) (hℓ : 0 < ℓ) (hg : g ∈ Icc 0 L)
    (hρ : ρ * s' ∈ Icc 0 2) (hκ : κ * a ^ 2 * g ^ 2 ≤ K) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hθg : √μ * (θ * g) ≤ R * μ) (hR : 0 ≤ R) (h : v' = 0 ∨ ψ = 1) :
    let A := u ^ 2 * v * (s + 2 * (ρ * s')) + 8 / μ * θ * (u * u' * y ^ 2) * (g * s * v) +
      -(u ^ 2 * g * s * (v' * (4 / ℓ)))
    let C := 128 / r ^ 2 * K + 2 * (5 + 32 * R) + 2 * (8 / ℓ * L) + 1
    √μ * (κ * (2 * u * u' * (-2 * y * (a / r)) * (g * s * v)) ^ 2 + A ^ 2) ≤ C * (C * ψ + A) := by
  intro A C
  have hm : √μ ∈ Ioc 0 1 := ⟨Real.sqrt_pos.2 hμ.1, Real.sqrt_le_one.2 hμ.2⟩
  have hL0 : 0 ≤ L := hg.1.trans hg.2
  have h0 : 0 ≤ s * v := mul_nonneg hs.1 hv.1
  have h1 : 0 ≤ u * u' * y ^ 2 := mul_nonneg (mul_nonneg hu.1 hu'.1) (sq_nonneg y)
  have hA : 0 ≤ u ^ 2 * v * (s + 2 * (ρ * s')) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hv.1) (add_nonneg hs.1 (mul_nonneg two_pos.le hρ.1))
  have h2 := hμ.1
  refine rise_le hA ?_ ⟨hm.1.le, hm.2⟩ hψ ?_ ?_ ?_ (by positivity) (by positivity) (by positivity)
  · exact mul_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (mul_nonneg hg.1 hs.1) hv.1)
  · have h3 : (u' * y) ^ 2 ≤ 8 := by
      rw [mul_pow]
      have h3 := pow_le_pow_left₀ hu'.1 hu'.2 2
      calc _ ≤ (2 : ℝ) ^ 2 * 2 := by gcongr
        _ = 8 := by norm_num
    have h4 : (s * v) ^ 2 ≤ s * v := by
      rw [sq]
      exact mul_le_of_le_one_right h0 (mul_le_one₀ hs.2 hv.1 hv.2)
    calc _ = κ * a ^ 2 * g ^ 2 * (u' * y) ^ 2 * (s * v) ^ 2 * (16 * u ^ 2 / r ^ 2) := by ring
      _ ≤ K * 8 * (s * v) * (16 * u ^ 2 / r ^ 2) := by gcongr
      _ = 128 / r ^ 2 * K * (u ^ 2 * v * s) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (sq_nonneg _) hv.1)) (by positivity)
        exact le_add_of_nonneg_right (mul_nonneg two_pos.le hρ.1)
  · have h3 : u ^ 2 * v * (s + 2 * (ρ * s')) ≤ 5 := by
      refine (mul_le_of_le_one_left ?_ (mul_le_one₀ (pow_le_one₀ hu.1 hu.2) hv.1 hv.2)).trans ?_
      · exact add_nonneg hs.1 (mul_nonneg two_pos.le hρ.1)
      · linarith [hs.2, hρ.2]
    have h4 : u * u' * y ^ 2 ≤ 4 := by
      calc _ ≤ 1 * 2 * (2 : ℝ) := mul_le_mul (mul_le_mul hu.2 hu'.2 hu'.1 zero_le_one) hy
            (sq_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have h5 : s * v ≤ 1 := mul_le_one₀ hs.2 hv.1 hv.2
    have h6 : 0 ≤ √μ * (θ * g) := mul_nonneg hm.1.le (mul_nonneg hθ hg.1)
    rw [mul_add]
    refine add_le_add ((mul_le_of_le_one_left hA hm.2).trans h3) ?_
    calc _ = 8 / μ * (u * u' * y ^ 2 * (√μ * (θ * g)) * (s * v)) := by ring
      _ ≤ 8 / μ * (4 * (R * μ) * 1) := by gcongr
      _ = _ := by
        field_simp
        ring
  · have h3 : 0 ≤ u ^ 2 * g * s := mul_nonneg (mul_nonneg (sq_nonneg _) hg.1) hs.1
    rw [abs_neg, abs_of_nonneg (mul_nonneg h3 (mul_nonneg hv'.1 (by positivity)))]
    rcases h with h | h
    · rw [h, zero_mul, mul_zero]
      exact mul_nonneg (by positivity) hψ.1
    · have h4 : u ^ 2 * g * s ≤ L := (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hg.1)
        hs.2).trans ((mul_le_of_le_one_left hg.1 (pow_le_one₀ hu.1 hu.2)).trans hg.2)
      rw [h, mul_one]
      calc _ ≤ L * (2 * (4 / ℓ)) := mul_le_mul h4 (mul_le_mul_of_nonneg_right hv'.2
            (by positivity)) (mul_nonneg hv'.1 (by positivity)) hL0
        _ = 8 / ℓ * L := by ring

/-- **A function that grows behind the pages**, in coordinates. The function is `φ`, and `ψ` is one
for the times at which `φ` falls. -/
theorem exists_strip_rise {K c r ℓ : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hℓ : 0 < ℓ) :
    ∃ C > 0, ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ D > 0, μ ^ 2 * Real.exp (2 * D / μ) ≤ c →
      ∃ φ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ q, ψ q ∈ Icc 0 1) ∧
        (∀ q, φ q ≠ 0 → q.2 ∈ Icc (-ℓ / 2) (D - μ / 2)) ∧
        (∀ q, ψ q ≠ 0 → q.2 ∈ Icc (-3 / 4 * ℓ) (-ℓ / 8)) ∧
        (∀ q, φ q ≠ 0 ∨ ψ q ≠ 0 → |q.1| ≤ 3 * r * Real.exp (-2 * max q.2 0 / μ)) ∧
        (∀ q, q.2 ∈ Icc 0 (D - μ) → |q.1| ≤ r / 2 * Real.exp (-2 * q.2 / μ) →
          fderiv ℝ φ q (1, 0) = 0 ∧ fderiv ℝ φ q (0, 1) = -1) ∧
        ∀ q, q.2 ≤ D → ∀ κ ≤ K * Real.exp (-2 * max q.2 0 / μ),
          √μ * (κ * fderiv ℝ φ q (1, 0) ^ 2 + fderiv ℝ φ q (0, 1) ^ 2) ≤
            C * (C * ψ q - fderiv ℝ φ q (0, 1)) := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨R, hR⟩ : ∃ R, R = 3 / 2 * |c| + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    linarith [abs_nonneg c]
  refine ⟨128 / r ^ 2 * (K * (4 * ((R + ℓ) ^ 2 + |c|))) + 2 * (5 + 32 * (R + 1)) +
    2 * (8 / ℓ * (R + ℓ)) + 1, by positivity, fun μ hμ D hD hc => ?_⟩
  have hDR : D ≤ R * √μ := hR ▸ le_mul_sqrt hμ.1 hD hc
  have hμ' := hμ.1
  let σ := Real.smoothTransition
  let Y (q : ℝ × ℝ) : ℝ := q.1 * (1 + Real.exp (2 * q.2 / μ)) / r
  let φ (q : ℝ × ℝ) : ℝ := σ (2 - Y q ^ 2) ^ 2 *
    ((D - q.2) * σ (2 * ((D - q.2) / μ) - 1) * σ (4 * q.2 / ℓ + 2))
  let ψ (q : ℝ × ℝ) : ℝ := σ (2 - (Y q / 2) ^ 2) * (σ (4 * q.2 / ℓ + 3) * σ (-8 * q.2 / ℓ - 1))
  have hY : ContDiff ℝ ∞ Y := (contDiff_fst.mul (contDiff_const.add
    ((contDiff_const.mul contDiff_snd).div_const μ).exp)).div_const r
  have hφ : ContDiff ℝ ∞ φ := by
    refine ((hT.comp (contDiff_const.sub (hY.pow 2))).pow 2).mul
      (((contDiff_const.sub contDiff_snd).mul (hT.comp ?_)).mul (hT.comp ?_))
    · exact (contDiff_const.mul ((contDiff_const.sub contDiff_snd).div_const μ)).sub contDiff_const
    · exact ((contDiff_const.mul contDiff_snd).div_const ℓ).add contDiff_const
  have hψ : ContDiff ℝ ∞ ψ := by
    refine (hT.comp (contDiff_const.sub ((hY.div_const 2).pow 2))).mul
      ((hT.comp ?_).mul (hT.comp ?_))
    · exact ((contDiff_const.mul contDiff_snd).div_const ℓ).add contDiff_const
    · exact ((contDiff_const.mul contDiff_snd).div_const ℓ).sub contDiff_const
  have hσ (x : ℝ) : HasDerivAt σ (deriv σ x) x := (hT.differentiable (by simp) x).hasDerivAt
  have hd (y t : ℝ) : HasFDerivAt φ (fderiv ℝ φ (y, t)) (y, t) :=
    (hφ.differentiable (by simp) (y, t)).hasFDerivAt
  -- the derivatives
  have h1 (y t : ℝ) : fderiv ℝ φ (y, t) (1, 0) =
      2 * σ (2 - Y (y, t) ^ 2) * deriv σ (2 - Y (y, t) ^ 2) *
        (-2 * Y (y, t) * ((1 + Real.exp (2 * t / μ)) / r)) *
          ((D - t) * σ (2 * ((D - t) / μ) - 1) * σ (4 * t / ℓ + 2)) := by
    have h1 : HasDerivAt (fun y => Y (y, t)) ((1 + Real.exp (2 * t / μ)) / r) y := by
      simpa [Y] using ((hasDerivAt_id y).mul_const (1 + Real.exp (2 * t / μ))).div_const r
    have h2 := ((((hσ (2 - Y (y, t) ^ 2)).comp y ((h1.pow 2).const_sub 2)).pow 2).mul_const
      ((D - t) * σ (2 * ((D - t) / μ) - 1) * σ (4 * t / ℓ + 2)))
    have h3 := (hd y t).comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
    refine h3.unique (h2.congr_deriv ?_)
    simp only [Function.comp_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have h2 (y t : ℝ) : fderiv ℝ φ (y, t) (0, 1) = -(σ (2 - Y (y, t) ^ 2) ^ 2 * σ (4 * t / ℓ + 2) *
      (σ (2 * ((D - t) / μ) - 1) + 2 * ((D - t) / μ * deriv σ (2 * ((D - t) / μ) - 1))) +
      8 / μ * (Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ))) *
        (σ (2 - Y (y, t) ^ 2) * deriv σ (2 - Y (y, t) ^ 2) * Y (y, t) ^ 2) *
          ((D - t) * σ (2 * ((D - t) / μ) - 1) * σ (4 * t / ℓ + 2)) +
      -(σ (2 - Y (y, t) ^ 2) ^ 2 * (D - t) * σ (2 * ((D - t) / μ) - 1) *
        (deriv σ (4 * t / ℓ + 2) * (4 / ℓ)))) := by
    have h0 : 0 < 1 + Real.exp (2 * t / μ) := by positivity
    have h1 : HasDerivAt (fun t => Y (y, t))
        (Y (y, t) * (Real.exp (2 * t / μ) / (1 + Real.exp (2 * t / μ)) * (2 / μ))) t := by
      refine ((((((hasDerivAt_id t).const_mul 2).div_const μ).exp).const_add 1).const_mul
        y).div_const r |>.congr_deriv ?_
      simp only [Y, id]
      field_simp
    have h2 := ((hσ (2 - Y (y, t) ^ 2)).comp t ((h1.pow 2).const_sub 2)).pow 2
    have h3 := (hσ (2 * ((D - t) / μ) - 1)).comp t
      (((((hasDerivAt_id t).const_sub D).div_const μ).const_mul 2).sub_const 1)
    have h4 := (hσ (4 * t / ℓ + 2)).comp t
      ((((hasDerivAt_id t).const_mul 4).div_const ℓ).add_const 2)
    have h5 := h2.mul ((((hasDerivAt_id t).const_sub D).mul h3).mul h4)
    have h6 := (hd y t).comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    refine h6.unique (h5.congr_deriv ?_)
    simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one,
      Nat.cast_ofNat, id]
    ring
  have hσ0 (x : ℝ) : σ x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hσ1 (x : ℝ) : deriv σ x ∈ Icc 0 2 :=
    ⟨Real.deriv_smoothTransition_nonneg x, Real.deriv_smoothTransition_le_two x⟩
  have hσ2 {x : ℝ} (hx : σ x ≠ 0) : 0 < x :=
    not_le.1 fun h => hx (Real.smoothTransition.zero_of_nonpos h)
  have hψ1 (q : ℝ × ℝ) : ψ q ∈ Icc 0 1 :=
    ⟨mul_nonneg (hσ0 _).1 (mul_nonneg (hσ0 _).1 (hσ0 _).1),
      mul_le_one₀ (hσ0 _).2 (mul_nonneg (hσ0 _).1 (hσ0 _).1)
        (mul_le_one₀ (hσ0 _).2 (hσ0 _).1 (hσ0 _).2)⟩
  have hφ0 (q : ℝ × ℝ) (hq : φ q ≠ 0) :
      0 < 2 - Y q ^ 2 ∧ 0 < 2 * ((D - q.2) / μ) - 1 ∧ 0 < 4 * q.2 / ℓ + 2 :=
    ⟨hσ2 fun h => hq (by simp [φ, h]), hσ2 fun h => hq (by simp [φ, h]),
      hσ2 fun h => hq (by simp [φ, h])⟩
  have hψ0 (q : ℝ × ℝ) (hq : ψ q ≠ 0) :
      0 < 2 - (Y q / 2) ^ 2 ∧ 0 < 4 * q.2 / ℓ + 3 ∧ 0 < -8 * q.2 / ℓ - 1 :=
    ⟨hσ2 fun h => hq (by simp [ψ, h]), hσ2 fun h => hq (by simp [ψ, h]),
      hσ2 fun h => hq (by simp only [ψ, h, mul_zero])⟩
  have hYr (q : ℝ × ℝ) : |q.1| * (1 + Real.exp (2 * q.2 / μ)) = |Y q| * r := by
    have h0 : 0 < 1 + Real.exp (2 * q.2 / μ) := by positivity
    rw [abs_div, abs_mul, abs_of_pos hr, div_mul_cancel₀ _ hr.ne', abs_of_pos h0]
  refine ⟨φ, ψ, hφ, hψ, hψ1, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨-, h3, h4⟩ := hφ0 q hq
    have h5 : 1 / 2 < (D - q.2) / μ := by linarith
    have h6 : -2 < 4 * q.2 / ℓ := by linarith
    rw [lt_div_iff₀ hμ'] at h5
    rw [lt_div_iff₀ hℓ] at h6
    constructor <;> linarith
  · obtain ⟨-, h3, h4⟩ := hψ0 q hq
    have h5 : -3 < 4 * q.2 / ℓ := by linarith
    have h6 : 1 < -8 * q.2 / ℓ := by linarith
    rw [lt_div_iff₀ hℓ] at h5 h6
    constructor <;> linarith
  · have h3 : Y q ^ 2 ≤ 3 ^ 2 := by
      rcases hq with hq | hq
      · linarith [(hφ0 q hq).1]
      · linarith [(hψ0 q hq).1, div_pow (Y q) 2 2]
    have h4 : |q.1| * (1 + Real.exp (2 * q.2 / μ)) ≤ 3 * r := by
      rw [hYr]
      exact mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq h3 (by norm_num)) hr.le
    have h5 : Real.exp (2 * max q.2 0 / μ) ≤ 1 + Real.exp (2 * q.2 / μ) := by
      rcases le_total q.2 0 with h5 | h5
      · simpa [max_eq_right h5] using (Real.exp_pos _).le
      · rw [max_eq_left h5]
        linarith
    rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans h4
  · rintro ⟨y, t⟩ ⟨ht0, ht⟩ hy
    replace ht0 : 0 ≤ t := ht0
    replace ht : t ≤ D - μ := ht
    have h3 : Y (y, t) ^ 2 ≤ 1 := by
      refine (sq_le_one_iff_abs_le_one _).2 (le_of_mul_le_mul_right ?_ hr)
      rw [← hYr, one_mul]
      have h4 : 1 ≤ Real.exp (2 * t / μ) := Real.one_le_exp (by positivity)
      calc _ ≤ r / 2 * Real.exp (-2 * t / μ) * (2 * Real.exp (2 * t / μ)) := by
            gcongr
            linarith
        _ = r * (Real.exp (-2 * t / μ) * Real.exp (2 * t / μ)) := by ring
        _ = r := by
          rw [← Real.exp_add, ← add_div]
          simp
    have h4 : 1 ≤ (D - t) / μ := (one_le_div hμ').2 (by linarith)
    have h5 : 0 ≤ 4 * t / ℓ := by positivity
    have h6 {x : ℝ} (hx : 1 ≤ x) : σ x = 1 ∧ deriv σ x = 0 :=
      ⟨Real.smoothTransition.one_of_one_le hx, Real.deriv_smoothTransition_of_one_le hx⟩
    obtain ⟨h7, h7'⟩ := h6 (x := 2 - Y (y, t) ^ 2) (by linarith)
    obtain ⟨h8, h8'⟩ := h6 (x := 2 * ((D - t) / μ) - 1) (by linarith)
    obtain ⟨h9, h9'⟩ := h6 (x := 4 * t / ℓ + 2) (by linarith)
    rw [h1, h2, h7, h7', h8, h8', h9, h9']
    simp
  · rintro ⟨y, t⟩ ht κ hκ
    replace ht : t ≤ D := ht
    replace hκ : κ ≤ K * Real.exp (-2 * max t 0 / μ) := hκ
    rw [h1, h2, sub_neg_eq_add, neg_sq]
    obtain ⟨C, hC⟩ : ∃ C, C = 128 / r ^ 2 * (K * (4 * ((R + ℓ) ^ 2 + |c|))) +
      2 * (5 + 32 * (R + 1)) + 2 * (8 / ℓ * (R + ℓ)) + 1 := ⟨_, rfl⟩
    have hC0 : 0 ≤ C * (C * ψ (y, t)) := by
      have hC0 : 0 ≤ C := by
        rw [hC]
        positivity
      exact mul_nonneg hC0 (mul_nonneg hC0 (hψ1 (y, t)).1)
    rcases le_or_gt (2 - Y (y, t) ^ 2) 0 with h3 | h3
    · rw [← hC, show σ (2 - Y (y, t) ^ 2) = 0 from Real.smoothTransition.zero_of_nonpos h3]
      simpa using hC0
    rcases le_or_gt (4 * t / ℓ + 2) 0 with h4 | h4
    · rw [← hC, show σ (4 * t / ℓ + 2) = 0 from Real.smoothTransition.zero_of_nonpos h4,
        show deriv σ (4 * t / ℓ + 2) = 0 from Real.deriv_smoothTransition_of_nonpos h4]
      simpa using hC0
    have hm : √μ ≤ 1 := Real.sqrt_le_one.2 hμ.2
    have h5 : D - t ≤ R + ℓ := by
      have h5 : -2 < 4 * t / ℓ := by linarith
      rw [lt_div_iff₀ hℓ] at h5
      linarith [mul_le_of_le_one_right (zero_le_one.trans hR1) hm]
    have hρ : 0 ≤ (D - t) / μ := div_nonneg (sub_nonneg.2 ht) hμ.1.le
    refine slope_le (hσ0 _) (hσ0 _) (hσ0 _) (hσ1 _) (hσ1 _) (hψ1 _) (by linarith) hμ hℓ
      ⟨sub_nonneg.2 ht, h5⟩ ⟨mul_nonneg hρ (hσ1 _).1, ?_⟩ ?_ (by positivity) (by positivity) ?_
      (by positivity) ?_
    · rcases le_or_gt 1 (2 * ((D - t) / μ) - 1) with h6 | h6
      · rw [show deriv σ _ = 0 from Real.deriv_smoothTransition_of_one_le h6, mul_zero]
        exact two_pos.le
      · calc _ ≤ 1 * (2 : ℝ) := mul_le_mul (by linarith) (hσ1 _).2 (hσ1 _).1 zero_le_one
          _ = 2 := one_mul 2
    · calc _ ≤ K * Real.exp (-2 * max t 0 / μ) * (1 + Real.exp (2 * t / μ)) ^ 2 * (D - t) ^ 2 := by
            gcongr
        _ = K * (Real.exp (-2 * max t 0 / μ) * (1 + Real.exp (2 * t / μ)) ^ 2 * (D - t) ^ 2) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_sq_le hμ.1 hc ht h5) hK
    · have h6 : √μ * √μ = μ := Real.mul_self_sqrt hμ.1.le
      calc _ ≤ √μ * (D + μ) := by
            gcongr
            exact exp_div_mul_le hμ.1 hD ht
        _ ≤ √μ * (R * √μ) + 1 * μ := by
            rw [mul_add]
            gcongr
        _ = _ := by linear_combination R * h6
    · refine (le_or_gt 1 (4 * t / ℓ + 2)).imp (Real.deriv_smoothTransition_of_one_le ·) fun h6 => ?_
      have h7 : σ (2 - (Y (y, t) / 2) ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [div_pow]
        linarith)
      have h8 : σ (4 * t / ℓ + 3) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h9 : σ (-8 * t / ℓ - 1) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [show -8 * t / ℓ = -2 * (4 * t / ℓ) by ring]
        linarith)
      change σ _ * (σ (4 * t / ℓ + 3) * σ (-8 * t / ℓ - 1)) = 1
      rw [h7, h8, h9, one_mul, one_mul]

end SeibergWitten.HeegaardPlug
