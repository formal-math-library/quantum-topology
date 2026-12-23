import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SummandBound
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Deformation

/-!
# Racah's sum at a level as a contour integral

The alternating sum is `-r / π` times the imaginary part of the integral of the integrand along
the upper half of the boundary of a rectangle which contains all the marks of the sum.
-/

noncomputable section

open Complex Filter Topology Set SixJ intervalIntegral
open scoped ComplexConjugate

namespace QuantumGroup.SixJAsymptotic

/-- Scaling and shifting the rectangle. -/
theorem rectBoundary_scale (g : ℂ → ℂ) (k d x₁ x₂ Y : ℝ) :
    rectBoundary g (k * x₁ - d) (k * x₂ - d) (k * Y) =
      k * rectBoundary (fun w => g (k * w - d)) x₁ x₂ Y := by
  have hh : ∀ Z : ℝ, (∫ x in (k * x₁ - d)..(k * x₂ - d), g (x + (k * Z : ℝ) * I)) =
      (k : ℂ) * ∫ x in x₁..x₂, g (k * (x + Z * I) - d) := fun Z => by
    rw [← intervalIntegral.smul_integral_comp_mul_sub (fun x : ℝ => g (x + (k * Z : ℝ) * I)) k d,
      Complex.real_smul]
    congr 1
    refine integral_congr fun x _ => congrArg g ?_
    push_cast; ring
  have hv : ∀ x : ℝ, (∫ y in -(k * Y)..(k * Y), g ((k * x - d : ℝ) + y * I)) =
      (k : ℂ) * ∫ y in -Y..Y, g (k * (x + y * I) - d) := fun x => by
    rw [← mul_neg, ← intervalIntegral.smul_integral_comp_mul_left
      (fun y : ℝ => g ((k * x - d : ℝ) + y * I)) k, Complex.real_smul]
    congr 1
    refine integral_congr fun y _ => congrArg g ?_
    push_cast; ring
  have e : -(k * Y) = k * -Y := by ring
  rw [rectBoundary, rectBoundary, e, hh, hh, ← e, hv, hv]
  ring

variable {r : ℕ} {b : Fin 6 → ℝ}

/-- At a half-integer abscissa the sine does not vanish. -/
theorem sin_ne_zero_of_cos_eq_zero {x y : ℝ} (h : Real.cos (Real.pi * ((r : ℝ) * x)) = 0) :
    sin (Real.pi * ((r : ℂ) * (x + y * I))) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hs
  have hre := congrArg re hk
  simp [mul_re] at hre
  rw [hre, Real.cos_int_mul_pi] at h
  exact absurd h (zpow_ne_zero _ (by norm_num))

variable {j : Fin 6 → ℚ} {T Q : Fin 4 → ℕ}

/-- **Racah's sum as an imaginary part.** -/
theorem IsLevelSums.sum_eq_upperBoundary (h : IsLevelSums r j T Q) {M N : ℕ}
    (hM : M ≤ Finset.univ.sup T) (hN : Finset.univ.inf' Finset.univ_nonempty Q ≤ N) {η : ℝ}
    (hη : 0 < η) (hdom : ∀ x ∈ Icc (((M : ℝ) + 3 / 2) / r) (((N : ℝ) + 5 / 2) / r), ∀ y : ℝ,
      (x : ℂ) + y * I ∈ levelDomain r (scaledShape r j)) :
    (∑ z ∈ Finset.Icc (Finset.univ.sup T) (Finset.univ.inf' Finset.univ_nonempty Q),
        (-1 : ℂ) ^ z * summand r (scaledShape r j) (((z : ℂ) + 2) / r)) =
      ((-(r / Real.pi) * (upperBoundary (integrand r (scaledShape r j))
        (((M : ℝ) + 3 / 2) / r) (((N : ℝ) + 5 / 2) / r) η).im : ℝ) : ℂ) := by
  set s := scaledShape r j
  have h2 := h.two_le
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set l := ((M : ℝ) + 3 / 2) / r with hl
  set u := ((N : ℝ) + 5 / 2) / r with hu
  have hTQ : Finset.univ.sup T ≤ Finset.univ.inf' Finset.univ_nonempty Q :=
    Finset.sup_le fun i _ => Finset.le_inf' _ _ fun c _ => h.le i c
  obtain ⟨m, hm⟩ : ∃ m, N + 1 = M + m := ⟨N + 1 - M, by omega⟩
  set F := fun z : ℂ => summand r s ((z + 2) / r)
  have hsum : (∑ z ∈ Finset.Icc (Finset.univ.sup T) (Finset.univ.inf' Finset.univ_nonempty Q),
      (-1 : ℂ) ^ z * F z) = ∑ i ∈ Finset.range m, (-1 : ℂ) ^ ((M : ℤ) + i) * F ((M : ℤ) + i : ℤ) := by
    have e : ∀ i : ℕ, (-1 : ℂ) ^ ((M : ℤ) + i) * F ((M : ℤ) + i : ℤ) =
        (fun n : ℕ => (-1 : ℂ) ^ n * F n) (M + i) := fun i => by
      rw [← Int.natCast_add, zpow_natCast, Int.cast_natCast]
    simp only [e]
    rw [show m = M + m - M by omega, ← Finset.sum_Ico_eq_sum_range (fun n : ℕ => (-1 : ℂ) ^ n * F n),
      ← hm]
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · rw [Finset.mem_Icc] at hn
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn'
      have hz : (∃ i, n < T i) ∨ ∃ c, Q c < n := hn'.imp
        (fun hlt => by
          obtain ⟨i, -, hi⟩ := Finset.lt_sup_iff.1 hlt
          exact ⟨i, hi⟩)
        fun hlt => by
          obtain ⟨c, -, hc⟩ := (Finset.inf'_lt_iff _).1 hlt
          exact ⟨c, hc⟩
      exact mul_eq_zero_of_right _ (h.summand_eq_zero hz)
  have hl' : ((M : ℤ) : ℝ) - 1 / 2 = r * l - 2 := by rw [hl]; push_cast; field_simp; ring
  have hu' : ((M : ℤ) : ℝ) + m - 1 / 2 = r * u - 2 := by
    rw [hu, Int.cast_natCast, ← Nat.cast_add, ← hm]; push_cast; field_simp; ring
  have hre : ∀ z : ℂ, z.re ∈ Icc (r * l - 2) (r * u - 2) → (z + 2) / r ∈ levelDomain r s := by
    intro z hz
    refine mem_levelDomain_of_re_eq (w := (((z.re + 2) / r : ℝ) : ℂ) + (0 : ℝ) * I) ?_
      (hdom _ ⟨?_, ?_⟩ 0)
    · rw [show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp
    · rw [le_div_iff₀ hr]; linarith [hz.1]
    · rw [div_le_iff₀ hr]; linarith [hz.2]
  set U := {z : ℂ | (z + 2) / r ∈ levelDomain r s}
  have hU : IsOpen U := (isOpen_levelDomain r s).preimage (by fun_prop)
  have hF : DifferentiableOn ℂ F U := fun z hz =>
    ((differentiableAt_summand hz).comp z (f := fun z : ℂ => (z + 2) / r)
      (by fun_prop)).differentiableWithinAt
  have hrect := sum_neg_one_zpow_mul_eq hU hF (a := (M : ℤ)) (mul_pos hr hη) m fun z hz => by
    rw [hl', hu'] at hz
    exact hre z hz.1
  rw [← hsum, hl', hu', rectBoundary_scale] at hrect
  have hsin : ∀ w : ℂ, sin (Real.pi * (((r : ℝ) : ℂ) * w - ((2 : ℝ) : ℂ))) =
      sin (Real.pi * (r * w)) := fun w => by
    push_cast
    rw [show (Real.pi : ℂ) * (r * w - 2) = Real.pi * (r * w) - 2 * Real.pi by ring,
      Complex.sin_sub_two_pi]
  have hint : (fun w : ℂ => (Real.pi : ℂ) * F (((r : ℝ) : ℂ) * w - ((2 : ℝ) : ℂ)) /
      sin (Real.pi * (((r : ℝ) : ℂ) * w - ((2 : ℝ) : ℂ)))) = integrand r s := by
    funext w
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have harg : ((((r : ℝ) : ℂ) * w - ((2 : ℝ) : ℂ)) + 2) / r = w := by
      push_cast
      field_simp
      ring
    simp only [F]
    rw [hsin, integrand, harg]
  rw [hint] at hrect
  have hlu : l ≤ u := by
    rw [hl, hu]
    gcongr ?_ / _
    have : (M : ℝ) ≤ N := by exact_mod_cast hM.trans (hTQ.trans hN)
    linarith
  have hconj : ∀ x ∈ Icc l u, ∀ y : ℝ,
      integrand r s (x + (-y : ℝ) * I) = conj (integrand r s (x + y * I)) := fun x hx y => by
    rw [← integrand_conj (hdom x hx y)]
    simp
  have hend : ∀ x ∈ ({l, u} : Set ℝ),
      x ∈ Icc l u ∧ Real.cos (Real.pi * ((r : ℝ) * x)) = 0 := by
    have hcos : ∀ n : ℤ, Real.cos (Real.pi * (n + 1 / 2)) = 0 := fun n => by
      rw [mul_add, mul_one_div, mul_comm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
    rintro x (rfl | rfl)
    · refine ⟨left_mem_Icc.2 hlu, ?_⟩
      convert hcos ((M : ℤ) + 1) using 3
      rw [hl]; push_cast; field_simp; ring
    · refine ⟨right_mem_Icc.2 hlu, ?_⟩
      convert hcos ((N : ℤ) + 2) using 3
      rw [hu]; push_cast; field_simp; ring
  rw [rectBoundary_eq_upperBoundary (fun x hx => hconj x (uIcc_of_le hlu ▸ hx) η)
    (fun x hx y => hconj x (hend x hx).1 y) (fun x hx => continuous_iff_continuousAt.2 fun y => by
      obtain ⟨hxI, hxc⟩ := hend x hx
      exact (differentiableAt_integrand (hdom x hxI y)
        (sin_ne_zero_of_cos_eq_zero hxc)).continuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * I)
          (by fun_prop))] at hrect
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine mul_left_cancel₀ two_pi_I_ne_zero (hrect.trans ?_)
  push_cast
  field_simp

end QuantumGroup.SixJAsymptotic
