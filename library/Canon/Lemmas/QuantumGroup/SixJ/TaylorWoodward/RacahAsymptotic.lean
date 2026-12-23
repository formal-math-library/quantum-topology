import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.ActionValue
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.RacahIntegral
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Window

/-!
# The asymptotics of the quantum `6j`-symbols in scaled variables

For admissible spins whose shapes tend to `a`, the rescaled symbol
`r^{3/2} {j}_r` is `2 π (det G (a))^{-1/4} cos (r im (action) + π / 4) + o(1)`.
-/

noncomputable section

open Complex Filter Topology Set SixJ
open scoped ComplexConjugate

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The value at the saddle of the rate, completed by the triangle coefficients, vanishes. -/
theorem IsShape.exp_rate_mul (h : IsShape a) (r : ℕ) :
    Real.exp (r * ((triangleRate a).re - Real.log 2)) =
      Real.exp (-(r * (shapePhase a (saddlePoint a)).re)) := by
  have e : action a = shapePhase a (saddlePoint a) - Real.log 2 + triangleRate a := rfl
  have := h.action_re
  rw [e, add_re, sub_re, ofReal_re] at this
  congr 1
  linear_combination (r : ℝ) * this

/-- **The prefactor of Racah's sum.** -/
theorem IsShape.exists_prefactor (ha : IsShape a) {j : ℕ → Fin 6 → ℚ} {T Q : ℕ → Fin 4 → ℕ}
    (h : ∀ᶠ r in atTop, IsLevelSums r (j r) (T r) (Q r))
    (hb : Tendsto (fun r => scaledShape r (j r)) atTop (𝓝 a)) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 1) ∧ ∀ᶠ r : ℕ in atTop,
      Real.sin (Real.pi / r) * sineProd r (r - 1) * (Real.pi / r) ^ 8 *
        √(triangleSines r (T r) (Q r)) =
      α r * (8 * Real.pi ^ 9 / (r : ℝ) ^ 6) *
        Real.exp (r * ((triangleRate (scaledShape r (j r))).re - Real.log 2)) := by
  set X := fun r : ℕ => triangleSines r (T r) (Q r) / (16 * (r : ℝ) ^ 4) *
    Real.exp (-(2 * r * (triangleRate (scaledShape r (j r))).re))
  refine ⟨fun r : ℕ => Real.sinc (Real.pi / r) * √(X r), ?_, ?_⟩
  · have h1 : Tendsto (fun r : ℕ => Real.pi / (r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using
      ((Real.continuous_sinc.tendsto 0).comp h1).mul (ha.tendsto_triangleSines h hb).sqrt
  filter_upwards [h, eventually_ge_atTop 2] with r hr hr2
  set e := (triangleRate (scaledShape r (j r))).re
  have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hX : √(triangleSines (n + 1) (T (n + 1)) (Q (n + 1))) =
      4 * N ^ 2 * Real.exp (N * e) * √(X (n + 1)) := by
    have h0 : 4 * N ^ 2 * Real.exp (N * e) = √(16 * N ^ 4 * Real.exp (2 * N * e)) := by
      rw [show 16 * N ^ 4 * Real.exp (2 * N * e) = (4 * N ^ 2 * Real.exp (N * e)) ^ 2 by
        rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]; push_cast; ring_nf,
        Real.sqrt_sq (by positivity)]
    rw [h0, ← Real.sqrt_mul (by positivity)]
    congr 1
    show _ = 16 * N ^ 4 * Real.exp (2 * N * e) * (triangleSines (n + 1) (T (n + 1)) (Q (n + 1)) /
      (16 * N ^ 4) * Real.exp (-(2 * N * e)))
    rw [Real.exp_neg]
    field_simp
  have h2 : Real.exp (N * (e - Real.log 2)) = Real.exp (N * e) / 2 ^ (n + 1) := by
    rw [mul_sub, Real.exp_sub, Real.exp_nat_mul (Real.log 2), Real.exp_log two_pos]
  rw [Nat.add_sub_cancel, sineProd_self, hX, h2, Real.sinc_of_ne_zero (by positivity)]
  have hN : (n : ℝ) + 1 = N := by simp [N]
  rw [hN, pow_succ]
  field_simp
  try ring

/-- Endpoints of the rectangle near prescribed abscissae. -/
theorem eventually_endpoints {j : ℕ → Fin 6 → ℚ} {T Q : ℕ → Fin 4 → ℕ}
    (h : ∀ᶠ r in atTop, IsLevelSums r (j r) (T r) (Q r))
    (hb : Tendsto (fun r => scaledShape r (j r)) atTop (𝓝 a))
    {xL xR ρ : ℝ} (hρ : 0 < ρ) (hL0 : 0 ≤ xL) (hR0 : 0 ≤ xR) (hL : ∃ i, xL ≤ markTau a i)
    (hR : ∃ c, markKappa a c ≤ xR) :
    ∀ᶠ r : ℕ in atTop, ∃ M N : ℕ, M ≤ Finset.univ.sup (T r) ∧
      Finset.univ.inf' Finset.univ_nonempty (Q r) ≤ N ∧
      |((M : ℝ) + 3 / 2) / r - xL| ≤ ρ ∧ |((N : ℝ) + 5 / 2) / r - xR| ≤ ρ := by
  obtain ⟨i, hi⟩ := hL
  obtain ⟨c, hc⟩ := hR
  have hτ : Continuous fun b : Fin 6 → ℝ => markTau b i := by
    fin_cases i <;> simp only [markTau] <;> fun_prop
  have hκ : Continuous fun b : Fin 6 → ℝ => markKappa b c := by
    fin_cases c <;> simp only [markKappa] <;> fun_prop
  filter_upwards [h, ((hτ.tendsto a).comp hb).eventually_const_le
      (show markTau a i - ρ / 2 < markTau a i by linarith),
    ((hκ.tendsto a).comp hb).eventually_le_const
      (show markKappa a c < markKappa a c + ρ / 2 by linarith),
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hρ)).eventually_ge_atTop (4 : ℝ),
    eventually_gt_atTop 0] with r hr h1 h2 h4 hr0
  simp only [Function.comp_apply] at h1 h2
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
  have m1 := mul_le_mul_of_nonneg_left h1 hrp.le
  have m2 := mul_le_mul_of_nonneg_left h2 hrp.le
  rw [hr.mul_markTau] at m1
  rw [hr.mul_markKappa] at m2
  have m3 := mul_le_mul_of_nonneg_left hi hrp.le
  have m4 := mul_le_mul_of_nonneg_left hc hrp.le
  have f1 := Nat.floor_le (show 0 ≤ (r : ℝ) * xL by positivity)
  have f2 := Nat.lt_floor_add_one ((r : ℝ) * xL)
  have f3 := Nat.le_ceil ((r : ℝ) * xR)
  have f4 := Nat.ceil_lt_add_one (show 0 ≤ (r : ℝ) * xR by positivity)
  refine ⟨min (Finset.univ.sup (T r)) ⌊(r : ℝ) * xL⌋₊,
    max (Finset.univ.inf' Finset.univ_nonempty (Q r)) ⌈(r : ℝ) * xR⌉₊, min_le_left _ _,
    le_max_left _ _, ?_, ?_⟩
  · rw [div_sub' hrp.ne', abs_div, abs_of_pos hrp, div_le_iff₀ hrp, abs_le]
    have hsup : (T r i : ℝ) ≤ Finset.univ.sup (T r) := by
      exact_mod_cast Finset.le_sup (Finset.mem_univ i)
    constructor
    · rcases min_choice (Finset.univ.sup (T r)) ⌊(r : ℝ) * xL⌋₊ with e | e <;> rw [e] <;> nlinarith
    · have : ((min (Finset.univ.sup (T r)) ⌊(r : ℝ) * xL⌋₊ : ℕ) : ℝ) ≤ ⌊(r : ℝ) * xL⌋₊ := by
        exact_mod_cast min_le_right _ _
      nlinarith
  · rw [div_sub' hrp.ne', abs_div, abs_of_pos hrp, div_le_iff₀ hrp, abs_le]
    have hinf : ((Finset.univ.inf' Finset.univ_nonempty (Q r) : ℕ) : ℝ) ≤ Q r c := by
      exact_mod_cast Finset.inf'_le _ (Finset.mem_univ c)
    constructor
    · have : (⌈(r : ℝ) * xR⌉₊ : ℝ) ≤
          ((max (Finset.univ.inf' Finset.univ_nonempty (Q r)) ⌈(r : ℝ) * xR⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      nlinarith
    · rcases max_choice (Finset.univ.inf' Finset.univ_nonempty (Q r)) ⌈(r : ℝ) * xR⌉₊ with e | e <;>
        rw [e] <;> nlinarith

/-- **The contour integral is the window up to an exponentially smaller error.** -/
theorem IsShape.exists_racahSum_eq (ha : IsShape a) {j : ℕ → Fin 6 → ℚ} {T Q : ℕ → Fin 4 → ℕ}
    (h : ∀ᶠ r in atTop, IsLevelSums r (j r) (T r) (Q r))
    (hb : Tendsto (fun r => scaledShape r (j r)) atTop (𝓝 a)) :
    ∃ w δ K₀ : ℝ, 0 < δ ∧
      Tendsto (fun r : ℕ => (√r : ℂ) * ∫ t in -w..w,
          integrand r (scaledShape r (j r)) (saddlePoint (scaledShape r (j r)) + t) *
          (exp (-(r * shapePhase (scaledShape r (j r)) (saddlePoint (scaledShape r (j r))))) *
            (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ))) atTop
        (𝓝 (-(2 * Real.pi * I) * exp (-kappaLog a / 2) *
          (2 * Real.pi / saddleCurvature a) ^ (1 / 2 : ℂ))) ∧
      ∀ᶠ r : ℕ in atTop, ∃ U : ℂ,
        (∑ z ∈ Finset.Icc (Finset.univ.sup (T r)) (Finset.univ.inf' Finset.univ_nonempty (Q r)),
          (-1 : ℂ) ^ z * summand r (scaledShape r (j r)) (((z : ℂ) + 2) / r)) =
            ((-(r / Real.pi) * U.im : ℝ) : ℂ) ∧
        ‖U - ∫ t in -w..w,
            integrand r (scaledShape r (j r)) (saddlePoint (scaledShape r (j r)) + t)‖ ≤
          K₀ * Real.exp (r * ((shapePhase a (saddlePoint a)).re - δ)) := by
  obtain ⟨xL, xs, xR, hLs, hsR, hL1, hL2, hR1, hR2, hrc, hmax, h0, hendL, hendR, htL, htR⟩ :=
    MarkConfig.exists_saddle (C := ha.marks) ha.hasGap
  obtain ⟨i, hi⟩ := hL1
  obtain ⟨c, hc⟩ := hR2
  obtain ⟨hh, hh0⟩ := MarkConfig.height_spec (hrc xs ⟨hLs, hsR⟩).2
  set ys := ha.marks.height xs
  have hsad : saddlePoint a = xs + ys * I := ha.saddlePoint_eq
    ⟨⟨i, by simpa [IsShape.marks] using lt_of_le_of_lt hi hLs⟩,
      ⟨c, by simpa [IsShape.marks] using lt_of_lt_of_le hsR hc⟩, by simpa using hh, h0⟩
  have hrate : ∀ x y : ℝ, ha.marks.rate x y = (shapePhase a ((x : ℂ) + y * I)).re := fun x y => rfl
  obtain ⟨w₀, hw₀, hwin⟩ := ha.exists_window hb
  set w := min w₀ (min ((xs - xL) / 2) ((xR - xs) / 2))
  have hw : 0 < w := lt_min hw₀ (lt_min (by linarith) (by linarith))
  obtain ⟨hpos, hneg, hlap⟩ := hwin w hw (min_le_left _ _)
  have hwL : w ≤ (xs - xL) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwR : w ≤ (xR - xs) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [hsad] at hpos hneg
  obtain ⟨η, δ, ρ, K₀, K, hη, hδ, hρ, hK, hKd, hstrip, hdef⟩ :=
    MarkConfig.exists_deformation hLs hsR ⟨i, hi⟩ ⟨c, hc⟩ hrc hmax hendL hendR htL htR hw
      (by linarith) (by linarith)
      (by
        rw [hrate, hrate]
        rw [show ((xs - w : ℝ) : ℂ) + ys * I = xs + ys * I + ((-w : ℝ) : ℂ) by push_cast; ring]
        exact hneg)
      (by
        rw [hrate, hrate]
        rw [show ((xs + w : ℝ) : ℂ) + ys * I = xs + ys * I + (w : ℂ) by push_cast; ring]
        exact hpos)
  refine ⟨w, δ / 2, max K₀ 0, half_pos hδ, hlap, ?_⟩
  set K₂ := K ∪ ((↑) : ℝ → ℂ) '' Icc (xL - ρ) (xR + ρ)
  have hK₂ : IsCompact K₂ := hK.union (isCompact_Icc.image continuous_ofReal)
  have hK₂d : K₂ ⊆ ha.marks.domain := union_subset hKd (by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hstrip x hx 0)
  have hL0 : 0 ≤ xL := le_trans (ha.markTau_pos i).1.le hi
  have hR0 : 0 ≤ xR := by linarith
  filter_upwards [h, eventually_endpoints h hb hρ hL0 hR0 hL2 hR1,
    (tendsto_id.prodMk hb).eventually (eventually_norm_integrand_le ha hK₂ hK₂d (half_pos hδ)),
    (ha.continuousAt_saddlePoint.tendsto.comp hb).eventually
      (Metric.closedBall_mem_nhds (saddlePoint a) hρ),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hη).eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop 0] with r hr ⟨M, N, hM, hN, hl, hu⟩ hbd hc hrη hr0
  set s := scaledShape r (j r)
  have hdom : ∀ x ∈ Icc (xL - ρ) (xR + ρ), ∀ y : ℝ, (x : ℂ) + y * I ∈ levelDomain r s :=
    fun x hx y => mem_levelDomain_of_re_eq (by simp)
      (hbd (x : ℂ) (Or.inr ⟨x, hx, rfl⟩)).1
  have hl' := abs_le.1 hl
  have hu' := abs_le.1 hu
  refine ⟨_, hr.sum_eq_upperBoundary hM hN hη
    (fun x hx => hdom x ⟨by linarith [hx.1], by linarith [hx.2]⟩), ?_⟩
  have hG : DifferentiableOn ℂ (integrand r s) (Icc (xL - ρ) (xR + ρ) ×ℂ Ioi 0) := fun z hz => by
    have hd : z ∈ levelDomain r s := mem_levelDomain_of_re_eq (by simp) (hdom z.re hz.1 0)
    exact (differentiableAt_integrand hd (sin_pi_mul_ne_zero_of_im_ne_zero
      (by simp [hr0.ne', ne_of_gt (show 0 < z.im from hz.2)]))).differentiableWithinAt
  rw [← hsad] at hdef
  have hcos : ∀ n : ℤ, Real.cos (Real.pi * (n + 1 / 2)) = 0 := fun n => by
    rw [mul_add, mul_one_div, mul_comm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hrp : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine (hdef _ _ _ hl hu (by rw [← dist_eq]; exact hc) _ hG
    (Real.exp (r * ((shapePhase a (saddlePoint a)).re - δ / 2))) fun z hz hrz hy hor => ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ((hbd z (Or.inl hz)).2 hy ?_).trans (Real.exp_le_exp.2 ?_)
  · rcases hor with h' | h' | h'
    · exact Or.inl (hrη.trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg r)))
    · refine Or.inr ?_
      rw [h']
      convert hcos ((M : ℤ) + 1) using 3
      push_cast; simp only [id_eq]; field_simp; ring
    · refine Or.inr ?_
      rw [h']
      convert hcos ((N : ℤ) + 2) using 3
      push_cast; simp only [id_eq]; field_simp; ring
  · rw [hsad]
    rw [hrate xs ys] at hrz
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

/-- **The asymptotics in scaled variables.** -/
theorem IsShape.tendsto_unitarySixJ (ha : IsShape a) {j : ℕ → Fin 6 → ℚ}
    {T Q : ℕ → Fin 4 → ℕ} (h : ∀ᶠ r in atTop, IsLevelSums r (j r) (T r) (Q r))
    (hb : Tendsto (fun r => scaledShape r (j r)) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ (3 / 2 : ℝ) * unitarySixJ r (j r) -
      2 * Real.pi * (shapeGram a).det ^ (-1 / 4 : ℝ) *
        Real.cos (r * (action (scaledShape r (j r))).im + Real.pi / 4)) atTop (𝓝 0) := by
  obtain ⟨α, hα, hpre⟩ := ha.exists_prefactor h hb
  obtain ⟨w, δ, K₀, hδ, hlap, hsum⟩ := ha.exists_racahSum_eq h hb
  rw [mul_assoc (-(2 * Real.pi * I : ℂ)), ha.amplitude] at hlap
  set d := (shapeGram a).det ^ (-1 / 4 : ℝ)
  set h₀ := (shapePhase a (saddlePoint a)).re
  set b := fun r : ℕ => scaledShape r (j r)
  set E := fun r : ℕ => (√r : ℂ) * ∫ t in -w..w, integrand r (b r) (saddlePoint (b r) + t) *
    (exp (-(r * shapePhase (b r) (saddlePoint (b r)))) * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ))
  set Λ := -(2 * Real.pi * I : ℂ) * (2 * (d : ℂ) * exp (Real.pi / 4 * I))
  have hbs : ∀ᶠ r in atTop, IsShape (b r) :=
    hb.eventually (isOpen_setOf_isShape.mem_nhds ha)
  have hh : ∀ᶠ r in atTop, |(shapePhase (b r) (saddlePoint (b r))).re - h₀| ≤ δ / 2 := by
    have hc : ContinuousAt (fun b' => shapePhase b' (saddlePoint b')) a := by
      have hs := ha.continuousAt_saddlePoint
      have hoff := MarkConfig.offsets_mem ha.saddlePoint_mem_domain ha.saddlePoint_spec.im_pos
      refine ((continuousAt_const.mul hs).sub (tendsto_finsetSum _ fun i _ => ?_)).sub
        (tendsto_finsetSum _ fun i _ => ?_)
      · exact (hasDerivAt_sinPotential (hoff i).1.1 (hoff i).1.2).continuousAt.comp
          (f := fun b' => saddlePoint b' - (markTau b' i : ℂ)) (x := a)
          (by fin_cases i <;> simp only [markTau] <;> fun_prop)
      · exact (hasDerivAt_sinPotential (hoff i).2.1 (hoff i).2.2).continuousAt.comp
          (f := fun b' => (markKappa b' i : ℂ) - saddlePoint b') (x := a)
          (by fin_cases i <;> simp only [markKappa] <;> fun_prop)
    filter_upwards [(Metric.tendsto_nhds.1 (((continuous_re.continuousAt.comp hc)).tendsto.comp hb))
      (δ / 2) (half_pos hδ)] with r hr
    rw [Real.dist_eq] at hr
    exact hr.le
  have hlim : Tendsto (fun r : ℕ => ‖(α r : ℂ) * E r - Λ‖ / 2 +
      16 * Real.pi ^ 8 * K₀ * Real.exp (-(r * (δ / 2)))) atTop (𝓝 0) := by
    have h1 := (((continuous_ofReal.tendsto (1 : ℝ)).comp hα).mul hlap).sub_const Λ |>.norm.div_const 2
    rw [ofReal_one, one_mul, sub_self, norm_zero, zero_div] at h1
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hδ))).const_mul
        (16 * Real.pi ^ 8 * K₀))
    simpa [Function.comp_def] using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h, hbs, hh, hpre, hsum, hα.eventually (eventually_lt_nhds one_lt_two),
    hα.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_gt_atTop 0]
    with r hr hs hhr hA ⟨U, hU, hUW⟩ hα2 hα0 hr0
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
  set s := b r
  set φ := shapePhase s (saddlePoint s)
  set W := ∫ t in -w..w, integrand r s (saddlePoint s + t)
  set ex := Real.exp (r * ((triangleRate s).re - Real.log 2))
  set q := √(r : ℝ)
  have hq2 : q ^ 2 = r := Real.sq_sqrt hrp.le
  have hq : 0 < q := Real.sqrt_pos.2 hrp
  have h32 : (r : ℝ) ^ (3 / 2 : ℝ) = r * q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrp, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  -- the symbol
  have hJ : unitarySixJ r (j r) = α r * (8 * Real.pi ^ 9 / (r : ℝ) ^ 6) * ex *
      (-(r / Real.pi) * U.im) := by
    have := hr.unitarySixJ_eq
    rw [hU, hA, ← ofReal_mul] at this
    exact_mod_cast this
  -- the window
  have hE : E r = (q : ℂ) * W * (exp (-(r * φ)) * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ)) := by
    simp only [E, W, s, q, intervalIntegral.integral_mul_const]
    rw [mul_assoc]
  have hex : (ex : ℂ) = exp (r * action s) * exp (-(r * φ)) := by
    have e : action s = φ - Real.log 2 + triangleRate s := rfl
    rw [← exp_add, e]
    simp only [ex, ofReal_exp, ofReal_mul, ofReal_sub, ofReal_natCast, hs.ofReal_triangleRate]
    ring_nf
  have hexW : (ex : ℂ) * W * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ) * q = exp (r * action s) * E r := by
    rw [hE, hex]
    ring
  have hnorm : ‖exp ((r : ℂ) * action s)‖ = 1 := by
    rw [norm_exp]
    simp [hs.action_re]
  -- the target
  have htarget : 2 * Real.pi * d * Real.cos (r * (action s).im + Real.pi / 4) =
      -(exp (r * action s) * Λ).im / 2 := by
    have e : exp ((r : ℂ) * action s) * exp (Real.pi / 4 * I) =
        exp (((r * (action s).im + Real.pi / 4 : ℝ) : ℂ) * I) := by
      rw [← exp_add]
      congr 1
      apply Complex.ext <;> simp [hs.action_re]
    rw [show exp ((r : ℂ) * action s) * Λ = ((-(4 * Real.pi * d) : ℝ) : ℂ) *
      (I * (exp ((r : ℂ) * action s) * exp (Real.pi / 4 * I))) by
        simp only [Λ]; push_cast; ring, e, im_ofReal_mul, I_mul_im, exp_ofReal_mul_I_re]
    ring
  -- the difference
  have hsplit : (r : ℝ) ^ (3 / 2 : ℝ) * unitarySixJ r (j r) -
      2 * Real.pi * d * Real.cos (r * (action s).im + Real.pi / 4) =
      -(exp (r * action s) * ((α r : ℂ) * E r - Λ)).im / 2 -
        α r * (8 * Real.pi ^ 8) * ex * q / (r : ℝ) ^ 4 * (U - W).im := by
    have h2 : (exp (r * action s) * E r).im = ex * (2 * Real.pi ^ 2 / r) ^ 4 * q * W.im := by
      rw [← hexW, show (ex : ℂ) * W * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ) * q =
        ((ex * (2 * Real.pi ^ 2 / r) ^ 4 * q : ℝ) : ℂ) * W by push_cast; ring, im_ofReal_mul]
    rw [htarget, hJ, h32, mul_sub, mul_left_comm (exp (r * action s)) (α r : ℂ), sub_im,
      im_ofReal_mul, h2, sub_im]
    field_simp
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_two]
    gcongr
    exact (abs_im_le_norm _).trans (by rw [norm_mul, hnorm, one_mul])
  · have hq4 : q / (r : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      have : q ≤ r := by nlinarith
      exact this.trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num))
    have hexle : ex * Real.exp (r * (h₀ - δ)) ≤ Real.exp (-(r * (δ / 2))) := by
      simp only [ex]
      rw [hs.exp_rate_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (abs_le.1 hhr).1 hrp.le
      linarith
    have hK : 0 ≤ K₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hUW) (Real.exp_pos _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hα0,
      abs_of_pos (show 0 < ex from Real.exp_pos _), abs_of_pos hq,
      abs_of_pos (show (0 : ℝ) < (r : ℝ) ^ 4 by positivity),
      abs_of_pos (show (0 : ℝ) < 8 * Real.pi ^ 8 by positivity)]
    calc α r * (8 * Real.pi ^ 8) * ex * q / (r : ℝ) ^ 4 * |(U - W).im|
        = α r * (8 * Real.pi ^ 8) * ex * (q / (r : ℝ) ^ 4) * |(U - W).im| := by ring
      _ ≤ 2 * (8 * Real.pi ^ 8) * ex * 1 * (K₀ * Real.exp (r * (h₀ - δ))) := by
          have : 0 ≤ ex := (Real.exp_pos _).le
          gcongr
          exact (abs_im_le_norm _).trans hUW
      _ = 16 * Real.pi ^ 8 * K₀ * (ex * Real.exp (r * (h₀ - δ))) := by ring
      _ ≤ _ := by gcongr

end QuantumGroup.SixJAsymptotic
