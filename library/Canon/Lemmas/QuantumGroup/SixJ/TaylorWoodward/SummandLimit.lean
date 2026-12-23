import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.LocalAsymptotic
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.PhaseExpansion
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SummandBound
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Action

/-!
# The asymptotic values of the integrand and of the triangle coefficients

Near the saddle the integrand is `-2 π i (r / 2π²)⁴ exp (r phase - kappaLog / 2) (1 + o(1))`, and
the products of sines of the triangle coefficients are `16 r⁴ exp (2 r triangleRate) (1 + o(1))`.
-/

noncomputable section

open Complex Filter Topology Set SixJ

namespace QuantumGroup.SixJAsymptotic

/-- High above the axis `π / sin (π z)` is `-2 π i exp (π i z)`. -/
theorem tendsto_pi_div_sin {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i => (z i).im) l atTop) :
    Tendsto (fun i => (Real.pi : ℂ) / sin (Real.pi * z i) * exp (-(Real.pi * I * z i))) l
      (𝓝 (-(2 * Real.pi * I))) := by
  have hE : Tendsto (fun i => exp (2 * Real.pi * I * z i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => Real.exp (-(z i).im)) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hz)
    filter_upwards [hz.eventually_ge_atTop 0] with i hi
    rw [norm_exp, Real.exp_le_exp]
    simp
    nlinarith [Real.pi_gt_three]
  have hlim := (tendsto_const_nhds (x := -(2 * Real.pi * I : ℂ))).div (hE.const_sub 1)
    (by simp)
  rw [sub_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hz.eventually_gt_atTop 0] with i hi
  have hs := sin_pi_mul_ne_zero_of_im_ne_zero (z := z i) hi.ne'
  set θ := (Real.pi : ℂ) * z i
  have h2 : exp (2 * Real.pi * I * z i) = exp (θ * I) * exp (θ * I) := by
    rw [← exp_add]; congr 1; simp only [θ]; ring
  have h3 : exp (-(Real.pi * I * z i)) = (exp (θ * I))⁻¹ := by
    rw [← exp_neg]; congr 1; simp only [θ]; ring
  have hne : 1 - exp (θ * I) * exp (θ * I) ≠ 0 := by
    intro hc
    refine hs ?_
    rw [Complex.sin, neg_mul, exp_neg]
    have := exp_ne_zero (θ * I)
    field_simp
    linear_combination I * hc
  simp only [Pi.div_apply]
  rw [h2, h3, Complex.sin]
  simp only [neg_mul, exp_neg]
  have := exp_ne_zero (θ * I)
  generalize exp (θ * I) = E at *
  field_simp
  linear_combination (-(1 - E ^ 2)⁻¹) * I_sq

variable {a : Fin 6 → ℝ}

/-- **The integrand near the saddle.** -/
theorem IsShape.tendsto_integrand (ha : IsShape a) {ι : Type*} {l : Filter ι} {r : ι → ℕ}
    {q : ι → (Fin 6 → ℝ) × ℂ} (hr : Tendsto r l atTop)
    (hq : Tendsto q l (𝓝 (a, saddlePoint a))) :
    Tendsto (fun i => integrand (r i) (q i).1 (q i).2 *
        exp (-(r i * shapePhase (q i).1 (q i).2)) *
        (((2 * Real.pi ^ 2 / r i) ^ 4 : ℝ) : ℂ)) l
      (𝓝 (-(2 * Real.pi * I) * exp (-kappaLog a / 2))) := by
  set w := saddlePoint a
  have hoff := MarkConfig.offsets_mem ha.saddlePoint_mem_domain ha.saddlePoint_spec.im_pos
  have hi := ha.saddlePoint_spec.im_pos
  have hτ : ∀ k, Tendsto (fun i => invGamma (r i) (r i * ((q i).2 - markTau (q i).1 k) + 1 / 2) *
      exp (r i * sinPotential ((q i).2 - markTau (q i).1 k)) *
        (√(2 * Real.pi ^ 2 / r i) : ℝ)) l (𝓝 1) := fun k => by
    have hv : Tendsto (fun i => (q i).2 - (markTau (q i).1 k : ℂ)) l (𝓝 (w - markTau a k)) :=
      ((show Continuous fun p : (Fin 6 → ℝ) × ℂ => p.2 - (markTau p.1 k : ℂ) by
        fin_cases k <;> simp only [markTau] <;> fun_prop).tendsto (a, w)).comp hq
    have := tendsto_invGamma_mul_exp hr hv (hoff k).1.1 (Or.inl (by simpa using hi.ne')) (1 / 2)
    simpa using this
  have hκ : ∀ k, Tendsto (fun i => invGamma (r i) (r i * ((markKappa (q i).1 k : ℂ) - (q i).2) + 1) *
      exp (r i * sinPotential ((markKappa (q i).1 k : ℂ) - (q i).2)) *
        (√(2 * Real.pi ^ 2 / r i) : ℝ)) l
      (𝓝 (exp (-(sinLog ((markKappa a k : ℂ) - w) / 2)))) := fun k => by
    have hv : Tendsto (fun i => (markKappa (q i).1 k : ℂ) - (q i).2) l
        (𝓝 ((markKappa a k : ℂ) - w)) :=
      ((show Continuous fun p : (Fin 6 → ℝ) × ℂ => (markKappa p.1 k : ℂ) - p.2 by
        fin_cases k <;> simp only [markKappa] <;> fun_prop).tendsto (a, w)).comp hq
    have := tendsto_invGamma_mul_exp hr hv (hoff k).2.1 (Or.inl (by simpa using hi.ne')) 1
    convert this using 3
    · push_cast; ring
    · congr 1; push_cast; ring
  have hz : Tendsto (fun i => ((r i : ℂ) * (q i).2).im) l atTop := by
    have := (tendsto_natCast_atTop_atTop.comp hr).atTop_mul_pos hi
      (((continuous_im.comp continuous_snd).tendsto (a, w)).comp hq)
    simpa [Function.comp_def] using this
  have h := ((tendsto_pi_div_sin hz).mul (tendsto_finsetProd Finset.univ fun k _ => hτ k)).mul
    (tendsto_finsetProd Finset.univ fun k _ => hκ k)
  have hlim : exp (-kappaLog a / 2) = ∏ k, exp (-(sinLog ((markKappa a k : ℂ) - w) / 2)) := by
    rw [← exp_sum, kappaLog, Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 1
    ring
  rw [hlim]
  simp only [Finset.prod_const_one, mul_one] at h
  refine h.congr fun i => ?_
  set R := r i
  set v := (q i).2
  set b := (q i).1
  have hp : (((2 * Real.pi ^ 2 / R) ^ 4 : ℝ) : ℂ) =
      ((√(2 * Real.pi ^ 2 / R) : ℝ) : ℂ) ^ 8 := by
    rw [← ofReal_pow]
    congr 1
    rw [show √(2 * Real.pi ^ 2 / R) ^ 8 = (√(2 * Real.pi ^ 2 / R) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by positivity)]
  rw [hp, integrand, summand, shapePhase, mul_sub, mul_sub, neg_sub, exp_sub, exp_sub,
    Finset.mul_sum, Finset.mul_sum, exp_sum, exp_sum, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    show (R : ℂ) * ((Real.pi : ℂ) * I * v) = Real.pi * I * (R * v) by ring, exp_neg]
  field_simp
  ring_nf

theorem ofReal_sinPotential {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ((sinPotential x).re : ℂ) = sinPotential x := by
  have h := (sinLog_conj (v := (x : ℂ))
    (show |(x : ℂ).re| < 1 by rw [ofReal_re, abs_of_pos h0]; exact h1)
    (Or.inl (by simpa using h0))).2
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_re.1 h.symm

/-- The triangle rate of a shape is real. -/
theorem IsShape.ofReal_triangleRate {b : Fin 6 → ℝ} (hb : IsShape b) :
    ((triangleRate b).re : ℂ) = triangleRate b := by
  have h1 : ∀ (c : Fin 3) i, ((sinPotential ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ)).re : ℂ) =
      sinPotential ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ) := fun c i =>
    ofReal_sinPotential (sub_pos.2 (hb.marks.lt i c.castSucc))
      (sub_lt_iff_lt_add'.2 (hb.marks.lt_add_one i c.castSucc))
  have h2 : ∀ i, ((sinPotential (markTau b i : ℂ)).re : ℂ) = sinPotential (markTau b i : ℂ) :=
    fun i => ofReal_sinPotential (hb.markTau_pos i).1 (hb.markTau_pos i).2
  have hre : (triangleRate b).re = (∑ c : Fin 3, ∑ i,
      (sinPotential ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ)).re -
      ∑ i, (sinPotential (markTau b i : ℂ)).re) / 2 := by
    simp [triangleRate, re_sum]
  rw [hre, triangleRate]
  push_cast [h1, h2]
  simp only [← ofReal_sub, h1]

/-- **The triangle coefficients.** -/
theorem IsShape.tendsto_triangleSines (ha : IsShape a) {j : ℕ → Fin 6 → ℚ}
    {T Q : ℕ → Fin 4 → ℕ} (h : ∀ᶠ r in atTop, IsLevelSums r (j r) (T r) (Q r))
    (hb : Tendsto (fun r => scaledShape r (j r)) atTop (𝓝 a)) :
    Tendsto (fun r : ℕ => triangleSines r (T r) (Q r) / (16 * (r : ℝ) ^ 4) *
      Real.exp (-(2 * r * (triangleRate (scaledShape r (j r))).re))) atTop (𝓝 1) := by
  let f : ℕ → ℂ → ℂ := fun r v => invGamma r (r * v + 1 / 2) * exp (r * sinPotential v) *
    (√(2 * Real.pi ^ 2 / r) : ℝ)
  have hf : ∀ (v : ℕ → ℝ) (v₀ : ℝ), Tendsto v atTop (𝓝 v₀) → 0 < v₀ → v₀ < 1 →
      Tendsto (fun r : ℕ => f r (v r)) atTop (𝓝 1) := fun v v₀ hv h0 h1 => by
    have := tendsto_invGamma_mul_exp (r := fun r : ℕ => r) (v := fun r => (v r : ℂ)) tendsto_id
      ((continuous_ofReal.tendsto v₀).comp hv)
      (show |(v₀ : ℂ).re| < 1 by rw [ofReal_re, abs_of_pos h0]; exact h1)
      (Or.inr (by simpa using h0)) (1 / 2)
    simpa [f] using this
  have hcτ : ∀ i, Continuous fun b : Fin 6 → ℝ => markTau b i := fun i => by
    fin_cases i <;> simp only [markTau] <;> fun_prop
  have hcκ : ∀ i, Continuous fun b : Fin 6 → ℝ => markKappa b i := fun i => by
    fin_cases i <;> simp only [markKappa] <;> fun_prop
  have hAτ : ∀ i, Tendsto (fun r : ℕ => f r ((markTau (scaledShape r (j r)) i : ℝ) : ℂ)) atTop
      (𝓝 1) := fun i => hf _ _ (((hcτ i).tendsto a).comp hb) (ha.markTau_pos i).1 (ha.markTau_pos i).2
  have hAκ : ∀ i (c : Fin 3), Tendsto (fun r : ℕ => f r ((markKappa (scaledShape r (j r)) c.castSucc -
      markTau (scaledShape r (j r)) i : ℝ) : ℂ)) atTop (𝓝 1) := fun i c =>
    hf _ _ ((((hcκ c.castSucc).sub (hcτ i)).tendsto a).comp hb)
      (sub_pos.2 (ha.marks.lt i c.castSucc)) (sub_lt_iff_lt_add'.2 (ha.marks.lt_add_one i c.castSucc))
  have hlim := (tendsto_finsetProd Finset.univ fun i _ => hAτ i).div
    (tendsto_finsetProd Finset.univ fun i _ => tendsto_finsetProd Finset.univ fun c _ => hAκ i c)
    (by simp)
  simp only [Finset.prod_const_one, div_one] at hlim
  have hre := (continuous_re.tendsto _).comp hlim
  rw [one_re] at hre
  refine hre.congr' ?_
  have htop : ∀ i, ∀ᶠ r : ℕ in atTop, 1 < (r : ℝ) * (1 - markTau (scaledShape r (j r)) i) :=
    fun i => (tendsto_natCast_atTop_atTop.atTop_mul_pos (sub_pos.2 (ha.markTau_pos i).2)
      (((hcτ i).tendsto a).comp hb |>.const_sub 1)).eventually_gt_atTop 1
  filter_upwards [h, hb.eventually (isOpen_setOf_isShape.mem_nhds ha : ∀ᶠ b in 𝓝 a, IsShape b),
    eventually_gt_atTop 0, eventually_all.2 htop] with r hr hbs hr0 hgt
  set b := scaledShape r (j r)
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
  have hval : ∀ n, n + 1 < r → (sineProd r n : ℂ) = r / Real.pi / invGamma r (n + 1) := fun n hn => by
    have e := invGamma_natCast_add_one hn
    have hne : invGamma r ((n : ℂ) + 1) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e
      exact (div_ne_zero (Nat.cast_ne_zero.2 hr0.ne') (ofReal_ne_zero.2 Real.pi_ne_zero)) e.symm
    rw [eq_div_iff hne, mul_comm, e]
  have hT : ∀ i, (sineProd r (T r i + 1) : ℂ) =
      r / Real.pi / invGamma r (r * (markTau b i : ℂ) + 1 / 2) := fun i => by
    have h1 : T r i + 1 + 1 < r := by
      have := hr.mul_markTau i
      have hlt := hgt i
      rw [mul_sub, mul_one] at hlt
      have h2 : ((T r i + 1 + 1 : ℕ) : ℝ) < r := by push_cast; linarith
      exact_mod_cast h2
    rw [hval _ h1]
    have : (r : ℂ) * markTau b i = T r i + 3 / 2 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (hr.mul_markTau i)
    rw [this]
    push_cast; ring_nf
  have hQ : ∀ i (c : Fin 3), (sineProd r (Q r c.castSucc - T r i) : ℂ) =
      r / Real.pi / invGamma r (r * ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ) + 1 / 2) :=
    fun i c => by
    have h1 : Q r c.castSucc - T r i + 1 < r := by
      have := hr.le_add i c.castSucc; have := hr.two_le; omega
    rw [hval _ h1]
    have : (r : ℂ) * ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ) =
        (Q r c.castSucc : ℂ) - T r i + 1 / 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (show (r : ℝ) * (markKappa b c.castSucc - markTau b i) =
        (Q r c.castSucc : ℝ) - T r i + 1 / 2 by
          rw [mul_sub, hr.mul_markKappa, hr.mul_markTau]; ring)
      simpa using this
    rw [this, Nat.cast_sub (hr.le i _)]
    ring_nf
  have key : ((triangleSines r (T r) (Q r) / (16 * (r : ℝ) ^ 4) *
      Real.exp (-(2 * r * (triangleRate b).re)) : ℝ) : ℂ) =
      (∏ i, f r (markTau b i)) / ∏ i, ∏ c : Fin 3,
        f r ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ) := by
    set s : ℂ := ((√(2 * Real.pi ^ 2 / r) : ℝ) : ℂ)
    have hs : s ^ 8 * ((r : ℂ) / Real.pi) ^ 8 = 16 * (r : ℂ) ^ 4 := by
      have h8 : √(2 * Real.pi ^ 2 / r) ^ 8 * ((r : ℝ) / Real.pi) ^ 8 = 16 * (r : ℝ) ^ 4 := by
        rw [show √(2 * Real.pi ^ 2 / r) ^ 8 = (√(2 * Real.pi ^ 2 / r) ^ 2) ^ 4 by ring,
          Real.sq_sqrt (by positivity)]
        field_simp
        ring
      simpa [s] using congrArg (fun x : ℝ => (x : ℂ)) h8
    have hexp : exp (-(2 * r * triangleRate b)) = (∏ i, exp (r * sinPotential (markTau b i : ℂ))) /
        ∏ i, ∏ c : Fin 3, exp (r * sinPotential ((markKappa b c.castSucc - markTau b i : ℝ) : ℂ)) := by
      simp only [← exp_sum]
      rw [← exp_sub, triangleRate, Finset.sum_comm]
      congr 1
      simp only [← Finset.mul_sum]
      ring
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hs0 : s ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    rw [ofReal_mul, ofReal_exp]
    push_cast [triangleSines]
    rw [hbs.ofReal_triangleRate, hexp, ← hs]
    simp only [f, hT, hQ, ofReal_sub, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((√(2 * Real.pi ^ 2 / r) : ℝ) : ℂ) = s from rfl]
    field_simp
    ring_nf
  simp only [Function.comp_apply, Pi.div_apply]
  rw [← key, ofReal_re]

end QuantumGroup.SixJAsymptotic
