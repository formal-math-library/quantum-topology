import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The critical value is imaginary

Its real part is constant on shapes and tends to zero along the regular shapes that shrink to a
point.
-/

noncomputable section

open Complex Filter Topology Matrix Tetrahedron

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The velocity of the path of shapes. -/
def shapeVelocity (a : Fin 6 → ℝ) (s : ℝ) (i : Fin 6) : ℝ :=
  -Real.cos (2 * Real.pi * a i) / Real.sqrt (1 - (s * Real.cos (2 * Real.pi * a i)) ^ 2) /
    (2 * Real.pi)

theorem hasDerivAt_shapePath (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (shapePath a) (shapeVelocity a s) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  obtain ⟨h1, h2⟩ := h.abs_mul_cos_lt_one hs i
  have := ((Real.hasDerivAt_arccos h1.ne' h2.ne).comp s
    ((hasDerivAt_id s).mul_const (Real.cos (2 * Real.pi * a i)))).div_const (2 * Real.pi)
  exact this.congr_deriv (by simp [shapeVelocity]; ring)

/-- The regular shapes. -/
theorem isShape_const {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 4) : IsShape fun _ => t := by
  have hc : 0 ≤ Real.cos (2 * Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc1 : Real.cos (2 * Real.pi * t) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
  refine ⟨fun _ => h0, fun _ => by linarith, ?_⟩
  have e : shapeGram (fun _ => t) = (1 - Real.cos (2 * Real.pi * t)) • (1 : Matrix _ _ ℝ) +
      Real.cos (2 * Real.pi * t) • vecMulVec (fun _ => 1) (star fun _ => 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shapeGram, edgeGram, vecMulVec]
  rw [e]
  exact (PosDef.one.smul (sub_pos.2 hc1)).add_posSemidef ((posSemidef_vecMulVec_self_star _).smul hc)

/-- The explicit point `exp (2 π i w)` for the regular shapes. -/
theorem saddleUnit_const {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 4) :
    saddleUnit (fun _ => t) =
      (3 * exp (2 * Real.pi * t * I) ^ 3 + 2 * exp (2 * Real.pi * t * I) ^ 4 +
        exp (2 * Real.pi * t * I) ^ 5) /
      ((3 + 3 * Real.cos (2 * Real.pi * t) +
        Real.sqrt ((1 - Real.cos (2 * Real.pi * t)) * (1 + 3 * Real.cos (2 * Real.pi * t))) : ℝ)) := by
  have h := isShape_const h0 h1
  have hc : 0 ≤ Real.cos (2 * Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  set c := Real.cos (2 * Real.pi * t) with hcdef
  set Z := exp (2 * Real.pi * t * I) with hZdef
  have hZ : Z ≠ 0 := exp_ne_zero _
  have hc1 : c ≤ 1 := Real.cos_le_one _
  set d := Real.sqrt ((1 - c) * (1 + 3 * c))
  have hdet : Real.sqrt (shapeGram fun _ : Fin 6 => t).det = (1 - c) * d := by
    rw [det_shapeGram]
    simp only [gramPoly]
    rw [show (1 : ℝ) - (c ^ 2 + c ^ 2 + c ^ 2 + c ^ 2 + c ^ 2 + c ^ 2) +
      (c ^ 2 * c ^ 2 + c ^ 2 * c ^ 2 + c ^ 2 * c ^ 2) +
      2 * (c * c * c + c * c * c + c * c * c + c * c * c) -
      2 * (c * c * c * c + c * c * c * c + c * c * c * c) =
      (1 - c) ^ 2 * ((1 - c) * (1 + 3 * c)) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith)]
  have hden : ((3 + 3 * c + d : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by have := Real.sqrt_nonneg ((1 - c) * (1 + 3 * c)); linarith)
  have hcZ : (c : ℂ) = (Z + Z⁻¹) / 2 := (shapeUnit_add_inv (fun _ => t) 0).symm
  have hD := h.denominator_ne_zero
  rw [hdet] at hD
  rw [saddleUnit, hdet, ← markSum_inv_shapeUnit, div_eq_div_iff hD hden]
  simp only [markSum, markPairs, Fin.prod_univ_six, Pi.inv_apply, shapeUnit, ← hZdef]
  push_cast
  rw [hcZ]
  field_simp
  ring

/-- The saddles of the regular shapes tend to zero. -/
theorem tendsto_saddlePoint_const :
    Tendsto (fun t : ℝ => saddlePoint fun _ => t) (𝓝[>] 0) (𝓝 0) := by
  set F := fun t : ℝ => (3 * exp (2 * Real.pi * t * I) ^ 3 + 2 * exp (2 * Real.pi * t * I) ^ 4 +
        exp (2 * Real.pi * t * I) ^ 5) /
      ((3 + 3 * Real.cos (2 * Real.pi * t) +
        Real.sqrt ((1 - Real.cos (2 * Real.pi * t)) * (1 + 3 * Real.cos (2 * Real.pi * t))) : ℝ) : ℂ)
  have hF0 : F 0 = 1 := by simp [F]; norm_num
  have hF : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have hlog : Tendsto (fun t => log (F t) / (2 * Real.pi * I)) (𝓝[>] 0) (𝓝 0) := by
    have := ((hF.clog (by rw [hF0]; exact one_mem_slitPlane)).div_const (2 * Real.pi * I)).tendsto
    rw [hF0, log_one, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlog.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with t ⟨h0, h1⟩
  have h := isShape_const h0 (show t ≤ 1 / 4 by linarith)
  have hspec := h.saddlePoint_spec
  set w := saddlePoint fun _ : Fin 6 => t
  have hu : exp (2 * Real.pi * w * I) = F t :=
    h.exp_saddlePoint.trans (saddleUnit_const h0 (by linarith))
  obtain ⟨i, hi⟩ := hspec.left
  obtain ⟨j, hj⟩ := hspec.right
  have hx0 : 0 < w.re := lt_trans (h.markTau_pos i).1 hi
  have hx1 : w.re < 1 := lt_of_lt_of_le hj (by
    fin_cases j <;> simp [markKappa] <;> linarith)
  have hpos : 0 < (F t).im := by
    have hs : ∀ n : ℕ, 0 < n → n ≤ 5 → 0 < (exp (2 * Real.pi * t * I) ^ n).im := fun n hn hn5 => by
      rw [← exp_nat_mul, exp_im]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;> simp
      · positivity
      · have : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
        calc (n : ℝ) * (2 * Real.pi * t) ≤ 5 * (2 * Real.pi * t) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ < Real.pi := by nlinarith [Real.pi_pos]
    simp only [F, div_ofReal_im, add_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    refine div_pos ?_ ?_
    · linarith [hs 3 (by norm_num) (by norm_num), hs 4 (by norm_num) (by norm_num),
        hs 5 (by norm_num) (by norm_num)]
    · have h3 := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi * t)
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have := Real.sqrt_nonneg
        ((1 - Real.cos (2 * Real.pi * t)) * (1 + 3 * Real.cos (2 * Real.pi * t)))
      linarith
  rw [← hu, exp_im] at hpos
  simp at hpos
  have hhalf : w.re < 1 / 2 := by
    by_contra hc
    push Not at hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * w.re - Real.pi)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at this
    nlinarith [pos_of_mul_pos_right hpos (Real.exp_pos _).le]
  rw [← hu, log_exp (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos])]
  field_simp

/-- The real part of the critical value is constant along a curve of shapes. -/
theorem action_re_eq {γ : ℝ → Fin 6 → ℝ} {γ' : ℝ → Fin 6 → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hs : ∀ s ∈ Set.Icc p q, IsShape (γ s)) (hd : ∀ s ∈ Set.Icc p q, HasDerivAt γ (γ' s) s) :
    (action (γ q)).re = (action (γ p)).re := by
  have hder : ∀ s ∈ Set.Icc p q, HasDerivAt (fun s => (action (γ s)).re) 0 s := fun s h =>
    (reCLM.hasFDerivAt.comp_hasDerivAt s ((hs s h).hasDerivAt_action (hd s h))).congr_deriv
      (by simp)
  exact constant_of_has_deriv_right_zero (fun s h => (hder s h).continuousAt.continuousWithinAt)
    (fun s h => (hder s (Set.Ico_subset_Icc_self h)).hasDerivWithinAt) q ⟨hpq, le_rfl⟩

/-- Along the shrinking regular shapes the real part tends to zero. -/
theorem tendsto_action_re_const :
    Tendsto (fun t : ℝ => (action fun _ => t).re) (𝓝[>] 0) (𝓝 0) := by
  have hw := tendsto_saddlePoint_const
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : ∀ f : ℝ → ℂ, Tendsto f (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun t => sinRate (f t)) (𝓝[>] 0) (𝓝 0) := fun f hf => by
    have h0 : sinRate 0 = 0 := by simp [sinRate, sinPotential, sincPrim, sinPrimTerm]
    have hc := continuousOn_sinRate.continuousAt (isOpen_unitStrip.mem_nhds
      (show (0 : ℂ) ∈ unitStrip by simp [unitStrip]))
    simpa [h0, Function.comp_def] using hc.tendsto.comp hf
  have hlin : ∀ k : ℝ, Tendsto (fun t : ℝ => ((k * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := fun k => by
    exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp (by simpa using ht.const_mul k)
  have h1 := hR _ (show Tendsto (fun t : ℝ => (saddlePoint fun _ => t) - ((3 * t : ℝ) : ℂ))
    (𝓝[>] 0) (𝓝 0) by simpa using hw.sub (hlin 3))
  have h2 := hR _ (show Tendsto (fun t : ℝ => ((4 * t : ℝ) : ℂ) - saddlePoint fun _ => t)
    (𝓝[>] 0) (𝓝 0) by simpa using (hlin 4).sub hw)
  have h3 := hR _ hw
  have h4 := hR _ (show Tendsto (fun t : ℝ => ((t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) by simpa using hlin 1)
  have h5 := hR _ (hlin 3)
  have him : Tendsto (fun t : ℝ => (saddlePoint fun _ => t).im) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_im.tendsto (0 : ℂ)).comp hw
  have hlim := (((((him.const_mul (-Real.pi)).sub (h1.const_mul 4)).sub (h2.const_mul 3)).add
    h3).add (h4.const_mul 6)).sub (h5.const_mul 2)
  simp only [mul_zero, sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ⟨h0, h1⟩
  have h := isShape_const h0 h1.le
  have hspec := h.saddlePoint_spec
  obtain ⟨i, hi⟩ := hspec.left
  obtain ⟨j, hj⟩ := hspec.right
  have hτ : ∀ i, markTau (fun _ => t) i = 3 * t := fun i => by
    fin_cases i <;> simp [markTau] <;> ring
  have hκ : ∀ b, markKappa (fun _ => t) b = if b = 3 then 1 else 4 * t := fun b => by
    fin_cases b <;> simp [markKappa] <;> ring
  set w := saddlePoint fun _ : Fin 6 => t with hwdef
  have hx1 : w.re < 1 := lt_of_lt_of_le hj (by rw [hκ]; split <;> linarith)
  have hx0 : 0 < w.re := lt_trans (by rw [hτ]; positivity) hi
  have hm : ∀ b : Fin 3, (if b.castSucc = (3 : Fin 4) then (1 : ℝ) else 4 * t) - 3 * t = t := fun b => by
    rw [if_neg (by simp [Fin.ext_iff]; omega)]; ring
  have hrefl := sinRate_one_sub hx0 hx1 hspec.im_pos.le
  simp only [action, triangleRate, ← hwdef, hτ, hκ, hm, Fin.sum_univ_four, Fin.sum_univ_three,
    sub_re, add_re, div_ofNat_re, ofReal_re, mul_re, mul_im, ofReal_im, I_re, I_im]
  simp only [sinRate] at hrefl ⊢
  simp
  linarith

/-- **The critical value is imaginary.** -/
theorem IsShape.action_re (h : IsShape a) : (action a).re = 0 := by
  have e1 : (action a).re = (action baseShape).re := by
    conv_lhs => rw [← h.shapePath_one]
    rw [action_re_eq zero_le_one (fun s hs => h.shapePath_mem hs)
      (fun s hs => hasDerivAt_shapePath h hs), shapePath_zero]
  rw [e1]
  refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) tendsto_action_re_const
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ⟨h0, h1⟩
  exact action_re_eq (γ := fun s _ => s) (γ' := fun _ _ => 1) h1.le
    (fun s hs => isShape_const (h0.trans_le hs.1) hs.2)
    (fun s _ => hasDerivAt_pi.2 fun _ => hasDerivAt_id s)

end QuantumGroup.SixJAsymptotic
