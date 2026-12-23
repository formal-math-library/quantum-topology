/-
Exact solutions near ends with many sheets change slowly along the sheets.
-/
import Canon.Lemmas.Calculus.HalfSpaceExtension
import Canon.Lemmas.SeibergWitten.VortexEnd.AlongPlanes
import Canon.Lemmas.SeibergWitten.VortexEnd.SlopeBounds
import Canon.Lemmas.SeibergWitten.VortexEnd.SolutionNorm

/-!
# Exact solutions along the sheets

Near an end with many sheets we consider a section `P exp g` that satisfies the curvature equation,
where `g` is close to the potentials of the polynomials `P b`. Its first derivatives are of order
`ρ`, but the derivatives of `g` along the planes that follow the sheets are bounded.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_abs_along_le`: the bounds.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial SeibergWitten.PlaneVortex Topology
open scoped ContDiff

namespace SeibergWitten.VortexEnd

variable {κ τ θ S₀ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- An exponential bound in terms of the length. -/
private theorem exp_neg_le {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    Real.exp (-(c * (ρ / 4))) ≤ 4 / c / ρ := by
  have h1 := Real.add_one_le_exp (c * (ρ / 4))
  rw [Real.exp_neg, div_div, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

/-- **Exact solutions change slowly along the sheets.** -/
theorem IsSheets.exists_abs_along_le (ha : IsSheets τ θ S₀ a) (hτ : 0 < τ) (hκ : 0 < κ) :
    ∃ C ε S₁ ρ₀ : ℝ, 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ (ρ S : ℝ) (g : ℂ → ℂ → ℝ) (G : ℂ × ℂ → ℝ), ρ₀ ≤ ρ →
      S₁ ≤ S → IsNearPotential κ ρ τ θ S ε (sheetPolynomial ρ a) g →
      (∀ b w : ℂ, S < b.re → Δ (fun c => g c w) b + ρ ^ 2 * Δ (g b) w =
        κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a) g b w‖ ^ 2 - 1)) →
      G = (fun q => g q.1 (ρ * q.2)) → ∀ p : ℂ × ℂ, S + 1 < p.1.re →
        ‖endSection (sheetPolynomial ρ a) g p.1 (ρ * p.2)‖ ^ 2 ≤ 1 + C / ρ ∧
        ‖fderiv ℝ G p‖ ≤ C * ρ ∧ ‖iteratedFDeriv ℝ 2 G p‖ ≤ C * ρ ^ 2 ∧
        ∀ β : ℂ, ‖β‖ ≤ 1 → |fderiv ℝ G p (β, β * sheetSlope ρ a p.1 p.2)| ≤ C ∧
          ‖fderiv ℝ (fun q => fderiv ℝ G q (β, β * sheetSlope ρ a q.1 q.2)) p‖ ≤ C * ρ := by
  obtain ⟨δ₀, hδ₀, h₁⟩ := exists_abs_fderiv_slope_le hκ m
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := exists_norm_sq_mul_exp_le hκ
  obtain ⟨C₃, S₃, hS₃, h₃⟩ := ha.exists_norm_sheetSlope_le hτ
  obtain ⟨μ, s, hμ, hs, h₄⟩ := ha.exists_isSlow hτ 2 (lt_min hδ₀ one_pos) one_pos
  obtain ⟨A₁, hA₁⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m one_ne_zero
  obtain ⟨A₂, hA₂⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m two_ne_zero
  obtain ⟨N, hNd⟩ : ∃ N, N = 1 + (|A₁| + |A₂|) := ⟨_, rfl⟩
  have hN : 0 ≤ N := by
    rw [hNd]
    positivity
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := h₁ N hN
  refine ⟨N + C₂ * (Real.exp 1 ^ 2 * (4 / c₂)) + C₁ * (|C₃| + 4 / c₁), 1, max S₃ (s + 1), 4,
    one_pos, hS₃.trans (le_max_left _ _), fun ρ S g G hρ hS hg hgΔ hG p hp => ?_⟩
  rw [max_le_iff] at hS
  have hρ0 : 0 < ρ := by linarith
  have hdiv (c : ℂ) : c / ρ = ρ⁻¹ • c := by rw [real_smul, ofReal_inv, div_eq_inv_mul]
  -- smooth functions on the whole space
  obtain ⟨f, hf, hfg⟩ := hg.contDiffOn.exists_contDiff_of_lt (reCLM.comp (.fst ℝ ℂ ℂ))
    (by linarith : S < S + 1 / 4)
  obtain ⟨σ, hσ, hσs⟩ := (ha.contDiffOn_sheetSlope hρ0).exists_contDiff_of_lt
    (reCLM.comp (.fst ℝ ℂ ℂ)) (by linarith : S₀ < S + 1 / 4)
  obtain ⟨δ, hA, hδ, -, -⟩ := h₄ ρ (by linarith)
  set A : Fin m → ℂ → ℂ := fun i => scaledSheet ρ s (a i) with hAd
  obtain ⟨T, hT⟩ : ∃ T, T = ρ * (S + 1 / 4) := ⟨_, rfl⟩
  have hTS {q : ℂ × ℂ} (hq : T < q.1.re) : S + 1 / 4 < (ρ⁻¹ • q.1).re := by
    rw [real_smul, re_ofReal_mul, lt_inv_mul_iff₀ hρ0, ← hT]
    exact hq
  have hTo : IsOpen {q : ℂ × ℂ | T < q.1.re} :=
    isOpen_lt continuous_const (continuous_re.comp continuous_fst)
  have hAa {q : ℂ × ℂ} (hq : T < q.1.re) (i : Fin m) : A i q.1 = ρ * a i (ρ⁻¹ • q.1) := by
    rw [hAd]
    exact (congrArg (ρ • ·) (cutSheet_of_add_one_le _ (by linarith [hTS hq]))).trans (real_smul ..)
  obtain ⟨F, hFd⟩ : ∃ F : ℂ × ℂ → ℝ, F = fun q => f (ρ⁻¹ • q.1, q.2) := ⟨_, rfl⟩
  have hF : ContDiff ℝ ∞ F := by
    rw [hFd]
    exact hf.comp ((contDiff_fst.const_smul _).prodMk contDiff_snd)
  have hFg {q : ℂ × ℂ} (hq : T < q.1.re) : F q = g (ρ⁻¹ • q.1) q.2 := by
    rw [hFd]
    exact hfg (ρ⁻¹ • q.1, q.2) (hTS hq).le
  have hAP {q : ℂ × ℂ} (hq : T < q.1.re) :
      ∏ i, (X - C (A i q.1)) = sheetPolynomial ρ a (ρ⁻¹ • q.1) :=
    Finset.prod_congr rfl fun i _ => by rw [hAa hq]
  have hFu (n : ℕ) (hn : n ≤ 2) {q : ℂ × ℂ} (hq : T < q.1.re) :
      ‖iteratedFDeriv ℝ n (fun p => F p - familyPotential κ A p) q‖ ≤ 1 := by
    have h5 := hg.norm_le n (ρ⁻¹ • q.1) q.2 hn (by linarith [hTS hq])
    have h6 : ((ρ : ℂ) * (ρ⁻¹ • q.1), q.2) = q := Prod.ext (by
      rw [real_smul, ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hρ0.ne')]) rfl
    have h7 : (fun p : ℂ × ℂ => g (p.1 / ρ) p.2 - potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2)
        =ᶠ[𝓝 q] fun p => F p - familyPotential κ A p := by
      filter_upwards [hTo.mem_nhds hq] with p hp
      rw [hFg hp, familyPotential, hAP hp, hdiv]
    rwa [h6, (h7.iteratedFDeriv ℝ n).self_of_nhds] at h5
  have hE {q : ℂ × ℂ} (hq : T < q.1.re) :
      ‖endSection (sheetPolynomial ρ a) g (ρ⁻¹ • q.1) q.2‖ ^ 2 =
        ‖∏ i, (q.2 - A i q.1)‖ ^ 2 * Real.exp (2 * F q) := by
    rw [endSection, norm_mul_exp_sq, ← hAP hq, hFg hq]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
  have hFΔ {q : ℂ × ℂ} (hq : T < q.1.re) :
      Δ (fun c => F (c, q.2)) q.1 + Δ (fun w => F (q.1, w)) q.2 =
        κ * (‖∏ i, (q.2 - A i q.1)‖ ^ 2 * Real.exp (2 * F q) - 1) := by
    have h5 : Δ (fun c => F (c, q.2)) q.1 = ρ⁻¹ ^ 2 * Δ (fun c => g c q.2) (ρ⁻¹ • q.1) := by
      rw [hFd]
      refine (LaplacianDecay.laplacian_comp_smul (f := fun c => f (c, q.2)) ((contDiff_infty.1 hf
        2).comp (contDiff_id.prodMk contDiff_const)) ρ⁻¹ q.1).trans (congrArg (ρ⁻¹ ^ 2 * ·) ?_)
      refine (laplacian_congr_nhds ?_).eq_of_nhds
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (hTS hq)] with c hc
      exact hfg (c, q.2) (le_of_lt hc)
    have h6 : (fun w => F (q.1, w)) = g (ρ⁻¹ • q.1) := funext fun w => hFg (q := (q.1, w)) hq
    have h7 := hgΔ (ρ⁻¹ • q.1) q.2 (by linarith [hTS hq])
    rw [hE hq] at h7
    have h9 : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow]
    rw [h5, h6]
    linear_combination ρ⁻¹ ^ 2 * h7 - (Δ (g (ρ⁻¹ • q.1)) q.2 -
      κ * (‖∏ i, (q.2 - A i q.1)‖ ^ 2 * Real.exp (2 * F q) - 1)) * h9
  have hFN {q : ℂ × ℂ} (hq : T < q.1.re) : |F q - familyPotential κ A q| ≤ 1 ∧
      ‖fderiv ℝ F q‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 F q‖ ≤ N := by
    have hu := contDiff_familyPotential hκ hA.contDiff
    have h5 (n : ℕ) : iteratedFDeriv ℝ n F q =
        iteratedFDeriv ℝ n (fun p => F p - familyPotential κ A p) q +
          iteratedFDeriv ℝ n (familyPotential κ A) q := by
      rw [← fun_iteratedFDeriv_add_apply (contDiff_infty.1 (hF.sub hu) n).contDiffAt
        (contDiff_infty.1 hu n).contDiffAt]
      simp only [sub_add_cancel]
    have h6 (i : Fin m) (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ 2) : ‖iteratedFDeriv ℝ j (A i) q.1‖ ≤ 1 :=
      (hA.norm_le i j q.1 hj hj2).trans
        (pow_le_one₀ (hδ q.1).1.le ((hδ q.1).2.trans (min_le_right _ _)))
    refine ⟨?_, ?_, ?_⟩
    · have h7 := hFu 0 zero_le_two hq
      rwa [norm_iteratedFDeriv_zero] at h7
    · rw [← norm_iteratedFDeriv_one, h5]
      refine (norm_add_le _ _).trans ((add_le_add (hFu 1 one_le_two hq) (hA₁ hA.contDiff
        (fun i j hj hj1 => h6 i j hj (hj1.trans one_le_two)) q.2)).trans ?_)
      linarith [le_abs_self A₁, abs_nonneg A₂]
    · rw [h5]
      refine (norm_add_le _ _).trans ((add_le_add (hFu 2 le_rfl hq)
        (hA₂ hA.contDiff h6 q.2)).trans ?_)
      linarith [le_abs_self A₂, abs_nonneg A₁]
  obtain ⟨Sl, hSl⟩ : ∃ Sl : ℂ × ℂ → ℂ, Sl = fun q => σ (ρ⁻¹ • q) := ⟨_, rfl⟩
  have hSσ {q : ℂ × ℂ} (hq : T < q.1.re) : σ =ᶠ[𝓝 (ρ⁻¹ • q)] fun q => sheetSlope ρ a q.1 q.2 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_re.comp continuous_fst)).mem_nhds
      (hTS hq)] with p hp
    exact hσs p (le_of_lt hp)
  have hSN {q : ℂ × ℂ} (hq : T < q.1.re) {β : ℂ} (hβ : ‖β‖ ≤ 1) :
      ‖Sl q‖ ≤ 1 ∧ ‖fderiv ℝ Sl q‖ ≤ |C₃| / ρ ∧ ‖iteratedFDeriv ℝ 2 Sl q‖ ≤ |C₃| / ρ ∧
        ∀ i, ‖β * Sl q - fderiv ℝ (A i) q.1 β‖ ≤ |C₃| / ρ * (1 + ‖q.2 - A i q.1‖) := by
    have hb : S + 1 / 4 < (ρ⁻¹ • q.1).re := hTS hq
    obtain ⟨h5, h6, h7, h8, -⟩ := h₃ ρ (ρ⁻¹ • q) (fun q => sheetSlope ρ a q.1 q.2) (by linarith)
      (show S₃ < (ρ⁻¹ • q.1).re by linarith) rfl
    have h9 := (hSσ hq).eq_of_nhds
    beta_reduce at h5 h6 h9
    rw [← h9] at h5 h6
    rw [← (hSσ hq).fderiv_eq] at h7
    rw [← ((hSσ hq).iteratedFDeriv ℝ 2).self_of_nhds] at h8
    have h10 (n : ℕ) :
        ‖iteratedFDeriv ℝ n Sl q‖ = ρ⁻¹ ^ n * ‖iteratedFDeriv ℝ n σ (ρ⁻¹ • q)‖ := by
      rw [hSl, iteratedFDeriv_comp_const_smul _ (contDiff_infty.1 hσ n), norm_smul,
        Real.norm_of_nonneg (by positivity)]
    rw [hSl]
    refine ⟨h5, ?_, ?_, fun i => ?_⟩
    · rw [← hSl, ← norm_iteratedFDeriv_one, h10, norm_iteratedFDeriv_one, pow_one, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (h7.trans (le_abs_self _)) (by positivity)
    · rw [← hSl, h10]
      calc _ ≤ ρ⁻¹ ^ 2 * (|C₃| * ρ) := mul_le_mul_of_nonneg_left
            (h8.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hρ0.le)) (by positivity)
        _ = |C₃| / ρ := by field_simp
    · have h11 : fderiv ℝ (A i) q.1 β = β * deriv (a i) (ρ⁻¹ • q.1) := by
        have h12 : A i =ᶠ[𝓝 q.1] fun c => ρ * a i ((ρ : ℂ)⁻¹ * c) := by
          filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hq] with c hc
          rw [hAa (q := (c, 0)) hc, real_smul, ofReal_inv]
        have h13 : (ρ : ℂ)⁻¹ * q.1 = ρ⁻¹ • q.1 := by rw [real_smul, ofReal_inv]
        have h14 : DifferentiableAt ℂ (a i) ((ρ : ℂ)⁻¹ * q.1) := by
          rw [h13]
          exact (ha.differentiableOn i).differentiableAt
            ((isOpen_lt continuous_const continuous_re).mem_nhds
              (show S₀ < (ρ⁻¹ • q.1).re by linarith))
        have h15 := ((h14.hasDerivAt.comp q.1 ((hasDerivAt_id q.1).const_mul
          (ρ : ℂ)⁻¹)).const_mul (ρ : ℂ)).hasFDerivAt.restrictScalars ℝ
        rw [h12.fderiv_eq]
        refine (DFunLike.congr_fun h15.fderiv β).trans ?_
        change β • (ρ * (deriv (a i) ((ρ : ℂ)⁻¹ * q.1) * ((ρ : ℂ)⁻¹ * 1))) = _
        rw [h13, smul_eq_mul, mul_one, mul_left_comm (ρ : ℂ), mul_inv_cancel₀
          (ofReal_ne_zero.2 hρ0.ne'), mul_one]
      rw [h11, ← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hβ).trans ((h6 i).trans ?_)
      have h12 : ‖q.2 - A i q.1‖ = ρ * ‖ρ⁻¹ • q.2 - a i (ρ⁻¹ • q.1)‖ := by
        have h13 : q.2 - A i q.1 = ρ • (ρ⁻¹ • q.2 - a i (ρ⁻¹ • q.1)) := by
          rw [smul_sub, smul_inv_smul₀ hρ0.ne', hAa hq]
          rfl
        rw [h13, norm_smul, Real.norm_of_nonneg hρ0.le]
      rw [h12]
      calc _ ≤ |C₃| * (‖ρ⁻¹ • q.2 - a i (ρ⁻¹ • q.1)‖ + ρ⁻¹) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = _ := by
          field_simp
          ring
  -- the point in lengths `ρ⁻¹`
  have hpT : T + (ρ / 4 + 1) < (ρ • p).1.re := by
    have h5 : (ρ • p).1.re = ρ * p.1.re := re_ofReal_mul ρ p.1
    have h6 := mul_lt_mul_of_pos_left hp hρ0
    rw [h5, hT]
    linarith
  have hpT' : T < (ρ • p).1.re := by linarith
  have hGF : ∀ᶠ q in 𝓝 p, T < (ρ • q).1.re ∧ G q = F (ρ • q) := by
    filter_upwards [(hTo.preimage (continuous_const_smul ρ)).mem_nhds hpT'] with q hq
    refine ⟨hq, ?_⟩
    rw [hFg hq, hG, Prod.smul_fst, Prod.smul_snd, inv_smul_smul₀ hρ0.ne', real_smul]
  have hGn (n : ℕ) : ‖iteratedFDeriv ℝ n G p‖ = ρ ^ n * ‖iteratedFDeriv ℝ n F (ρ • p)‖ := by
    have h5 : G =ᶠ[𝓝 p] fun q => F (ρ • q) := hGF.mono fun q hq => hq.2
    rw [(h5.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_comp_const_smul _
      (contDiff_infty.1 hF n), norm_smul, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hF0, hF1, hF2⟩ := hFN hpT'
  obtain ⟨C, hC⟩ : ∃ C, C = N + C₂ * (Real.exp 1 ^ 2 * (4 / c₂)) + C₁ * (|C₃| + 4 / c₁) := ⟨_, rfl⟩
  have hCN : N ≤ C ∧ C₂ * (Real.exp 1 ^ 2 * (4 / c₂)) ≤ C ∧ C₁ * (|C₃| + 4 / c₁) ≤ C := by
    have h5 : 0 ≤ C₂ * (Real.exp 1 ^ 2 * (4 / c₂)) := by positivity
    have h6 : 0 ≤ C₁ * (|C₃| + 4 / c₁) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [← hC]
  refine ⟨?_, ?_, ?_, fun β hβ => ?_⟩
  · have hPA {q : ℂ × ℂ} (hq : T < q.1.re) :
        ∏ i, (q.2 - ρ * a i ((ρ : ℂ)⁻¹ * q.1)) = ∏ i, (q.2 - A i q.1) :=
      Finset.prod_congr rfl fun i _ => by rw [hAa hq, real_smul, ofReal_inv]
    have h5 := h₂ (P := fun q => ∏ i, (q.2 - ρ * a i ((ρ : ℂ)⁻¹ * q.1)))
      (f := fun q => F (WithLp.ofLp q)) (x := WithLp.toLp 2 (ρ • p)) (R := ρ / 4)
      (M := Real.exp 1 ^ 2) (hF.comp WithLp.contDiff_ofLp) (by positivity) (by positivity)
      fun q hq => by
        have hqT : T < (WithLp.ofLp q).1.re := by
          have h6 := (abs_le.1 ((abs_re_le_norm _).trans ((WithLp.norm_fst_le _ _).trans
            (mem_closedBall_iff_norm.1 hq)))).1
          change -(ρ / 4) ≤ ((WithLp.ofLp q).1 - (ρ • p).1).re at h6
          rw [sub_re] at h6
          linarith
        rw [hPA hqT]
        refine ⟨?_, ?_, ?_⟩
        · have h6 (i : Fin m) : AnalyticAt ℂ (a i) ((ρ : ℂ)⁻¹ * (WithLp.ofLp q).1) := by
            have h7 := hTS hqT
            rw [real_smul, ofReal_inv] at h7
            exact (ha.differentiableOn i).analyticAt
              ((isOpen_lt continuous_const continuous_re).mem_nhds (by linarith : S₀ < _))
          exact Finset.analyticAt_fun_prod _ fun i _ => analyticAt_snd.sub (analyticAt_const.mul
            ((h6 i).comp (f := fun q : ℂ × ℂ => (ρ : ℂ)⁻¹ * q.1)
              (analyticAt_const.mul analyticAt_fst)))
        · exact (LaplacianDecay.laplacian_prod (contDiff_infty.1 hF 2) q).trans (hFΔ hqT)
        · have h6 := norm_sq_mul_exp_le_one hκ (fun i => A i (WithLp.ofLp q).1) (WithLp.ofLp q).2
          have h7 := (abs_le.1 (hFN hqT).1).2
          have h8 : Real.exp (2 * F (WithLp.ofLp q)) ≤
              Real.exp (2 * familyPotential κ A (WithLp.ofLp q)) * Real.exp 1 ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by push_cast; linarith)
          refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans ?_
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (by positivity) h6
    have h6 := hE hpT'
    rw [Prod.smul_fst, Prod.smul_snd, inv_smul_smul₀ hρ0.ne', real_smul] at h6
    rw [h6]
    refine le_trans (le_of_eq ?_) (h5.trans (add_le_add_right ?_ 1))
    · exact congrArg (fun t => ‖t‖ ^ 2 * Real.exp (2 * F (ρ • p))) (hPA hpT').symm
    · calc _ ≤ C₂ * (Real.exp 1 ^ 2 * (4 / c₂ / ρ)) := by
            gcongr
            exact exp_neg_le hc₂ hρ0
        _ = C₂ * (Real.exp 1 ^ 2 * (4 / c₂)) / ρ := by ring
        _ ≤ C / ρ := div_le_div_of_nonneg_right hCN.2.1 hρ0.le
  · rw [← norm_iteratedFDeriv_one, hGn, norm_iteratedFDeriv_one, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF1.trans hCN.1) hρ0.le
  · rw [hGn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF2.trans hCN.1) (by positivity)
  · have h5 := h₁ (A := A) (f := F) (s := Sl) (x := ρ • p) (β := β) (T := T) (R := ρ / 4)
      (η := |C₃| / ρ) (hA.mono le_rfl fun b => ⟨(hδ b).1.le, (hδ b).2.trans (min_le_left _ _)⟩) hF
      (hSl ▸ hσ.comp (contDiff_const_smul _)) hβ (by positivity) hpT (by positivity)
      (fun q hq => ⟨hFΔ hq, hFN hq⟩) fun q hq => hSN hq hβ
    have h6 : C₁ * (|C₃| / ρ + Real.exp (-(c₁ * (ρ / 4)))) ≤ C / ρ := by
      calc _ ≤ C₁ * (|C₃| / ρ + 4 / c₁ / ρ) := by
            gcongr
            exact exp_neg_le hc₁ hρ0
        _ = C₁ * (|C₃| + 4 / c₁) / ρ := by ring
        _ ≤ C / ρ := div_le_div_of_nonneg_right hCN.2.2 hρ0.le
    obtain ⟨W, hW⟩ : ∃ W : ℂ × ℂ → ℝ, W = fun q => fderiv ℝ F q (β, β * Sl q) := ⟨_, rfl⟩
    have h7 : (fun q => fderiv ℝ G q (β, β * sheetSlope ρ a q.1 q.2)) =ᶠ[𝓝 p]
        fun q => ρ * W (ρ • q) := by
      filter_upwards [hGF.eventually_nhds] with q hq
      have h8 : G =ᶠ[𝓝 q] fun q => F (ρ • q) := hq.mono fun q hq => hq.2
      have h9 := hTS hq.self_of_nhds.1
      rw [Prod.smul_fst, inv_smul_smul₀ hρ0.ne'] at h9
      rw [h8.fderiv_eq, fderiv_comp_smul, hW, hSl]
      beta_reduce
      rw [inv_smul_smul₀ hρ0.ne', hσs q h9.le]
      rfl
    have h8 := h5.1.trans h6
    have h9 := h5.2.trans h6
    rw [← hW] at h9
    constructor
    · have h10 := h7.eq_of_nhds
      rw [h10, abs_mul, abs_of_pos hρ0, ← le_div_iff₀' hρ0, hW]
      exact h8
    · rw [h7.fderiv_eq]
      have h10 : fderiv ℝ (fun q => ρ * W (ρ • q)) p = ρ • ρ • fderiv ℝ W (ρ • p) := by
        rw [← fderiv_comp_smul]
        exact congrFun (fderiv_const_smul_field (f := fun q => W (ρ • q)) ρ) p
      rw [h10, norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le]
      calc _ ≤ ρ * (ρ * (C / ρ)) := by gcongr
        _ = C * ρ := by field_simp

end SeibergWitten.VortexEnd
