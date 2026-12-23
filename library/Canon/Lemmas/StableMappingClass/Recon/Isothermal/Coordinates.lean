/-
Local solutions of the Beltrami equation with a smooth coefficient depending on a parameter.
-/
import Canon.Lemmas.Complex.DiscMoebiusValues
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Series
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Coordinates solving the Beltrami equation near a point

A linear change makes the coefficient vanish at the point; dilating by a small `δ` and folding the
plane periodically makes it a periodic family whose series of monomials is small for parameters
near the given one and small `δ`.  The series solution, pulled back, solves the equation near the
point for all nearby parameters, continuously in them with its derivative.

## Main results

* `StableMappingClass.Recon.exists_beltrami_coordinates`: the local solutions.
-/

noncomputable section

open Complex Set Filter Topology
open StableMappingClass.Moduli (wirtinger wirtingerBar eq_wirtinger_of_fderiv_apply
  wirtinger_comp fderiv_apply_eq)
open scoped ComplexConjugate ContDiff

namespace StableMappingClass.Recon

/-- The bump function used for folding. -/
def foldBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A function of period one that is the identity near zero. -/
def foldReal (t : ℝ) : ℝ :=
  foldBump (Real.sin (2 * Real.pi * t)) * Real.arcsin (Real.sin (2 * Real.pi * t)) / (2 * Real.pi)

/-- The folding is smooth. -/
theorem contDiff_foldReal : ContDiff ℝ ∞ foldReal := by
  have h : ContDiff ℝ ∞ fun s : ℝ => foldBump s * Real.arcsin s := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : s ∈ Ioo (-1 : ℝ) 1
    · exact foldBump.contDiff.contDiffAt.mul (Real.contDiffAt_arcsin hs.1.ne' hs.2.ne)
    · have h1 : foldBump.rOut < |s| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
        change (1 / 2 : ℝ) < |s|
        rcases hs with h | h
        · exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le ((le_neg.1 h).trans (neg_le_abs s))
        · exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le (h.trans (le_abs_self s))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h1] with u hu
      rw [foldBump.zero_of_le_dist (le_of_lt (by rw [Real.dist_0_eq_abs]; exact hu)), zero_mul]
  exact (h.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div_const _

/-- The folding has period one. -/
theorem foldReal_add_one (t : ℝ) : foldReal (t + 1) = foldReal t := by
  rw [foldReal, foldReal, mul_add, mul_one, Real.sin_add_two_pi]

/-- The folding is bounded by one. -/
theorem abs_foldReal_le (t : ℝ) : |foldReal t| ≤ 1 := by
  rw [foldReal, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos,
    abs_of_nonneg foldBump.nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) foldBump.le_one).trans
    ((abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩).trans
      (by linarith [Real.pi_pos]))

/-- Near zero it is the identity. -/
theorem foldReal_eq_self {t : ℝ} (ht : |t| ≤ 1 / 32) : foldReal t = t := by
  have h : |2 * Real.pi * t| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_le_four, abs_nonneg t]
  have h1 := abs_le.1 h
  have hpi := Real.two_le_pi
  rw [foldReal, foldBump.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (Real.abs_sin_le_abs.trans h)),
    Real.arcsin_sin (by linarith) (by linarith), one_mul,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- The folding of the plane, periodic for `1` and `i`. -/
def foldPlane (z : ℂ) : ℂ :=
  foldReal z.re + foldReal z.im * I

/-- The folding of the plane is smooth. -/
theorem contDiff_foldPlane : ContDiff ℝ ∞ foldPlane :=
  (ofRealCLM.contDiff.comp (contDiff_foldReal.comp reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp (contDiff_foldReal.comp imCLM.contDiff)).mul contDiff_const)

/-- The folding of the plane is periodic. -/
theorem isLatticePeriodic_foldPlane : IsLatticePeriodic foldPlane := fun z =>
  ⟨by simp [foldPlane, foldReal_add_one], by simp [foldPlane, foldReal_add_one]⟩

/-- The folding of the plane is bounded. -/
theorem norm_foldPlane_le (z : ℂ) : ‖foldPlane z‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_foldReal_le z.re, abs_foldReal_le z.im]

/-- Near zero it is the identity. -/
theorem foldPlane_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) : foldPlane z = z := by
  rw [foldPlane, foldReal_eq_self ((abs_re_le_norm z).trans hz),
    foldReal_eq_self ((abs_im_le_norm z).trans hz), re_add_im]

/-- The linear map with dilatation `μ`. -/
def shearMap (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + μ • (conjCLE : ℂ →L[ℝ] ℂ)

/-- Its value. -/
theorem shearMap_apply (μ z : ℂ) : shearMap μ z = z + μ * conj z := by
  simp [shearMap]

/-- A multiple of its inverse: `w ↦ (w - μ w̄) / (1 - |μ|²)`. -/
theorem exists_shearMap_inverse {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ M : ℂ →L[ℝ] ℂ, ∀ z, M (shearMap μ z) = z ∧ shearMap μ (M z) = z := by
  have h : (1 : ℂ) - μ * conj μ ≠ 0 := by
    rw [mul_conj]
    intro h
    have h1 : normSq μ = 1 := by exact_mod_cast (sub_eq_zero.1 h).symm
    rw [normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg μ]
  refine ⟨((1 : ℂ) - μ * conj μ)⁻¹ • shearMap (-μ), fun z => ?_⟩
  simp only [smul_apply, smul_eq_mul, shearMap_apply, map_add, map_mul, map_sub, map_one, map_neg,
    conj_conj, map_inv₀]
  rw [mul_comm (conj μ) μ]
  constructor <;> field_simp <;> ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coefficient in the coordinate `shearMap μ`. -/
def shearedCoefficient (μ ν : ℂ) : ℂ :=
  (ν - μ) / (1 - conj μ * ν)

variable {W : Set (P × ℂ)} {ν : P × ℂ → ℂ} {p₀ : P} {z₀ : ℂ}

/-- **The periodic family with small members near the point.** -/
theorem exists_periodicFamily (hW : IsOpen W) (hν : ContDiffOn ℝ ∞ ν W)
    (hlt : ∀ w ∈ W, ‖ν w‖ < 1) (h₀ : (p₀, z₀) ∈ W) :
    ∃ (U : Set P) (δ : ℝ) (M : ℂ →L[ℝ] ℂ) (c : P → Coeff), U ∈ 𝓝 p₀ ∧ 0 < δ ∧
      (∀ z, M (shearMap (ν (p₀, z₀)) z) = z ∧ shearMap (ν (p₀, z₀)) (M z) = z) ∧
      (∀ p ∈ U, ‖c p‖ ≤ 1 / 8) ∧ ContinuousOn c U ∧ ∀ p ∈ U, ∀ u : ℂ, ‖u‖ ≤ 1 / 32 →
        (p, z₀ + M (δ • u)) ∈ W ∧
          evalCoeff u (c p) = shearedCoefficient (ν (p₀, z₀)) (ν (p, z₀ + M (δ • u))) := by
  set μ := ν (p₀, z₀)
  have hμ : ‖μ‖ < 1 := hlt _ h₀
  classical
  obtain ⟨M, hM⟩ := exists_shearMap_inverse hμ
  obtain ⟨U₁, hU₁, B₁, hB₁, hUB⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds h₀)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB₁
  set δ₁ := r / (2 * ‖M‖ + 1)
  have hδ₁ : 0 < δ₁ := div_pos hr (by positivity)
  let V : Set (P × ℝ) := interior U₁ ×ˢ Ioo (-δ₁) δ₁
  have hV : IsOpen V := isOpen_interior.prod isOpen_Ioo
  have hq₀ : ((p₀, 0) : P × ℝ) ∈ V := ⟨mem_interior_iff_mem_nhds.2 hU₁, by simp [hδ₁]⟩
  let pt : (P × ℝ) × ℂ → P × ℂ := fun x => (x.1.1, z₀ + M (x.1.2 • foldPlane x.2))
  have hpt : ∀ q ∈ V, ∀ u, pt (q, u) ∈ W := fun q hq u => by
    refine hUB ⟨interior_subset hq.1, hrB ?_⟩
    change z₀ + M (q.2 • foldPlane u) ∈ _
    rw [Metric.mem_ball, dist_self_add_left]
    refine ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans
      (mul_le_mul (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩) (norm_foldPlane_le u) (norm_nonneg _)
        hδ₁.le)) (norm_nonneg _))).trans_lt ?_
    rw [show ‖M‖ * (δ₁ * 2) = r * (2 * ‖M‖) / (2 * ‖M‖ + 1) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg M]
  let m : (P × ℝ) × ℂ → ℂ := fun x => shearedCoefficient μ (ν (pt x))
  have hm : IsPeriodicFamily V m := by
    refine ⟨hV, ?_, fun q _ u => ⟨?_, ?_⟩⟩
    · have h1 : ContDiffOn ℝ ∞ pt (V ×ˢ univ) :=
        ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.add (M.contDiff.comp
          ((contDiff_snd.comp contDiff_fst).smul
            (contDiff_foldPlane.comp contDiff_snd))))).contDiffOn
      have h2 := hν.comp h1 fun (x : (P × ℝ) × ℂ) (hx : x ∈ V ×ˢ univ) => hpt x.1 hx.1 x.2
      have h3 : ContDiffOn ℝ ∞ (fun x => (1 - conj μ * ν (pt x))⁻¹) (V ×ˢ univ) :=
        (contDiffOn_const.sub (contDiffOn_const.mul h2)).inv
          fun (x : (P × ℝ) × ℂ) (hx : x ∈ V ×ˢ univ) =>
            Complex.one_sub_conj_mul_ne_zero hμ (hlt _ (hpt x.1 hx.1 x.2)).le
      exact ((h2.sub contDiffOn_const).mul h3).congr fun x _ => div_eq_mul_inv _ _
    · change shearedCoefficient μ (ν (q.1, z₀ + M (q.2 • foldPlane (u + 1)))) = _
      rw [(isLatticePeriodic_foldPlane u).1]
    · change shearedCoefficient μ (ν (q.1, z₀ + M (q.2 • foldPlane (u + I)))) = _
      rw [(isLatticePeriodic_foldPlane u).2]
  let C : P × ℝ → Coeff := fun q =>
    if hq : q ∈ V then ⟨latticeCoeff fun u => m (q, u),
      memℓp_one_iff.2 (hm.summable_latticeCoeff hq).1⟩ else 0
  have hC : ∀ q (hq : q ∈ V), ∀ k, C q k = latticeCoeff (fun u => m (q, u)) k := fun q hq k => by
    simp only [C, dif_pos hq]
  have hcont : ContinuousOn C V := fun q hq => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine (((hm.tendsto_tsum_norm_sub hq).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q' hq'
    rw [norm_coeff_eq]
    refine tsum_congr fun k => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hC q' hq' k, hC q hq k]
  have hzero : C (p₀, 0) = 0 := by
    refine lp.ext (funext fun k => (hC _ hq₀ k).trans ?_)
    rw [lp.coeFn_zero, Pi.zero_apply, show (fun u => m ((p₀, 0), u)) = 0 from funext fun u => by
      simp [m, pt, μ, shearedCoefficient]]
    exact norm_le_zero_iff.1 (norm_latticeCoeff_le (fun u => by simp) k)
  have hsmall : ∀ᶠ q in 𝓝 ((p₀, 0) : P × ℝ), q ∈ V ∧ ‖C q‖ ≤ 1 / 8 := by
    have h := ((hcont.continuousAt (hV.mem_nhds hq₀)).norm).eventually
      (ge_mem_nhds (show ‖C (p₀, 0)‖ < 1 / 8 by simp [hzero]))
    exact (eventually_mem_nhds_iff.2 (hV.mem_nhds hq₀)).mono (fun q hq => mem_of_mem_nhds hq)
      |>.and h
  obtain ⟨U, hU, J, hJ, hUJ⟩ := mem_nhds_prod_iff.1 hsmall
  obtain ⟨t, ht, htJ⟩ := Metric.mem_nhds_iff.1 hJ
  have hin : ∀ p ∈ U, (p, t / 2) ∈ V ∧ ‖C (p, t / 2)‖ ≤ 1 / 8 := fun p hp =>
    hUJ ⟨hp, htJ (by simp [Metric.mem_ball, abs_of_pos ht]; linarith)⟩
  refine ⟨U, t / 2, M, fun p => C (p, t / 2), hU, half_pos ht, hM, fun p hp => (hin p hp).2,
    hcont.comp (by fun_prop) fun p hp => (hin p hp).1, fun p hp u hu => ?_⟩
  have hq := (hin p hp).1
  have hmem := hpt _ hq u
  simp only [pt, foldPlane_eq_self hu] at hmem
  refine ⟨hmem, ?_⟩
  have h := ((hm.summable_latticeCoeff hq).2 u).tsum_eq
  simp only [← hC _ hq, m, pt, foldPlane_eq_self hu] at h
  exact h

omit [NormedSpace ℝ P] in
/-- The derivative of a series map after an affine map, jointly continuous. -/
theorem continuousOn_fderiv_seriesMap_comp {U : Set P} {B : Set ℂ} {a : P → Coeff}
    (ha : ContinuousOn a U) {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hg : Continuous g)
    (hgd : ∀ z, HasFDerivAt g L z) :
    ContinuousOn (fun w : P × ℂ => fderiv ℝ (seriesMap (a w.1) ∘ g) w.2) (U ×ˢ B) := by
  let D : ℂ × ℂ → ℂ →L[ℝ] ℂ := fun x =>
    ((1 + x.1) • ContinuousLinearMap.id ℝ ℂ + x.2 • (conjCLE : ℂ →L[ℝ] ℂ)).comp L
  have hd : ∀ w : P × ℂ, fderiv ℝ (seriesMap (a w.1) ∘ g) w.2 =
      D (evalCoeff (g w.2) (beurlingCoeff (a w.1)), evalCoeff (g w.2) (a w.1)) := fun w =>
    ((hasFDerivAt_seriesMap (a w.1) (g w.2)).comp w.2 (hgd w.2)).fderiv
  have hD : Continuous D := by fun_prop
  have ha' : ContinuousOn (fun w : P × ℂ => a w.1) (U ×ˢ B) :=
    ha.comp continuousOn_fst fun w hw => hw.1
  have hg' : ContinuousOn (fun w : P × ℂ => g w.2) (U ×ˢ B) :=
    (hg.comp continuous_snd).continuousOn
  have h1 : ContinuousOn (fun w : P × ℂ => evalCoeff (g w.2) (beurlingCoeff (a w.1))) (U ×ˢ B) :=
    continuousOn_evalCoeff (beurlingCoeff.continuous.comp_continuousOn ha') hg'
  have h2 : ContinuousOn (fun w : P × ℂ => evalCoeff (g w.2) (a w.1)) (U ×ˢ B) :=
    continuousOn_evalCoeff ha' hg'
  simp only [hd]
  exact hD.comp_continuousOn (h1.prodMk h2)

/-- **Local solutions of the Beltrami equation, continuous in the parameter.** -/
theorem exists_beltrami_coordinates (hW : IsOpen W) (hν : ContDiffOn ℝ ∞ ν W)
    (hlt : ∀ w ∈ W, ‖ν w‖ < 1) (h₀ : (p₀, z₀) ∈ W) :
    ∃ (U : Set P) (B : Set ℂ) (F : P → ℂ → ℂ), U ∈ 𝓝 p₀ ∧ IsOpen B ∧ z₀ ∈ B ∧ U ×ˢ B ⊆ W ∧
      (∀ p ∈ U, ContDiff ℝ 1 (F p) ∧ InjOn (F p) B ∧ ∀ z ∈ B,
        wirtingerBar (F p) z = ν (p, z) * wirtinger (F p) z ∧
          normSq (wirtingerBar (F p) z) < normSq (wirtinger (F p) z)) ∧
      ContinuousOn (fun w : P × ℂ => F w.1 w.2) (U ×ˢ B) ∧
        ContinuousOn (fun w : P × ℂ => fderiv ℝ (F w.1) w.2) (U ×ˢ B) := by
  obtain ⟨U, δ, M, c, hU, hδ, hM, hc, hcont, heval⟩ := exists_periodicFamily hW hν hlt h₀
  set μ := ν (p₀, z₀)
  let g : ℂ → ℂ := fun z => δ⁻¹ • shearMap μ (z - z₀)
  let a : P → Coeff := fun p => seriesSolution (c p)
  have hg : Continuous g := by fun_prop
  have ha : ContinuousOn a U := fun p hp => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (eventually_nhdsWithin_of_forall fun q hq =>
        norm_seriesSolution_sub_le (hc q hq) (hc p hp)) ?_)
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hcont p hp)).const_mul (3 : ℝ))
  have hgd : ∀ z, HasFDerivAt g (δ⁻¹ • shearMap μ) z := fun z =>
    (((shearMap μ).hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const z₀)).const_smul δ⁻¹
  have hgw : ∀ z, wirtinger g z = (δ : ℂ)⁻¹ ∧ wirtingerBar g z = (δ : ℂ)⁻¹ * μ := fun z =>
    eq_wirtinger_of_fderiv_apply fun v => by
      rw [(hgd z).fderiv, smul_apply, shearMap_apply, real_smul, ofReal_inv]
      ring
  set B := g ⁻¹' Metric.ball 0 (1 / 32)
  have hback : ∀ z, z₀ + M (δ • g z) = z := fun z => by
    change z₀ + M (δ • δ⁻¹ • shearMap μ (z - z₀)) = z
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, (hM _).1, add_sub_cancel]
  have hB : ∀ z ∈ B, ‖g z‖ ≤ 1 / 32 := fun z hz => (mem_ball_zero_iff.1 hz).le
  refine ⟨U, B, fun p => seriesMap (a p) ∘ g, hU, Metric.isOpen_ball.preimage hg, ?_, ?_,
    fun p hp => ?_, ?_, ?_⟩
  · simp [B, g]
  · rintro ⟨p, z⟩ ⟨hp, hz⟩
    simpa only [hback] using (heval p hp (g z) (hB z hz)).1
  · obtain ⟨hC1, hinj, hspec⟩ := seriesMap_spec (hc p hp)
    refine ⟨hC1.comp (((shearMap μ).contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _),
      fun x _ y _ hxy => ?_, fun z hz => ?_⟩
    · rw [← hback x, ← hback y, hinj hxy]
    · obtain ⟨hmem, hev⟩ := heval p hp (g z) (hB z hz)
      rw [hback] at hmem hev
      obtain ⟨c1, c2⟩ := wirtinger_comp ((hC1.differentiable one_ne_zero) (g z))
        (hgd z).differentiableAt
      obtain ⟨heq, hpos⟩ := hspec (g z)
      rw [hev] at heq
      set A := wirtinger (seriesMap (a p)) (g z)
      have hν1 := hlt _ hmem
      have hden := Complex.one_sub_conj_mul_ne_zero (hlt _ h₀) hν1.le
      have hN : shearedCoefficient μ (ν (p, z)) * (1 - conj μ * ν (p, z)) = ν (p, z) - μ :=
        div_mul_cancel₀ _ hden
      rw [c1, c2, heq, (hgw z).1, (hgw z).2, map_mul, map_inv₀, conj_ofReal]
      refine ⟨?_, ?_⟩
      · linear_combination (A * (δ : ℂ)⁻¹) * hN
      · set N := shearedCoefficient μ (ν (p, z))
        have hA : A ≠ 0 := fun h => by
          rw [heq, h, mul_zero, map_zero] at hpos
          exact lt_irrefl _ hpos
        have hN1 : normSq N < 1 := by
          rw [heq, normSq_mul] at hpos
          exact (mul_lt_iff_lt_one_left (normSq_pos.2 hA)).1 hpos
        have hμ1 : normSq μ < 1 := by
          rw [normSq_eq_norm_sq]; nlinarith [hlt _ h₀, norm_nonneg μ]
        have e : ∀ x : ℂ, normSq (A * ((δ : ℂ)⁻¹ * μ) + N * A * x) =
            normSq A * normSq ((δ : ℂ)⁻¹ * μ + N * x) := fun x => by
          rw [← normSq_mul]; congr 1; ring
        have e' : ∀ x : ℂ, normSq (A * (δ : ℂ)⁻¹ + N * A * x) =
            normSq A * normSq ((δ : ℂ)⁻¹ + N * x) := fun x => by rw [← normSq_mul]; congr 1; ring
        rw [e, e']
        refine mul_lt_mul_of_pos_left ?_ (normSq_pos.2 hA)
        rw [← sub_pos, show ∀ d : ℂ, normSq (d + N * (d * conj μ)) - normSq (d * μ + N * d) =
            normSq d * ((1 - normSq N) * (1 - normSq μ)) from fun d => by
          simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring]
        exact mul_pos (normSq_pos.2 (inv_ne_zero (ofReal_ne_zero.2 hδ.ne')))
          (mul_pos (sub_pos.2 hN1) (sub_pos.2 hμ1))
  · exact continuousOn_seriesMap (ha.comp continuousOn_fst fun (w : P × ℂ) hw => hw.1)
      (hg.comp continuous_snd).continuousOn
  · exact continuousOn_fderiv_seriesMap_comp ha hg hgd

end StableMappingClass.Recon
