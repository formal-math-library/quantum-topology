/-
The slopes of the planes along the sheets of a curve near an end.
-/
import Canon.Lemmas.Calculus.WeightedMean
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetDifference
import Canon.Lemmas.SeibergWitten.VortexEnd.Slope

/-!
# Slopes along the sheets

The slope of the planes along the sheets is a mean of the slopes of the sheets. Near a sheet it is
close to the slope of this sheet, and its derivatives are bounded. The planes are close to being
integrable: the derivative of the slope along the planes is at most of the size of the distance to
the sheets.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sheetSlope_le`: the bounds.
-/

open Complex Filter Finset Metric Topology
open scoped ContDiff

namespace SeibergWitten.VortexEnd

variable {τ φ S₀ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The derivatives of the sheets tend to zero. -/
theorem IsSheets.exists_norm_iteratedDeriv_le (ha : IsSheets τ φ S₀ a) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ S, S₀ ≤ S ∧ ∀ i b, S < b.re → ‖iteratedDeriv n (a i) b‖ ≤ δ := by
  have h1 : ∀ᶠ b in comap re atTop, ∀ i, ‖a i b‖ < δ / n.factorial := eventually_all.2 fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (ha.tendsto i)).eventually_lt_const (by positivity)
  obtain ⟨s, -, h2⟩ := (atTop_basis.comap re).eventually_iff.1 h1
  refine ⟨max S₀ s + 1, by linarith [le_max_left S₀ s], fun i b hb => ?_⟩
  have h3 (c : ℂ) (hc : c ∈ closedBall b 1) : max S₀ s < c.re := by
    have h4 := (abs_le.1 ((abs_re_le_norm (c - b)).trans (mem_closedBall_iff_norm.1 hc))).1
    rw [sub_re] at h4
    linarith
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    ((ha.differentiableOn i).diffContOnCl_ball fun c hc => (le_max_left S₀ s).trans_lt (h3 c hc))
    fun c hc => (h2 ((le_max_right S₀ s).trans
      (h3 c (sphere_subset_closedBall hc)).le) i).le).trans_eq ?_
  rw [one_pow]
  field_simp

/-- The real derivatives of a holomorphic function on `ℂ × ℂ`. -/
theorem norm_fderiv_le_of_eq_mul_add {F : ℂ × ℂ → ℂ} {h : ℂ → ℂ} {x : ℂ}
    (hF : F = fun q => x * q.2 + h q.1) {p : ℂ × ℂ} (hh : ∀ᶠ b in 𝓝 p.1, DifferentiableAt ℂ h b) :
    fderiv ℝ F p = x • ContinuousLinearMap.snd ℝ ℂ ℂ + deriv h p.1 • ContinuousLinearMap.fst ℝ ℂ ℂ ∧
      ContDiffAt ℝ 2 F p ∧ ‖fderiv ℝ F p‖ ≤ ‖x‖ + ‖deriv h p.1‖ ∧
        ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ ‖deriv (deriv h) p.1‖ := by
  have h1 : AnalyticAt ℂ h p.1 := analyticAt_iff_eventually_differentiableAt.2 hh
  have h2 {k : ℂ → ℂ} {q : ℂ × ℂ} (hk : DifferentiableAt ℂ k q.1) :
      HasFDerivAt (fun q : ℂ × ℂ => k q.1) (deriv k q.1 • ContinuousLinearMap.fst ℝ ℂ ℂ) q := by
    refine ((hk.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp [mul_comm]
  have h3 : ∀ᶠ q in 𝓝 p, fderiv ℝ F q =
      x • ContinuousLinearMap.snd ℝ ℂ ℂ + deriv h q.1 • ContinuousLinearMap.fst ℝ ℂ ℂ := by
    filter_upwards [continuous_fst.continuousAt.eventually hh] with q hq
    rw [hF]
    exact ((hasFDerivAt_snd.const_mul x).fun_add (h2 hq)).fderiv
  have h4 : ‖ContinuousLinearMap.fst ℝ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ
  have h5 : ‖ContinuousLinearMap.snd ℝ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ
  refine ⟨h3.self_of_nhds, ?_, ?_, ?_⟩
  · rw [hF]
    exact (contDiffAt_const.mul contDiffAt_snd).add
      ((h1.contDiffAt.restrict_scalars ℝ).comp p contDiffAt_fst)
  · rw [h3.self_of_nhds]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · exact mul_le_of_le_one_right (norm_nonneg _) h5
    · exact mul_le_of_le_one_right (norm_nonneg _) h4
  · have h6 := ((h2 h1.deriv.differentiableAt).smul_const
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).const_add (x • ContinuousLinearMap.snd ℝ ℂ ℂ)
    rw [(h6.congr_of_eventuallyEq h3).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖(deriv (deriv h) p.1 • v.1) • ContinuousLinearMap.fst ℝ ℂ ℂ‖ ≤ _
    rw [norm_smul, norm_smul]
    exact (mul_le_of_le_one_right (by positivity) h4).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))

/-- The slope is smooth. -/
theorem IsSheets.contDiffOn_sheetSlope (ha : IsSheets τ φ S₀ a) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) {q | S₀ < q.1.re} := by
  have hU : IsOpen {b : ℂ | S₀ < b.re} := isOpen_lt continuous_const continuous_re
  have h1 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {b | S₀ < b.re}) :
      ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => f q.1) {q | S₀ < q.1.re} :=
    ((hf.contDiffOn hU).restrict_scalars ℝ).comp contDiffOn_fst fun q hq => hq
  have h2 (i : Fin m) : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => (sheetWeight ρ a q.1 q.2 i : ℂ))
      {q | S₀ < q.1.re} :=
    ofRealCLM.contDiff.comp_contDiffOn ((((contDiffOn_snd.sub (h1 (ha.differentiableOn i))).norm_sq
      ℝ).add contDiffOn_const).inv fun q _ => by positivity)
  obtain h0 | h0 := isEmpty_or_nonempty (Fin m)
  · simpa [sheetSlope] using contDiffOn_const
  refine (ContDiffOn.sum fun i _ => (h2 i).mul (h1 ((ha.differentiableOn i).deriv hU))).mul
    ((ContDiffOn.sum fun i _ => h2 i).inv fun q _ => ?_)
  rw [← ofReal_sum, ofReal_ne_zero]
  exact (Finset.sum_pos (fun i _ => inv_pos.2 (by positivity)) Finset.univ_nonempty).ne'

/-- **The planes along the sheets** change slowly, they are tangent to the sheets, and their slope
is nearly holomorphic along them. -/
theorem IsSheets.exists_norm_sheetSlope_le (ha : IsSheets τ φ S₀ a) (hτ : 0 < τ) :
    ∃ C S : ℝ, S₀ ≤ S ∧ ∀ (ρ : ℝ) (p : ℂ × ℂ) (s : ℂ × ℂ → ℂ), 1 ≤ ρ → S < p.1.re →
      s = (fun q => sheetSlope ρ a q.1 q.2) → ‖s p‖ ≤ 1 ∧
        (∀ i, ‖s p - deriv (a i) p.1‖ ≤ C * (‖p.2 - a i p.1‖ + ρ⁻¹)) ∧
        ‖fderiv ℝ s p‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 s p‖ ≤ C * ρ ∧
        ‖fderiv ℝ s p (1, s p) + I * fderiv ℝ s p (I, I * s p)‖ ≤ C * sheetDistance ρ a p.1 p.2 ∧
        ‖fderiv ℝ (fun q : ℂ × ℂ => sheetDistance ρ a q.1 q.2) p‖ ≤ C := by
  obtain h0 | h0 := isEmpty_or_nonempty (Fin m)
  · refine ⟨0, S₀, le_rfl, fun ρ p s hρ hp hs => ?_⟩
    obtain rfl : s = 0 := hs.trans (funext fun q => by simp [sheetSlope])
    have h2 (q : ℂ × ℂ) : sheetDistance ρ a q.1 q.2 = 0 := by simp [sheetDistance]
    simp [h2]
  obtain ⟨C₁, S₁, hS₁, h1⟩ := ha.exists_norm_iteratedDeriv_sub_le hτ 1
  obtain ⟨S₂, -, h2⟩ := ha.exists_norm_iteratedDeriv_le 1 one_pos
  obtain ⟨S₃, -, h3⟩ := ha.exists_norm_iteratedDeriv_le 2 one_pos
  obtain ⟨S₄, -, h4⟩ := ha.exists_norm_iteratedDeriv_le 3 one_pos
  obtain ⟨C, hC0, hC⟩ := WeightedMean.exists_norm_fderiv_centerMass_le (Fin m) (ℂ × ℂ) ℂ ℂ
    (K := max C₁ 2) (by positivity)
  refine ⟨C + 4 * C ^ 2 * m + max C₁ 2, max (max S₁ S₂) (max S₃ S₄),
    hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun ρ p s hρ hp hs => ?_⟩
  simp only [max_lt_iff] at hp
  have hS : S₀ < p.1.re := hS₁.trans_lt hp.1.1
  have hU : IsOpen {b : ℂ | S₀ < b.re} := isOpen_lt continuous_const continuous_re
  have hd (i : Fin m) : ∀ᶠ b in 𝓝 p.1, DifferentiableAt ℂ (a i) b := by
    filter_upwards [hU.mem_nhds hS] with b hb
    exact (ha.differentiableOn i).differentiableAt (hU.mem_nhds hb)
  have hd1 (i : Fin m) := h2 i p.1 hp.1.2
  have hd2 (i : Fin m) := h3 i p.1 hp.2.1
  have hd3 (i : Fin m) := h4 i p.1 hp.2.2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1 hd1 hd2 hd3
  let c (i : Fin m) (q : ℂ × ℂ) : ℂ := q.2 - a i q.1
  let f (i : Fin m) (q : ℂ × ℂ) : ℂ := deriv (a i) q.1
  have hc (i : Fin m) := norm_fderiv_le_of_eq_mul_add (F := c i) (h := fun b => -a i b) (x := 1)
    (p := p) (funext fun q => by simp only [c]; ring) ((hd i).mono fun b hb => hb.neg)
  have hf (i : Fin m) := norm_fderiv_le_of_eq_mul_add (F := f i) (h := deriv (a i)) (x := 0)
    (p := p) (funext fun q => by simp only [f]; ring)
    ((analyticAt_iff_eventually_differentiableAt.2 (hd i)).deriv.eventually_analyticAt.mono
      fun b hb => hb.differentiableAt)
  simp only [norm_one, norm_zero, zero_add, deriv.fun_neg, deriv.fun_neg', norm_neg,
    one_smul] at hc hf
  have hs' : s = fun y => univ.centerMass (fun i => (‖c i y‖ ^ 2 + ρ⁻¹ ^ 2)⁻¹) fun i => f i y := by
    rw [hs]
    funext q
    simp only [sheetSlope, sheetWeight, centerMass, real_smul, ofReal_inv, ofReal_sum,
      div_eq_inv_mul, inv_pow, c, f]
  have hρ0 : 0 < ρ⁻¹ := by positivity
  have hK : 2 ≤ max C₁ 2 := le_max_right _ _
  obtain ⟨h5, h6, h7⟩ := hC (c := c) (f := f) (x := p) hρ0 (inv_le_one_of_one_le₀ hρ)
    (fun i => ⟨(hc i).2.1, by linarith [(hc i).2.2.1, hd1 i], by linarith [(hc i).2.2.2, hd2 i]⟩)
    (fun i => ⟨(hf i).2.1, by linarith [(hf i).2.2.1, hd2 i], by linarith [(hf i).2.2.2, hd3 i]⟩)
    (fun i j => (h1 i j p.1 hp.1.1).trans (mul_le_mul (le_max_left _ _) (by
      rw [add_comm, ← sub_sub_sub_cancel_left (a j p.1) (a i p.1) p.2]
      exact norm_sub_le _ _) (norm_nonneg _) (by positivity))) hs'
  have hw (i : Fin m) : 0 < (‖c i p‖ ^ 2 + ρ⁻¹ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hW : 0 < ∑ i, (‖c i p‖ ^ 2 + ρ⁻¹ ^ 2)⁻¹ := sum_pos (fun i _ => hw i) univ_nonempty
  have hCC : C ≤ C + 4 * C ^ 2 * m + max C₁ 2 := by
    have : 0 ≤ 4 * C ^ 2 * m := by positivity
    linarith
  refine ⟨?_, fun i => ?_, h6.trans hCC, ?_, ?_, ?_⟩
  · have h8 := WeightedMean.norm_centerMass_sub_le (t := univ) (fun i _ => (hw i).le) hW
      (f := fun i => f i p) (a := 0) (M := 1) fun i _ => by simpa [f] using hd1 i
    rwa [sub_zero, ← congrFun hs' p] at h8
  · refine (h5 i).trans (mul_le_mul hCC (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      (Real.sqrt_nonneg _) (hC0.trans hCC))
    nlinarith [norm_nonneg (c i p)]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [inv_inv] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  · have h8 := (WeightedMean.hasFDerivAt_centerMass (t := univ) hW.ne' (fun i _ =>
      WeightedMean.hasFDerivAt_inv_norm_sq_add ((hc i).2.1.differentiableAt (by norm_num)) hρ0)
      fun i _ => ((hf i).2.1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [← hs', ← congrFun hs' p] at h8
    let T : (ℂ × ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, s p) +
      I • ContinuousLinearMap.apply ℝ ℂ (I, I * s p)
    have h9 (w : Fin m → ℝ) (L : Fin m → ℂ × ℂ →L[ℝ] ℂ) :
        T (univ.centerMass w L) = univ.centerMass w fun i => T (L i) := by
      simp only [centerMass, map_smul, map_sum]
    change ‖T (fderiv ℝ s p)‖ ≤ _
    have hr (i : Fin m) : √(‖c i p‖ ^ 2 + ρ⁻¹ ^ 2) ^ 2 = ‖c i p‖ ^ 2 + ρ⁻¹ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h10 := WeightedMean.norm_centerMass_le_mul_inv_sqrt (K := 4 * C ^ 2)
      (r := fun i => √(‖c i p‖ ^ 2 + ρ⁻¹ ^ 2)) (fun i => Real.sqrt_pos.2 (by positivity))
      (f := fun i => T (fderiv ℝ (f i) p + (-(2 * (‖c i p‖ ^ 2 + ρ⁻¹ ^ 2)⁻¹) •
        (innerSL ℝ (c i p)).comp (fderiv ℝ (c i) p)).smulRight (f i p - s p))) fun i => by
      set r := √(‖c i p‖ ^ 2 + ρ⁻¹ ^ 2) with hrd
      have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
      set l := -(2 * (‖c i p‖ ^ 2 + ρ⁻¹ ^ 2)⁻¹) • (innerSL ℝ (c i p)).comp (fderiv ℝ (c i) p)
        with hld
      have hl (x : ℂ) (hx : ‖x‖ = 1) : ‖l (x, x * s p)‖ ≤ 2 * C := by
        have h11 : fderiv ℝ (c i) p (x, x * s p) = x * (s p - f i p) := by
          rw [(hc i).1]
          simp [f]
          ring
        have h12 : ‖c i p‖ ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ⁻¹])
        rw [hld, ← hr i, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, h11,
          norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ 2 * (r ^ 2)⁻¹ * (r * (C * r)) := by
              refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by positivity)
              rw [norm_mul, hx, one_mul]
              exact mul_le_mul h12 (h5 i) (norm_nonneg _) hr0.le
          _ = 2 * C := by field_simp
      have h11 : T (fderiv ℝ (f i) p) = 0 := by
        rw [(hf i).1]
        simp only [T, add_apply, smul_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.coe_fst', smul_eq_mul]
        linear_combination deriv (deriv (a i)) p.1 * I_mul_I
      rw [map_add, h11, zero_add]
      refine (norm_add_le _ _).trans ?_
      change ‖l (1, s p) • (f i p - s p)‖ + ‖I • l (I, I * s p) • (f i p - s p)‖ ≤ _
      have h12 := hl 1 norm_one
      rw [one_mul] at h12
      rw [norm_smul, norm_smul, norm_smul, norm_I, one_mul, ← add_mul, norm_sub_rev]
      calc _ ≤ (2 * C + 2 * C) * (C * r) := mul_le_mul (add_le_add h12 (hl I norm_I)) (h5 i)
            (norm_nonneg _) (by positivity)
        _ = 4 * C ^ 2 * r := by ring
    simp only [hr, Fintype.card_fin] at h10
    rw [h8, h9]
    refine h10.trans ?_
    simp only [sheetDistance, sheetWeight, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  · have h8 := WeightedMean.norm_fderiv_inv_sqrt_sum_le (c := c) (x := p) hρ0 zero_le_two fun i =>
      ⟨(hc i).2.1.differentiableAt (by norm_num), by linarith [(hc i).2.2.1, hd1 i]⟩
    simp only [sheetDistance, sheetWeight, ← inv_pow]
    refine h8.trans ?_
    have : 0 ≤ 4 * C ^ 2 * m := by positivity
    linarith

end SeibergWitten.VortexEnd
