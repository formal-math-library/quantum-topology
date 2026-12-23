import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# Lines closed through a pole

The map `z ↦ 1 / (i - z)` takes the real axis to a circle through `0`. A line in the plane that
is the real axis far out and stays below height one becomes a loop that agrees with this circle
near `0`. The loop winds in the same sense as the circle round the points just below `0`, so it is
isotopic to the circle with the same parameter.
-/

noncomputable section

open Complex Set Filter Function
open scoped Real Topology ContDiff

namespace Canon.PlaneCurves

lemma IsLoop.add_mul {c : ℝ → ℂ} (h : IsLoop c) (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    IsLoop fun t => a + b * c t where
  contDiff := contDiff_const.add (contDiff_const.mul h.contDiff)
  periodic t := by show a + b * c (t + 1) = a + b * c t; rw [h.periodic]
  inj s t e := h.inj s t (mul_left_cancel₀ hb (add_left_cancel e))
  deriv_ne t := by
    rw [((((h.contDiff.differentiable (by simp) t).hasDerivAt).const_mul b).const_add a).deriv]
    exact mul_ne_zero hb (h.deriv_ne t)

/-- The image of the real axis under `z ↦ 1 / (i - z)`, with `t` at the parameter where
`-cot (π θ) = t`. -/
def poleCircle (θ : ℝ) : ℂ := Real.sin (π * θ) * Complex.exp (-(π * θ : ℝ) * I)

lemma poleCircle_eq (θ : ℝ) :
    poleCircle θ = -I / 2 + I / 2 * circleMap 0 1 (-(2 * π * θ)) := by
  have h : circleMap 0 1 (-(2 * π * θ)) =
      Complex.exp (-(π * θ : ℝ) * I) * Complex.exp (-(π * θ : ℝ) * I) := by
    rw [← Complex.exp_add, circleMap]
    push_cast
    ring_nf
  rw [h, poleCircle, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos,
    ← ofReal_sin]
  have hsc : (Real.sin (π * θ) : ℂ) ^ 2 + (Real.cos (π * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π * θ)
  linear_combination (-(I / 2)) * hsc + ((Real.sin (π * θ) : ℂ) * Real.cos (π * θ) -
    I / 2 * (Real.sin (π * θ) : ℂ) ^ 2) * I_sq

lemma isLoop_poleCircle : IsLoop poleCircle := by
  have h : IsLoop fun t => circleMap 0 1 (-(2 * π * t)) := by
    convert isLoop_circle.map Complex.conjCLE using 1
    funext t
    simp [circleMap, ← Complex.exp_conj, map_ofNat]
  rw [show poleCircle = fun θ => -I / 2 + I / 2 * circleMap 0 1 (-(2 * π * θ)) from
    funext poleCircle_eq]
  exact h.add_mul _ (div_ne_zero I_ne_zero two_ne_zero)

/-- The circle through `0` is isotopic to the round circle run clockwise. -/
lemma isotopic_poleCircle :
    LoopIsotopic (fun t => circleMap 0 1 (-(2 * π * t))) poleCircle := by
  have h : IsLoop fun t => circleMap 0 1 (-(2 * π * t)) := by
    convert isLoop_circle.map Complex.conjCLE using 1
    funext t
    simp [circleMap, ← Complex.exp_conj, map_ofNat]
  have := LoopIsotopic.of_family
    (Φ := fun s t => (s : ℂ) * (-I / 2) + (1 - (s : ℂ) + (s : ℂ) * (I / 2)) *
      circleMap 0 1 (-(2 * π * t)))
    (((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).add
      (((contDiff_const.sub (ofRealCLM.contDiff.comp contDiff_fst)).add
        ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).mul
        (h.contDiff.comp contDiff_snd)))
    fun s _ => h.add_mul _ fun e => by
      have h1 := congrArg Complex.re e
      have h2 := congrArg Complex.im e
      simp at h1 h2
      linarith
  convert this using 1
  · funext t; simp
  · funext t; rw [poleCircle_eq]; simp

lemma sin_pi_mul_eq_zero {θ : ℝ} (h : Real.sin (π * θ) = 0) : ∃ n : ℤ, θ = n := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩

lemma poleCircle_eq_inv {θ : ℝ} (h : Real.sin (π * θ) ≠ 0) :
    poleCircle θ = (I - ((-(Real.cos (π * θ) / Real.sin (π * θ)) : ℝ) : ℂ))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [poleCircle, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin]
  simp only [ofReal_neg, ofReal_div]
  have hs : (Real.sin (π * θ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have hsc : (Real.sin (π * θ) : ℂ) ^ 2 + (Real.cos (π * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π * θ)
  field_simp
  linear_combination hsc - (Real.sin (π * θ) : ℂ) ^ 2 * I_sq

open Classical in
/-- The loop into which `z ↦ 1 / (i - z)` takes the line `g`. -/
def closing (g : ℝ → ℂ) (θ : ℝ) : ℂ :=
  if Real.sin (π * θ) = 0 then 0 else (I - g (-(Real.cos (π * θ) / Real.sin (π * θ))))⁻¹

variable {g : ℝ → ℂ} {R : ℝ}

lemma closing_eq_poleCircle (hfar : ∀ t, R ≤ |t| → g t = t) {θ : ℝ}
    (hθ : |Real.sin (π * θ)| < 1 / (|R| + 1)) : closing g θ = poleCircle θ := by
  unfold closing
  split_ifs with h0
  · simp [poleCircle, h0]
  · rw [poleCircle_eq_inv h0, hfar]
    rw [abs_neg, abs_div, le_div_iff₀ (abs_pos.2 h0)]
    rw [lt_div_iff₀ (by positivity)] at hθ
    have h1 : 1 ≤ |Real.sin (π * θ)| + |Real.cos (π * θ)| := by
      nlinarith [Real.sin_sq_add_cos_sq (π * θ), sq_abs (Real.sin (π * θ)),
        sq_abs (Real.cos (π * θ)), Real.abs_sin_le_one (π * θ), Real.abs_cos_le_one (π * θ),
        abs_nonneg (Real.sin (π * θ)), abs_nonneg (Real.cos (π * θ))]
    nlinarith [le_abs_self R, abs_nonneg (Real.sin (π * θ))]

lemma eventually_closing_eq_poleCircle (hfar : ∀ t, R ≤ |t| → g t = t) {θ : ℝ}
    (h0 : Real.sin (π * θ) = 0) : closing g =ᶠ[𝓝 θ] poleCircle := by
  have hc : Continuous fun x : ℝ => |Real.sin (π * x)| := by fun_prop
  filter_upwards
    [hc.continuousAt.eventually (gt_mem_nhds (show |Real.sin (π * θ)| < 1 / (|R| + 1) by
    rw [h0, abs_zero]; positivity))] with x hx
  exact closing_eq_poleCircle hfar hx

/-- A line below height one closes up to a loop. -/
lemma isLoop_closing (hg : ContDiff ℝ ∞ g) (hinj : Injective g) (hd : ∀ t, deriv g t ≠ 0)
    (hfar : ∀ t, R ≤ |t| → g t = t) (him : ∀ t, (g t).im < 1) : IsLoop (closing g) := by
  have hne : ∀ t, I - g t ≠ 0 := fun t e => (him t).ne (by rw [← sub_eq_zero.1 e, I_im])
  have hcot : ∀ θ, Real.sin (π * θ) ≠ 0 → HasDerivAt (closing g)
      (-(-(((π / Real.sin (π * θ) ^ 2 : ℝ) : ℝ) • deriv g (-(Real.cos (π * θ) / Real.sin (π * θ))))) /
        (I - g (-(Real.cos (π * θ) / Real.sin (π * θ)))) ^ 2) θ := by
    intro θ h0
    have h1 : HasDerivAt (fun x : ℝ => -(Real.cos (π * x) / Real.sin (π * x)))
        (π / Real.sin (π * θ) ^ 2) θ := by
      have hc := ((Real.hasDerivAt_cos (π * θ)).comp θ ((hasDerivAt_id θ).const_mul π))
      have hs := ((Real.hasDerivAt_sin (π * θ)).comp θ ((hasDerivAt_id θ).const_mul π))
      refine (hc.div hs h0).neg.congr_deriv ?_
      simp only [comp_apply, mul_one]
      rw [← neg_div]
      congr 1
      linear_combination π * Real.sin_sq_add_cos_sq (π * θ)
    have h2 := (((hg.differentiable (by simp) _).hasDerivAt.scomp θ h1).const_sub I).inv (hne _)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards
      [(show Continuous fun x : ℝ => Real.sin (π * x) by fun_prop).continuousAt.eventually_ne h0]
      with x hx
    exact if_neg hx
  refine ⟨contDiff_iff_contDiffAt.2 fun θ => ?_, fun θ => ?_, fun s t e => ?_, fun θ => ?_⟩
  · by_cases h0 : Real.sin (π * θ) = 0
    · exact isLoop_poleCircle.contDiff.contDiffAt.congr_of_eventuallyEq
        (eventually_closing_eq_poleCircle hfar h0)
    · have hsm : ContDiffAt ℝ ∞
          (fun x : ℝ => (I - g (-(Real.cos (π * x) / Real.sin (π * x))))⁻¹) θ :=
        (contDiffAt_const.sub (hg.contDiffAt.comp θ
          (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
            (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt h0).neg))).inv
          (hne _)
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards
        [(show Continuous fun x : ℝ => Real.sin (π * x) by fun_prop).continuousAt.eventually_ne
        h0] with x hx
      exact if_neg hx
  · simp only [closing, show π * (θ + 1) = π * θ + π by ring, Real.sin_add_pi, Real.cos_add_pi,
      neg_eq_zero, neg_div_neg_eq]
  · by_cases hs : Real.sin (π * s) = 0 <;> by_cases ht : Real.sin (π * t) = 0
    · obtain ⟨m, rfl⟩ := sin_pi_mul_eq_zero hs
      obtain ⟨n, rfl⟩ := sin_pi_mul_eq_zero ht
      exact ⟨n - m, by push_cast; ring⟩
    · rw [closing, closing, if_pos hs, if_neg ht] at e
      exact absurd (inv_eq_zero.1 e.symm) (hne _)
    · rw [closing, closing, if_neg hs, if_pos ht] at e
      exact absurd (inv_eq_zero.1 e) (hne _)
    · rw [closing, closing, if_neg hs, if_neg ht, inv_inj, sub_right_inj] at e
      have e' := neg_inj.1 (hinj e)
      rw [div_eq_div_iff hs ht] at e'
      obtain ⟨m, hm⟩ := sin_pi_mul_eq_zero (θ := t - s) (by
        rw [mul_sub, Real.sin_sub]; linarith)
      exact ⟨m, by linarith⟩
  · by_cases h0 : Real.sin (π * θ) = 0
    · rw [(eventually_closing_eq_poleCircle hfar h0).deriv_eq]
      exact isLoop_poleCircle.deriv_ne θ
    · rw [(hcot θ h0).deriv, neg_neg]
      exact div_ne_zero (smul_ne_zero (div_ne_zero Real.pi_ne_zero (pow_ne_zero 2 h0)) (hd _))
        (pow_ne_zero 2 (hne _))

/-- The round circle winds once round the points inside and not round those outside. -/
lemma hasLogShift_circle_sub {q : ℂ} (hq : ‖q‖ ≠ 1) :
    HasLogShift (fun t => circleMap 0 1 (2 * π * t) - q) (if ‖q‖ < 1 then 1 else 0) := by
  have hc := isLoop_circle.contDiff.continuous
  have hper : ∀ t, circleMap 0 1 (2 * π * (t + 1)) = circleMap 0 1 (2 * π * t) :=
    isLoop_circle.periodic
  have hnorm : ∀ t, ‖circleMap 0 1 (2 * π * t)‖ = 1 := fun t => by
    simp [norm_circleMap_zero]
  have hst := Real.smoothTransition.continuous
  split_ifs with h
  · have := hasLogShift_of_homotopy
      (F := fun s t => circleMap 0 1 (2 * π * t) - (Real.smoothTransition s : ℂ) * q)
      (by fun_prop) (fun s t => by simp only [hper t]) (fun s t e => ?_) (k := 1) (a := 0) ?_ 1
    · simpa using this
    · have h1 := hnorm t
      rw [sub_eq_zero.1 e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg s)] at h1
      nlinarith [Real.smoothTransition.le_one s, norm_nonneg q]
    · convert hasLogShift_exp 0 1 using 1
      funext t
      simp [circleMap]
      ring_nf
  · have hq1 : 1 < ‖q‖ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hq)
    have := hasLogShift_of_homotopy
      (F := fun s t => (Real.smoothTransition s : ℂ) * circleMap 0 1 (2 * π * t) - q)
      (by fun_prop) (fun s t => by simp only [hper t]) (fun s t e => ?_) (k := 0) (a := 0) ?_ 1
    · simpa using this
    · have h1 := congrArg norm (sub_eq_zero.1 e)
      rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg s)] at h1
      linarith [Real.smoothTransition.le_one s]
    · convert hasLogShift_exp (Complex.log (-q)) 0 using 1
      funext t
      simp [Complex.exp_log (show -q ≠ 0 from neg_ne_zero.2 fun e => by simp [e] at hq1; linarith)]

/-- A line below height one closes up to a loop isotopic to the circle through `0` with the same
parameter. -/
theorem isotopic_poleCircle_closing (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (hd : ∀ t, deriv g t ≠ 0) (hfar : ∀ t, R ≤ |t| → g t = t) (him : ∀ t, (g t).im < 1) :
    LoopIsotopic poleCircle (closing g) := by
  have hl := isLoop_closing hg hinj hd hfar him
  rcases hl.exists_isotopic_circle with h | h
  swap
  · exact isotopic_poleCircle.symm.trans h
  exfalso
  -- a point just below the pole
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_isMinOn
    (nonempty_Icc.2 (by linarith [abs_nonneg R]))
    (f := fun t => min ((1 - (g t).im) / normSq (I - g t)) (1 / normSq (I - t)))
    ((((continuous_const.sub (continuous_im.comp hg.continuous)).div
        (continuous_normSq.comp (continuous_const.sub hg.continuous)) fun t => by
          simp only [comp_apply, ne_eq, normSq_eq_zero]
          exact fun e => (him t).ne (by rw [← sub_eq_zero.1 e, I_im])).min
      (continuous_const.div (continuous_normSq.comp (continuous_const.sub
        continuous_ofReal)) fun t => by
          simp only [comp_apply, ne_eq, normSq_eq_zero]
          exact fun e => by simpa using congrArg Complex.im e)).continuousOn)
  set δ₀ := min ((1 - (g t₀).im) / normSq (I - g t₀)) (1 / normSq (I - t₀))
  have hδ₀ : 0 < δ₀ := by
    refine lt_min (div_pos (by linarith [him t₀]) (normSq_pos.2 fun e => ?_))
      (one_div_pos.2 (normSq_pos.2 fun e => by simpa using congrArg Complex.im e))
    exact (him t₀).ne (by rw [← sub_eq_zero.1 e, I_im])
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ < δ₀ ∧ δ < 1 / 2 :=
    ⟨min δ₀ (1 / 2) / 2, by positivity, by linarith [min_le_left δ₀ (1 / 2)],
      by linarith [min_le_right δ₀ (1 / 2)]⟩
  have hpos : ∀ t, ‖((1 : ℂ) - 2 * δ)‖ ≠ ‖circleMap 0 1 t‖ := fun t => by
    rw [show ((1 : ℂ) - 2 * δ) = ((1 - 2 * δ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      norm_circleMap_zero, abs_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hC0 : ∀ θ, poleCircle θ + δ * I ≠ 0 := fun θ e => by
    refine hpos (-(2 * π * θ)) (congrArg norm ?_)
    rw [poleCircle_eq] at e
    linear_combination (2 * I) * e + (1 - 2 * (δ : ℂ) - circleMap 0 1 (-(2 * π * θ))) * I_sq
  -- there the loop winds once clockwise
  have hclock : HasLogShift (fun θ => closing g θ + δ * I) (-1) := by
    have hst := Real.smoothTransition.continuous
    have hcc := hl.contDiff.continuous
    have hpc := isLoop_poleCircle.contDiff.continuous
    have := hasLogShift_of_homotopy (F := fun s θ =>
      (1 - (Real.smoothTransition s : ℂ)) * poleCircle θ +
        (Real.smoothTransition s : ℂ) * closing g θ + δ * I)
      (by fun_prop) (fun s θ => by simp only [hl.periodic θ, isLoop_poleCircle.periodic θ])
      (fun s θ e => ?_) (k := -1) (a := 0) ?_ 1
    · simpa using this
    · by_cases hsame : closing g θ = poleCircle θ
      · refine hC0 θ ?_
        rw [← e, hsame]; ring
      have h0 : Real.sin (π * θ) ≠ 0 := fun h0 => hsame (by simp [closing, poleCircle, h0])
      rw [closing, if_neg h0, poleCircle_eq_inv h0] at hsame e
      set t := -(Real.cos (π * θ) / Real.sin (π * θ))
      have ht : t ∈ Icc (-|R|) |R| := abs_le.1 (le_of_lt (lt_of_not_ge fun hle =>
        hsame (by rw [hfar t ((le_abs_self R).trans hle)])))
      have hm : δ₀ ≤ _ := hmin ht
      rw [le_min_iff] at hm
      have him' := congrArg Complex.im e
      simp [Complex.inv_im] at him'
      rw [← neg_sub ((g t).im) 1, neg_div] at hm
      have h1 := Real.smoothTransition.nonneg s
      have h2 := Real.smoothTransition.le_one s
      rw [neg_div] at him'
      nlinarith [hm.1, hm.2]
    · have hq : ‖((1 - 2 * δ : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      have h1 := ((hasLogShift_circle_sub hq.ne).comp_neg).const_mul
        (c := I / 2) (div_ne_zero I_ne_zero two_ne_zero)
      rw [if_pos hq] at h1
      convert h1 using 1
      funext θ
      simp [Real.smoothTransition.zero, poleCircle_eq]
      ring
  -- but an isotopy from the round circle would make it wind otherwise
  obtain ⟨T, -, hT⟩ := h.exists_motion
  set q := T.invFun 1 (-(δ * I))
  have hq : ∀ θ, circleMap 0 1 (2 * π * θ) ≠ q := fun θ e => by
    have h1 := hT θ
    rw [e, T.right_inv] at h1
    by_cases hsame : closing g θ = poleCircle θ
    · exact hC0 θ (by rw [← hsame, ← h1]; ring)
    · obtain ⟨η, -, hη, hne⟩ := hclock
      exact Complex.exp_ne_zero _ ((hη θ).trans (show closing g θ + δ * I = 0 by rw [← h1]; ring))
  have hq1 : ‖q‖ ≠ 1 := fun e => by
    obtain ⟨x, hx⟩ : q ∈ range (circleMap 0 1) := by rw [range_circleMap]; simp [e]
    exact hq (x / (2 * π)) (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hx])
  have hinjT : ∀ s, Injective (T.toFun s) := fun s => LeftInverse.injective (T.left_inv s)
  have hTc : Continuous fun p : ℝ × ℂ => T.toFun p.1 p.2 := T.contMDiff_toFun.continuous
  have hcirc := isLoop_circle.contDiff.continuous
  have := hasLogShift_of_homotopy
    (F := fun s θ => T.toFun s (circleMap 0 1 (2 * π * θ)) - T.toFun s q)
    ((hTc.comp (continuous_fst.prodMk (hcirc.comp continuous_snd))).sub
      (hTc.comp (continuous_fst.prodMk continuous_const)))
    (fun s θ => by simp only [isLoop_circle.periodic θ]; )
    (fun s θ e => hq θ (hinjT s (sub_eq_zero.1 e)))
    (a := 0) (k := if ‖q‖ < 1 then 1 else 0) (by simpa [T.zero] using hasLogShift_circle_sub hq1) 1
  simp only [hT, q, T.right_inv, sub_neg_eq_add] at this
  have := this.unique hclock
  split_ifs at this

end Canon.PlaneCurves

end
