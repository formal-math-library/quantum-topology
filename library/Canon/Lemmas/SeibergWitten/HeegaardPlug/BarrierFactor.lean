/-
A function that grows fast enough to be a factor of a barrier.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Factors of barriers

The lines behind the pages of a plug come to the necks of small handles after a time `D`, and their
distance from the curves of the diagram decreases like `exp (-2 t / μ)`. We find a function of the
time that grows so fast that its product with the square of the distance increases. In the neck, up
to the radius `R`, it is almost constant.

## Main result

* `SeibergWitten.HeegaardPlug.exists_barrierFactor`: the function.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The slope of the smooth transition function is at most four. -/
private theorem deriv_smoothTransition_le (x : ℝ) : deriv Real.smoothTransition x ≤ 4 := by
  have hd (y : ℝ) : HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hle (y : ℝ) : y⁻¹ ^ 2 * expNegInvGlue y ≤ 4 * Real.exp (-2) := by
    rcases le_or_gt y 0 with hy | hy
    · rw [expNegInvGlue.zero_of_nonpos hy, mul_zero]
      positivity
    · have h1 : (y⁻¹ / 2) ^ 2 ≤ Real.exp (y⁻¹ / 2 - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (y⁻¹ / 2 - 1)]) 2
      rw [← Real.exp_nat_mul] at h1
      have h2 : Real.exp (-2) = Real.exp ((2 : ℕ) * (y⁻¹ / 2 - 1)) * Real.exp (-y⁻¹) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [expNegInvGlue, if_neg hy.not_ge, h2]
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y⁻¹)).le]
  have hge (y : ℝ) (hy : 1 / 2 ≤ y) : Real.exp (-2) ≤ expNegInvGlue y := by
    have h0 : 0 < y := by linarith
    rw [expNegInvGlue, if_neg h0.not_ge]
    gcongr
    exact (inv_anti₀ (by norm_num) hy).trans_eq (by norm_num)
  have hs : Real.exp (-2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
    rcases le_total (1 / 2) x with h | h
    · linarith [hge x h, expNegInvGlue.nonneg (1 - x)]
    · linarith [hge (1 - x) (by linarith), expNegInvGlue.nonneg x]
  have h0 := Real.smoothTransition.pos_denom x
  have h1 := (hd x).div ((hd x).add ((hd (1 - x)).comp_const_sub 1 x)) h0.ne'
  have h2 : deriv Real.smoothTransition x = _ := h1.deriv
  rw [h2, div_le_iff₀ (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right (hle x) (expNegInvGlue.nonneg (1 - x)),
    mul_le_mul_of_nonneg_right (hle (1 - x)) (expNegInvGlue.nonneg x),
    mul_le_mul_of_nonneg_right hs h0.le]

/-- At the point `x` the value `v` and the slope `d` are allowed for a factor of a barrier. -/
private structure IsFactorAt (b k x v d : ℝ) : Prop where
  pos : 0 < v
  le_exp : v ≤ 4 * Real.exp (4 * max x 0)
  sq_le : Real.exp (-2 * max x 0) * v ^ 2 ≤ 8 * d
  le_slope : 0 < x → b * Real.exp (2 * x) ≤ d
  slope_le : Real.exp (-2 * max x 0) * d ≤ k

/-- The bound for the slope can be made larger. -/
private theorem IsFactorAt.mono {b k k' x v d : ℝ} (h : IsFactorAt b k x v d) (hk : k ≤ k') :
    IsFactorAt b k' x v d :=
  ⟨h.pos, h.le_exp, h.sq_le, h.le_slope, h.slope_le.trans hk⟩

/-- Factors can be joined, if the second one is larger. -/
private theorem IsFactorAt.join {b k ε x : ℝ} {f g η : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hη : DifferentiableAt ℝ η x) (h0 : η x ∈ Icc 0 1)
    (h1 : deriv η x ∈ Icc 0 4) (hfg : f x ≤ g x)
    (hε : Real.exp (-2 * max x 0) * (4 * (g x - f x)) ≤ ε)
    (hf' : IsFactorAt b k x (f x) (deriv f x)) (hg' : IsFactorAt b k x (g x) (deriv g x)) :
    IsFactorAt b (k + ε) x ((1 - η x) * f x + η x * g x)
      (deriv (fun x => (1 - η x) * f x + η x * g x) x) := by
  have h2 : deriv (fun x => (1 - η x) * f x + η x * g x) x =
      (1 - η x) * deriv f x + η x * deriv g x + deriv η x * (g x - f x) := by
    refine (((hη.hasDerivAt.const_sub 1).mul hf.hasDerivAt).add
      (hη.hasDerivAt.mul hg.hasDerivAt)).deriv.trans ?_
    ring
  have h3 : 0 ≤ 1 - η x := sub_nonneg.2 h0.2
  have h4 : 0 ≤ deriv η x * (g x - f x) := mul_nonneg h1.1 (sub_nonneg.2 hfg)
  rw [h2]
  refine ⟨?_, ?_, ?_, fun hx => ?_, ?_⟩
  · linarith [mul_nonneg h0.1 (sub_nonneg.2 hfg), hf'.pos]
  · linarith [mul_nonneg h3 (sub_nonneg.2 hfg), hg'.le_exp]
  · have h5 : ((1 - η x) * f x + η x * g x) ^ 2 ≤ (1 - η x) * f x ^ 2 + η x * g x ^ 2 := by
      linarith [mul_nonneg (mul_nonneg h0.1 h3) (sq_nonneg (f x - g x))]
    linarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-2 * max x 0)).le,
      mul_le_mul_of_nonneg_left hf'.sq_le h3, mul_le_mul_of_nonneg_left hg'.sq_le h0.1]
  · linarith [mul_le_mul_of_nonneg_left (hf'.le_slope hx) h3,
      mul_le_mul_of_nonneg_left (hg'.le_slope hx) h0.1]
  · have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.2 hfg))
      (Real.exp_pos (-2 * max x 0)).le
    linarith [mul_le_mul_of_nonneg_left hf'.slope_le h3,
      mul_le_mul_of_nonneg_left hg'.slope_le h0.1]

/-- Before the edge of a page. -/
private theorem isFactorAt_page {b x : ℝ} (hb : 0 ≤ b) (hb' : b * Real.exp 2 ≤ 1 / 4) (hx : x ≤ 1) :
    IsFactorAt b (5 / 2) x (4 / (4 - x)) (4 / (4 - x) ^ 2) := by
  have h1 : 0 < 4 - x := by linarith
  have h2 : 4 / (4 - x) ≤ 4 := (div_le_iff₀ h1).2 (by linarith)
  have h3 : Real.exp (-2 * max x 0) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [le_max_right x 0])
  have h4 : 0 ≤ 4 / (4 - x) ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, fun h0 => ?_, ?_⟩
  · linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * max x 0)]
  · have h5 : (4 / (4 - x)) ^ 2 = 4 * (4 / (4 - x) ^ 2) := by rw [div_pow]; ring
    rw [h5]
    nlinarith
  · have h5 : 1 / 4 ≤ 4 / (4 - x) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hb).trans (hb'.trans h5)
  · have h5 : 4 / (4 - x) ^ 2 ≤ 5 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_of_le_one_left h4 h3).trans h5

/-- Behind the edge of a page. -/
private theorem isFactorAt_neck {b x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4) (hx : 0 ≤ x) :
    IsFactorAt b (5 / 2) x (5 / 2 - Real.exp (-2 * x) + b * (Real.exp (2 * x) - 1))
      (2 * Real.exp (-2 * x) + 2 * b * Real.exp (2 * x)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (2 * x) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ Real.one_le_exp (by positivity)
  have hy' : Real.exp (-2 * x) = y⁻¹ := by rw [hy, ← Real.exp_neg]; ring_nf
  have hyi : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
  have hy0 : 0 < y⁻¹ := by positivity
  have hyy : y⁻¹ * y = 1 := inv_mul_cancel₀ (by positivity)
  have hb1 := mul_nonneg hb (sub_nonneg.2 hy1)
  have hb0 := mul_nonneg hb (zero_le_one.trans hy1)
  have hb2 := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hy1)
  rw [hy', ← hy]
  refine ⟨by linarith, ?_, ?_, fun h0 => ?_, ?_⟩
  · have h1 : y ≤ Real.exp (4 * max x 0) :=
      hy ▸ Real.exp_le_exp.2 (by rw [max_eq_left hx]; linarith)
    linarith
  · have h1 : (5 / 2 - y⁻¹ + b * (y - 1)) ^ 2 ≤ (5 / 2 + b * y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : y⁻¹ * (5 / 2 + b * y) ^ 2 = 25 / 4 * y⁻¹ + 5 * b + b * (b * y) := by
      linear_combination (5 * b + b ^ 2 * y) * hyy
    have h3 : b * (b * y) ≤ b * y := mul_le_of_le_one_left hb0 (by linarith)
    rw [max_eq_left hx, hy']
    linarith [mul_le_mul_of_nonneg_left h1 hy0.le]
  · rw [← hy]
    linarith
  · have h1 : y⁻¹ * (2 * y⁻¹ + 2 * b * y) = 2 * (y⁻¹ * y⁻¹) + 2 * b := by
      linear_combination 2 * b * hyy
    rw [max_eq_left hx, hy', h1]
    linarith [mul_le_one₀ hyi hy0.le hyi]

/-- A factor behind the edge of a page, which grows like the square of the height of the neck. -/
private theorem exists_factor_edge {b : ℝ} (hb : 0 ≤ b) (hb' : b * Real.exp 2 ≤ 1 / 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ≤ 0, f x = 4 / (4 - x)) ∧
      ∀ x, IsFactorAt b (19 / 2) x (f x) (deriv f x) ∧ f x ≤ 5 / 2 + b * Real.exp (2 * x) := by
  let p (x : ℝ) : ℝ := 4 / (4 - x)
  let q (x : ℝ) : ℝ := 5 / 2 - Real.exp (-2 * x) + b * (Real.exp (2 * x) - 1)
  let η := Real.smoothTransition
  let f (x : ℝ) : ℝ := (1 - η x) * p x + η x * q x
  have hb4 : b ≤ 1 / 4 :=
    (le_mul_of_one_le_right hb (Real.one_le_exp (by norm_num))).trans hb'
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff
  have hp (x : ℝ) (hx : x < 4) : HasDerivAt p (4 / (4 - x) ^ 2) x := by
    refine (((hasDerivAt_id x).const_sub 4).inv (by simp; linarith)).const_mul 4 |>.congr_deriv ?_
    simp
    ring
  have hq (x : ℝ) : HasDerivAt q (2 * Real.exp (-2 * x) + 2 * b * Real.exp (2 * x)) x := by
    refine ((((hasDerivAt_id x).const_mul (-2)).exp.const_sub (5 / 2)).add
      ((((hasDerivAt_id x).const_mul 2).exp.sub_const 1).const_mul b)).congr_deriv ?_
    simp
    ring
  have h0 (x : ℝ) (hx : x ≤ 0) : f x = p x := by
    simp [f, η, Real.smoothTransition.zero_of_nonpos hx]
  have h1 (x : ℝ) (hx : 1 ≤ x) : f x = q x := by
    simp [f, η, Real.smoothTransition.one_of_one_le hx]
  have hpq (x : ℝ) (hx : x ∈ Icc 0 1) : p x ≤ q x := by
    have h2 : 4 / (4 - x) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith [hx.2])]
      linarith [hx.2]
    have h3 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.1])
    simp only [p, q]
    linarith [mul_nonneg hb (sub_nonneg.2 (Real.one_le_exp (by linarith [hx.1] : 0 ≤ 2 * x)))]
  have hqp (x : ℝ) (hx : x ∈ Icc 0 1) : q x - p x ≤ 7 / 4 := by
    have h2 : 1 ≤ 4 / (4 - x) := (one_le_div (by linarith [hx.2])).2 (by linarith [hx.1])
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hx.2] : 2 * x ≤ 2)) hb
    simp only [p, q]
    linarith [Real.exp_pos (-2 * x)]
  have hqb (x : ℝ) : q x ≤ 5 / 2 + b * Real.exp (2 * x) := by
    simp only [q]
    linarith [Real.exp_pos (-2 * x)]
  have hqs : ContDiff ℝ ∞ q := by fun_prop
  refine ⟨f, contDiff_iff_contDiffAt.2 fun x => ?_, h0, fun x => ?_⟩
  · rcases lt_or_ge x 4 with hx | hx
    · exact ((contDiffAt_const.sub hη.contDiffAt).mul (contDiffAt_const.div
        (contDiffAt_const.sub contDiffAt_id) (by simp; linarith))).add
          (hη.contDiffAt.mul hqs.contDiffAt)
    · exact hqs.contDiffAt.congr_of_eventuallyEq
        ((eventually_gt_nhds (by linarith : 1 < x)).mono fun y hy => h1 y hy.le)
  · rcases lt_or_ge x 0 with hx | hx
    · have h2 : f =ᶠ[𝓝 x] p := (eventually_lt_nhds hx).mono fun y hy => h0 y hy.le
      rw [h2.deriv_eq, (hp x (by linarith)).deriv, h0 x hx.le]
      refine ⟨(isFactorAt_page hb hb' (by linarith)).mono (by norm_num), ?_⟩
      have h3 : p x ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith [mul_nonneg hb (Real.exp_pos (2 * x)).le]
    rcases le_or_gt x 1 with hx1 | hx1
    · refine ⟨(IsFactorAt.join (k := 5 / 2) (ε := 7) (hp x (by linarith)).differentiableAt
        (hq x).differentiableAt (hη.differentiable (by simp) x) ⟨Real.smoothTransition.nonneg x,
          Real.smoothTransition.le_one x⟩ ⟨Real.smoothTransition.monotone.deriv_nonneg,
            deriv_smoothTransition_le x⟩ (hpq x ⟨hx, hx1⟩) ?_ ?_ ?_).mono (by norm_num), ?_⟩
      · have h2 : Real.exp (-2 * max x 0) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith [le_max_right x 0])
        linarith [hqp x ⟨hx, hx1⟩, mul_le_of_le_one_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (sub_nonneg.2 (hpq x ⟨hx, hx1⟩))) h2]
      · rw [(hp x (by linarith)).deriv]
        exact isFactorAt_page hb hb' hx1
      · rw [(hq x).deriv]
        exact isFactorAt_neck hb hb4 hx
      · have h3 : f x = q x - (1 - η x) * (q x - p x) := by
          simp only [f]
          ring
        linarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one x))
          (sub_nonneg.2 (hpq x ⟨hx, hx1⟩)), hqb x]
    · have h2 : f =ᶠ[𝓝 x] q := (eventually_gt_nhds hx1).mono fun y hy => h1 y hy.le
      rw [h2.deriv_eq, (hq x).deriv, h1 x hx1.le]
      exact ⟨(isFactorAt_neck hb hb4 hx).mono (by norm_num), hqb x⟩

/-- In the handle. -/
private theorem isFactorAt_handle {b x v d μ M c c' κ : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hx : 0 ≤ x)
    (hκ : Real.exp (-2 * x) ≤ κ * μ ^ 2) (hv : v ∈ Ioc 0 (2 * M / μ))
    (hd : d ∈ Icc (M * c / μ) (M * c' / μ)) (h0 : 0 ≤ d) (h1 : M * κ ^ 2 * μ ^ 3 ≤ 2)
    (h2 : κ * M * μ ≤ 2 * c) (h3 : κ * M * c' * μ ≤ 1) (hb : b * Real.exp (2 * x) ≤ M * c / μ) :
    IsFactorAt b 1 x v d := by
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-2 * x) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ Real.exp_pos _
  have hy4 : Real.exp (4 * x) = (y ^ 2)⁻¹ := by
    rw [hy, ← Real.exp_nat_mul, ← Real.exp_neg]
    ring_nf
  rw [← hy] at hκ
  refine ⟨hv.1, ?_, ?_, fun _ => hb.trans hd.1, ?_⟩
  · rw [max_eq_left hx, hy4]
    refine hv.2.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hμ (by positivity)]
    have h4 : y ^ 2 ≤ (κ * μ ^ 2) ^ 2 := pow_le_pow_left₀ hy0.le hκ 2
    linarith [mul_le_mul_of_nonneg_left h4 hM.le, mul_le_mul_of_nonneg_right h1 hμ.le]
  · rw [max_eq_left hx, ← hy]
    have h4 : v ^ 2 ≤ (2 * M / μ) ^ 2 := pow_le_pow_left₀ hv.1.le hv.2 2
    have h5 : κ * μ ^ 2 * (2 * M / μ) ^ 2 = 4 * M / μ * (κ * M * μ) := by
      field_simp
      ring
    have h6 : 4 * M / μ * (2 * c) = 8 * (M * c / μ) := by ring
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * M / μ)
    calc y * v ^ 2 ≤ κ * μ ^ 2 * (2 * M / μ) ^ 2 :=
          mul_le_mul hκ h4 (sq_nonneg _) (hy0.le.trans hκ)
      _ ≤ 8 * d := by linarith [hd.1]
  · rw [max_eq_left hx, ← hy]
    calc y * d ≤ κ * μ ^ 2 * (M * c' / μ) := mul_le_mul hκ hd.2 h0 (hy0.le.trans hκ)
      _ = κ * M * c' * μ := by field_simp
      _ ≤ 1 := h3

/-- Factors, in units of `μ`. -/
private theorem exists_factor {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) {b M T s : ℝ} (hb : 0 ≤ b)
    (hb' : b * Real.exp 2 ≤ 1 / 4) (hT : s + 1 ≤ T) (hM : 0 ≤ M)
    (hbM : 5 / 2 + b * Real.exp (2 * T) ≤ M)
    (hMT : ∀ x ≥ T - (s + 1), Real.exp (-2 * x) * (8 * M) ≤ 1 / 2) :
    let r (x : ℝ) : ℝ := M * (1 + 1 / (1 + R (T - x) ^ 2))
    (∀ x ∈ Ico (T - (s + 1)) T, IsFactorAt b 1 x (r x) (deriv r x)) →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ≤ 0, f x = 4 / (4 - x)) ∧
        (∀ x ∈ Ico (T - s) T, f x = r x) ∧ ∀ x < T, IsFactorAt b 10 x (f x) (deriv f x) ∧
          f x ≤ r x ∧ (x ≤ T - (s + 1) → f x ≤ M) := by
  intro r hr
  obtain ⟨g, hg, hg0, hga⟩ := exists_factor_edge hb hb'
  let η (x : ℝ) : ℝ := Real.smoothTransition (x - (T - (s + 1)))
  let f (x : ℝ) : ℝ := (1 - η x) * g x + η x * r x
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hη' : Monotone η := fun x y h => Real.smoothTransition.monotone (sub_le_sub_right h _)
  have hη4 (x : ℝ) : deriv η x ≤ 4 :=
    (deriv_comp_sub_const (f := Real.smoothTransition) ..).trans_le (deriv_smoothTransition_le _)
  have hrs : ContDiff ℝ ∞ r := contDiff_const.mul (contDiff_const.add (contDiff_const.div
    (contDiff_const.add ((hR.comp (contDiff_const.sub contDiff_id)).pow 2)) fun x => by positivity))
  have hMr (x : ℝ) : M ≤ r x := le_mul_of_one_le_right hM (by simp; positivity)
  have hrM (x : ℝ) : r x ≤ 2 * M := by
    have h1 : 1 / (1 + R (T - x) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left h1 hM]
  have hgM (x : ℝ) (hx : x < T) : g x ≤ M := by
    refine (hga x).2.trans (le_trans ?_ hbM)
    gcongr
  have h0 (x : ℝ) (hx : x ≤ T - (s + 1)) : f x = g x := by
    simp [f, η, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  refine ⟨f, ((contDiff_const.sub hη).mul hg).add (hη.mul hrs), fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [h0 x (by linarith), hg0 x hx]
  · simp [f, η, Real.smoothTransition.one_of_one_le (by linarith [hx.1] : 1 ≤ x - (T - (s + 1)))]
  · refine ⟨?_, ?_, fun hxs => (h0 x hxs).trans_le (hgM x hx)⟩
    · rcases lt_or_ge x (T - (s + 1)) with hx1 | hx1
      · have h1 : f =ᶠ[𝓝 x] g := (eventually_lt_nhds hx1).mono fun y hy => h0 y hy.le
        rw [h1.deriv_eq, h0 x hx1.le]
        exact (hga x).1.mono (by norm_num)
      · refine (IsFactorAt.join (k := 19 / 2) (ε := 1 / 2) (hg.differentiable (by simp) x)
          (hrs.differentiable (by simp) x) (hη.differentiable (by simp) x)
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
              ⟨hη'.deriv_nonneg, hη4 x⟩ ((hgM x hx).trans (hMr x)) ?_ (hga x).1
                ((hr x ⟨hx1, hx⟩).mono (by norm_num))).mono (by norm_num)
        rw [max_eq_left (by linarith)]
        refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (hMT x hx1)
        linarith [hrM x, (hga x).1.pos]
    · have h1 : f x = r x - (1 - η x) * (r x - g x) := by
        simp only [f]
        ring
      linarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one (x - (T - (s + 1)))))
        (sub_nonneg.2 ((hgM x hx).trans (hMr x)))]

/-- A function that grows fast enough to be a factor of a barrier. -/
theorem exists_barrierFactor {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (hR' : ∀ t, 0 < deriv R t)
    (hR0 : 0 < R 0) {c₁ C₁ s : ℝ} (hc₁ : 0 < c₁) (C : ℝ) :
    ∃ M₀ > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ D, Real.exp (-2 * D / μ) ∈ Icc (c₁ * μ ^ 2) (C₁ * μ ^ 2) →
      ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ t ≤ 0, m t = 4 * μ / (4 * μ - t)) ∧
        (∀ t ∈ Ico (D - μ * s) D, m t = M₀ / μ * (1 + 1 / (1 + R ((D - t) / μ) ^ 2))) ∧
        ∀ t < D, 0 < m t ∧ m t ≤ M₀ / μ * (1 + 1 / (1 + R ((D - t) / μ) ^ 2)) ∧
          (t ≤ D - μ * (s + 1) → m t ≤ M₀ / μ) ∧ m t ≤ 4 * Real.exp (4 * max t 0 / μ) ∧
          Real.exp (-2 * max t 0 / μ) * m t ^ 2 ≤ 8 * μ * deriv m t ∧
          (0 < t → C ≤ Real.exp (-2 * t / μ) * deriv m t) ∧
          μ * (Real.exp (-2 * max t 0 / μ) * deriv m t) ≤ 10 := by
  have hRp (y : ℝ) (hy : 0 ≤ y) : 0 < R y :=
    hR0.trans_le ((strictMono_of_deriv_pos hR').monotone hy)
  have hR1 : Continuous (deriv R) := hR.continuous_deriv (by simp)
  have hR2 : Continuous fun y => 2 * R y * deriv R y / (1 + R y ^ 2) ^ 2 :=
    ((continuous_const.mul hR.continuous).mul hR1).div ((continuous_const.add
      (hR.continuous.pow 2)).pow 2) fun y => (by positivity : 0 < (1 + R y ^ 2) ^ 2).ne'
  have hR3 (y : ℝ) (hy : 0 ≤ y) : 0 < 2 * R y * deriv R y / (1 + R y ^ 2) ^ 2 := by
    have := hRp y hy
    have := hR' y
    positivity
  obtain ⟨c, hc, hcR⟩ := isCompact_Icc.exists_forall_le' (s := Icc 0 (s + 1)) (a := 0)
    hR2.continuousOn fun y hy => hR3 y hy.1
  obtain ⟨c', hcR'⟩ := isCompact_Icc.bddAbove_image (K := Icc 0 (s + 1)) hR2.continuousOn
  replace hcR' (y : ℝ) (hy : y ∈ Icc 0 (s + 1)) := hcR' (mem_image_of_mem _ hy)
  obtain ⟨M, hM⟩ : ∃ M, M = 5 / 2 + |C| / c₁ + |C| / (c₁ * c) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = C₁ * Real.exp (2 * (s + 1)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hev (k : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), k * μ < e :=
    (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const he
  refine ⟨M, hM0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev 1 one_pos, hev (|C| * Real.exp 2) (by norm_num :
    (0 : ℝ) < 1 / 4), hev κ one_pos, hev (M * κ ^ 2) two_pos, hev (κ * M) (by positivity :
      0 < 2 * c), hev (κ * M * c') one_pos, hev (κ * M) (by norm_num : (0 : ℝ) < 1 / 16)]
    with μ hμ h1 h2 h3 h4 h5 hc' h16 D hD
  have hμ0 : 0 < μ := hμ
  obtain ⟨T, hT⟩ : ∃ T, T = D / μ := ⟨_, rfl⟩
  have hDT : -2 * D / μ = -2 * T := by rw [hT]; ring
  rw [hDT] at hD
  have hx (x : ℝ) (hx : T - (s + 1) ≤ x) : Real.exp (-2 * x) ≤ κ * μ ^ 2 := by
    calc Real.exp (-2 * x) ≤ Real.exp (-2 * T + 2 * (s + 1)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-2 * T) * Real.exp (2 * (s + 1)) := Real.exp_add _ _
      _ ≤ C₁ * μ ^ 2 * Real.exp (2 * (s + 1)) := by gcongr; exact hD.2
      _ = κ * μ ^ 2 := by rw [hκ]; ring
  have hμμ : κ * μ ^ 2 < 1 := by
    have h6 : κ * μ ^ 2 = κ * μ * μ := by ring
    have h7 := (Real.exp_pos _).trans_le (hx _ le_rfl)
    rw [h6] at h7 ⊢
    exact mul_lt_one_of_nonneg_of_lt_one_left ((mul_pos_iff_of_pos_right hμ0).1 h7).le h3
      (by linarith)
  have hsT : s + 1 ≤ T := by
    have h6 := Real.exp_lt_one_iff.1 ((hx _ le_rfl).trans_lt hμμ)
    linarith
  have hT2 : Real.exp (2 * T) ≤ 1 / (c₁ * μ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (2 * T) * (c₁ * μ ^ 2) ≤ Real.exp (2 * T) * Real.exp (-2 * T) := by
          gcongr; exact hD.1
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hbT : |C| * μ * Real.exp (2 * T) ≤ |C| / c₁ / μ := by
    refine (mul_le_mul_of_nonneg_left hT2 (by positivity)).trans_eq ?_
    field_simp
  have hr (x : ℝ) : HasDerivAt (fun x => M / μ * (1 + 1 / (1 + R (T - x) ^ 2)))
      (M / μ * (2 * R (T - x) * deriv R (T - x) / (1 + R (T - x) ^ 2) ^ 2)) x := by
    have h6 := ((hR.differentiable (by simp) (T - x)).hasDerivAt.comp_const_sub T x)
    refine ((((hasDerivAt_const x (1 : ℝ)).div ((h6.pow 2).const_add 1)
      (by positivity : 0 < 1 + R (T - x) ^ 2).ne').const_add 1).const_mul (M / μ)).congr_deriv ?_
    simp
  have hbM : 5 / 2 + |C| * μ * Real.exp (2 * T) ≤ M / μ := by
    have h6 : 5 / 2 ≤ 5 / 2 / μ := le_div_self (by norm_num) hμ0 (by linarith)
    have h7 : 0 ≤ |C| / (c₁ * c) / μ := by positivity
    rw [hM, add_div, add_div]
    linarith
  have hMc : |C| / c₁ ≤ M * c := by
    have h6 : |C| / (c₁ * c) * c = |C| / c₁ := by field_simp
    have h7 : 0 ≤ (5 / 2 + |C| / c₁) * c := by positivity
    rw [hM, add_mul, h6]
    linarith
  have hrf (x : ℝ) (hx' : x ∈ Ico (T - (s + 1)) T) : IsFactorAt (|C| * μ) 1 x
      (M / μ * (1 + 1 / (1 + R (T - x) ^ 2)))
        (M / μ * (2 * R (T - x) * deriv R (T - x) / (1 + R (T - x) ^ 2) ^ 2)) := by
    have hx0 : T - x ∈ Icc 0 (s + 1) := ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
    have hMμ : 0 ≤ M / μ := by positivity
    refine isFactorAt_handle hμ0 hM0 (by linarith [hx'.1]) (hx x hx'.1) ⟨by positivity, ?_⟩
      ⟨?_, ?_⟩ (mul_nonneg hMμ (hR3 _ hx0.1).le) ?_ h5.le hc'.le ?_
    · have h6 : 1 / (1 + R (T - x) ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
      have h7 : 2 * M / μ = M / μ * (1 + 1) := by ring
      rw [h7]
      gcongr
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hcR _ hx0) hMμ
    · rw [mul_div_right_comm M c']
      exact mul_le_mul_of_nonneg_left (hcR' _ hx0) hMμ
    · have h6 : M * κ ^ 2 * μ ^ 3 = M * κ ^ 2 * μ * μ ^ 2 := by ring
      have h7 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le (by linarith)
      rw [h6]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ M * κ ^ 2 * μ) h7]
    · calc |C| * μ * Real.exp (2 * x) ≤ |C| * μ * Real.exp (2 * T) := by
            gcongr
            exact hx'.2.le
        _ ≤ |C| / c₁ / μ := hbT
        _ ≤ M * c / μ := by gcongr
  obtain ⟨f, hf, hf0, hfs, hfT⟩ := exists_factor hR (b := |C| * μ) (M := M / μ) (T := T) (s := s)
    (by positivity) (by linarith) hsT (by positivity) hbM (fun x hx' => by
      calc Real.exp (-2 * x) * (8 * (M / μ)) ≤ κ * μ ^ 2 * (8 * (M / μ)) := by
            gcongr
            exact hx x hx'
        _ = 8 * (κ * M * μ) := by field_simp
        _ ≤ 1 / 2 := by linarith) fun x hx => (hr x).deriv.symm ▸ hrf x hx
  have hd (t : ℝ) : deriv (fun t => f (t / μ)) t = deriv f (t / μ) / μ := by
    refine ((hf.differentiable (by simp) (t / μ)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const μ)).deriv.trans ?_
    ring
  have hDt (t : ℝ) : (D - t) / μ = T - t / μ := by rw [hT, sub_div]
  have hmax (t : ℝ) : max t 0 / μ = max (t / μ) 0 := by
    rw [← max_div_div_right hμ0.le, zero_div]
  have hlt (t u : ℝ) (h : t ≤ D - μ * u) : t / μ ≤ T - u := by
    rw [hT, div_le_iff₀ hμ0, sub_mul, div_mul_cancel₀ _ hμ0.ne']
    linarith
  refine ⟨fun t => f (t / μ), hf.comp (contDiff_id.div_const μ), fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · simp only [hf0 _ (div_nonpos_of_nonpos_of_nonneg ht hμ0.le)]
    have h6 : 4 * μ - t ≠ 0 := by linarith
    field_simp
  · rw [hDt]
    refine hfs _ ⟨?_, by rw [hT]; gcongr; exact ht.2⟩
    rw [hT, le_div_iff₀ hμ0, sub_mul, div_mul_cancel₀ _ hμ0.ne']
    linarith [ht.1]
  · obtain ⟨h6, h7, h8⟩ := hfT (t / μ) (by rw [hT]; gcongr)
    rw [hDt, hd]
    refine ⟨h6.pos, h7, fun h => h8 (hlt t _ h), ?_, ?_, fun h0 => ?_, ?_⟩
    · rw [mul_div_assoc, hmax]
      exact h6.le_exp
    · rw [mul_div_assoc, hmax, mul_assoc, mul_div_cancel₀ _ hμ0.ne']
      exact h6.sq_le
    · have h9 := h6.le_slope (by positivity)
      have h10 : -2 * t / μ = -(2 * (t / μ)) := by ring
      have h11 : C * μ * Real.exp (2 * (t / μ)) ≤ |C| * μ * Real.exp (2 * (t / μ)) := by
        gcongr
        exact le_abs_self C
      rw [h10, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hμ0]
      linarith
    · rw [mul_div_assoc, hmax, mul_left_comm, mul_div_cancel₀ _ hμ0.ne']
      exact h6.slope_le

end SeibergWitten.HeegaardPlug
