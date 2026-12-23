/-
Isotopy of a rectangle to a transition germ at one of its ends.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.Skein.WideStrip

/-!
# Isotopy of the rectangle to a transition germ

Let `Θ` be a smooth map of the plane that fixes the end edge `s = 0` of the rectangle
`[0, 1] × [-1, 1]` pointwise, maps the two side edges into the side lines near it, does not
decrease `s` below `0` and has invertible derivative along the end edge: the transition map
between two parametrisations of one band near a common end.  Then `Θ` agrees near the end edge
with the last member of a smooth family of diffeomorphisms of the rectangle onto itself that
starts at the identity, fixes the end edge and moves nothing away from it
(`Skein.RelKauffmanCylinder.exists_rect_isotopy`).

The family is `Φ u = A u ∘ B u` with `B u (s, t) = (s + u (b (s, t) - s), t)` and
`A u (s, t) = (s, t + u k (s) (a (s, t) - t))`, both fibrewise convex combinations of increasing
bijections of an interval:

* `b (·, t)` is a smooth family of increasing bijections of the line that is the first
  coordinate of `Θ` near `s = 0` and the identity away from it
  (`RectIsotopy.exists_germ_extension`).  As `Θ` may stretch, the germ is first joined to the
  multiplication by a constant `C` that dominates it, and this to the identity by one
  diffeomorphism of the line, the inverse of a contraction
  (`RectIsotopy.exists_contDiff_expansion`); no bound on a cut-off is needed.
* the inverses of `b (·, t)` form a smooth family (`RectIsotopy.exists_fibre_inverse`), so that
  `a (s, t)`, the second coordinate of `Θ` at the point with first coordinate `s`, is smooth;
  near `s = 0` it is an increasing bijection of `[-1, 1]` for every `s`, and `k` is an ordinary
  cut-off.
-/

open Set Filter
open scoped ContDiff Topology

namespace Skein

namespace RelKauffmanCylinder

namespace RectIsotopy

/-! ### One variable -/

/-- A continuous strictly increasing function that fixes the end points of an interval is a
bijection of the interval onto itself. -/
theorem bijOn_Icc_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) (ha : f a = a)
    (hb : f b = b) : BijOn f (Icc a b) (Icc a b) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, hm.injOn, fun y hy => ?_⟩
  · have := hm.monotoneOn (left_mem_Icc.2 hab) hx hx.1
    rwa [ha] at this
  · have := hm.monotoneOn hx (right_mem_Icc.2 hab) hx.2
    rwa [hb] at this
  · have h := intermediate_value_Icc hab hc
    rw [ha, hb] at h
    exact h hy

/-- A differentiable function whose derivative is at most `C` near the origin and which
vanishes at the origin stays on the side of `C * s` given by the sign of `s`. -/
theorem mul_sub_nonneg_of_deriv_le {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (h0 : φ 0 = 0)
    {s₀ C : ℝ} (hC : ∀ s, |s| ≤ s₀ → deriv φ s ≤ C) {s : ℝ} (hs : |s| ≤ s₀) :
    0 ≤ s * (C * s - φ s) := by
  have hs₀ : 0 ≤ s₀ := (abs_nonneg s).trans hs
  have hd : ∀ x, HasDerivAt (fun x => C * x - φ x) (C * 1 - deriv φ x) x := fun x =>
    ((hasDerivAt_id x).const_mul C).sub (hφ x).hasDerivAt
  have hmono : MonotoneOn (fun x => C * x - φ x) (Icc (-s₀) s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := hC x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
    linarith
  have hmem : s ∈ Icc (-s₀) s₀ := abs_le.1 hs
  have h0mem : (0 : ℝ) ∈ Icc (-s₀) s₀ := ⟨by linarith, hs₀⟩
  rcases le_total 0 s with h | h
  · have := hmono h0mem hmem h
    simp only [mul_zero, h0, sub_zero] at this
    exact mul_nonneg h this
  · have := hmono hmem h0mem h
    simp only [mul_zero, h0, sub_zero] at this
    exact mul_nonneg_of_nonpos_of_nonpos h this

/-- An increasing diffeomorphism of the line which is multiplication by `C ≥ 1` near the origin
and to its left, and the identity from `2 * y₀` on: the inverse of a contraction. -/
theorem exists_contDiff_expansion {C y₀ : ℝ} (hC : 1 ≤ C) (hy₀ : 0 < y₀) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ s, 0 < deriv P s) ∧ (∀ s, s ≤ y₀ / C → P s = C * s) ∧
      ∀ s, 2 * y₀ ≤ s → P s = s := by
  have hC0 : 0 < C := by linarith
  obtain ⟨M, hM, hMd, hMl, hMr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := y₀) (b := 2 * y₀) (by linarith) (f₀ := fun y => y / C) (f₁ := fun y => y)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (contDiff_id.div_const C).contDiffOn contDiff_id.contDiffOn
    (fun t _ => by simp [hC0]) (fun t _ => by simp)
    (fun t ht => div_le_self (by linarith [ht.1]) hC)
  have hsurj : Function.Surjective M := by
    refine hM.continuous.surjective ?_ ?_
    · exact tendsto_id.congr' ((eventually_ge_atTop (2 * y₀)).mono fun y hy => (hMr y hy).symm)
    · exact (tendsto_id.atBot_div_const hC0).congr'
        ((eventually_le_atBot y₀).mono fun y hy => (hMl y hy).symm)
  refine ⟨Function.invFun M, contDiff_iff_contDiffAt.2 fun s =>
    MonotoneInterpolation.contDiffAt_invFun hM hMd (hsurj s),
    fun s => MonotoneInterpolation.deriv_invFun_pos hM hMd (hsurj s), fun s hs => ?_,
    fun s hs => ?_⟩
  · have h1 : M (C * s) = s := by
      rw [hMl (C * s) (by rwa [le_div_iff₀ hC0, mul_comm] at hs), mul_div_cancel_left₀ s hC0.ne']
    conv_lhs => rw [← h1]
    exact MonotoneInterpolation.invFun_apply hMd _
  · conv_lhs => rw [← hMr s hs]
    exact MonotoneInterpolation.invFun_apply hMd _

/-! ### Two variables -/

/-- The derivative of a function of two real variables in the first variable. -/
theorem hasDerivAt_comp_mk_left {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (s, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- The derivative of a function of two real variables in the second variable. -/
theorem hasDerivAt_comp_mk_right {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- The derivative in the first variable of a smooth function is continuous. -/
theorem continuous_fderiv_apply {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ f p v :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A map of the plane that keeps the second coordinate has injective derivative where the
derivative of its first coordinate in the first variable does not vanish. -/
theorem injective_fderiv_prodMk_snd {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h : fderiv ℝ f p (1, 0) ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (f q, q.2)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (f q, q.2))
      ((fderiv ℝ f p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hf.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  intro v v' hv
  have h1 : fderiv ℝ f p v = fderiv ℝ f p v' := congrArg Prod.fst hv
  have h2 : v.2 = v'.2 := by
    have := congrArg Prod.snd hv
    exact this
  have h3 : fderiv ℝ f p ((v.1 - v'.1) • ((1 : ℝ), (0 : ℝ))) = 0 := by
    have : (v.1 - v'.1) • ((1 : ℝ), (0 : ℝ)) = v - v' := by ext <;> simp [h2]
    rw [this, map_sub, h1, sub_self]
  rw [map_smul, smul_eq_mul] at h3
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h)) h2

/-- A map of the plane that keeps the first coordinate has injective derivative where the
derivative of its second coordinate in the second variable does not vanish. -/
theorem injective_fderiv_prodMk_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h : fderiv ℝ f p (0, 1) ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, f q)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, f q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)) p :=
    hasFDerivAt_fst.prodMk hf.hasFDerivAt
  rw [hd.fderiv]
  intro v v' hv
  have h1 : fderiv ℝ f p v = fderiv ℝ f p v' := congrArg Prod.snd hv
  have h2 : v.1 = v'.1 := by
    have := congrArg Prod.fst hv
    exact this
  have h3 : fderiv ℝ f p ((v.2 - v'.2) • ((0 : ℝ), (1 : ℝ))) = 0 := by
    have : (v.2 - v'.2) • ((0 : ℝ), (1 : ℝ)) = v - v' := by ext <;> simp [h2]
    rw [this, map_sub, h1, sub_self]
  rw [map_smul, smul_eq_mul] at h3
  exact Prod.ext h2 (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h))

/-- A continuous function of two real variables that is positive on the segment
`{0} × [-1, 1]` is positive on a rectangle around it. -/
theorem exists_pos_of_pos_on_segment {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < g (0, t)) :
    ∃ s₀ ε₀ : ℝ, 0 < s₀ ∧ 0 < ε₀ ∧ ∀ s t, |s| ≤ s₀ → |t| ≤ 1 + ε₀ → 0 < g (s, t) := by
  have hU : IsOpen (g ⁻¹' Ioi 0) := isOpen_Ioi.preimage hg
  obtain ⟨u, v, hu, hv, h0u, hIv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hU (by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      rw [mem_singleton_iff] at hs
      subst hs
      exact h t ht)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  obtain ⟨r₁, hr₁, hr₁v⟩ := Metric.isOpen_iff.1 hv 1 (hIv ⟨by norm_num, le_rfl⟩)
  obtain ⟨r₂, hr₂, hr₂v⟩ := Metric.isOpen_iff.1 hv (-1) (hIv ⟨le_rfl, by norm_num⟩)
  refine ⟨r / 2, min r₁ r₂ / 2, by positivity, by positivity, fun s t hs ht => ?_⟩
  have hmin1 : min r₁ r₂ ≤ r₁ := min_le_left _ _
  have hmin2 : min r₁ r₂ ≤ r₂ := min_le_right _ _
  have hsu : s ∈ u := hru (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  have htv : t ∈ v := by
    rw [abs_le] at ht
    rcases le_or_gt t 1 with h1 | h1
    · rcases le_or_gt (-1) t with h2 | h2
      · exact hIv ⟨h2, h1⟩
      · refine hr₂v ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
    · refine hr₁v ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  exact huv (mk_mem_prod hsu htv)

/-- **Extension of a family of increasing germs.**  Let `f (s, t)` be smooth, vanish for `s = 0`
and have a derivative in `s` between `0` and `C` for `|s| ≤ s₀`.  Then there is a smooth family
`b (·, t)` of increasing bijections of the line that agrees with `f` near `s = 0` and is the
identity for `s ≥ θ`. -/
theorem exists_germ_extension {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ t, f (0, t) = 0)
    {s₀ C θ : ℝ} (hs₀ : 0 < s₀) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hd : ∀ s t, |s| ≤ s₀ → 0 < fderiv ℝ f (s, t) (1, 0) ∧ fderiv ℝ f (s, t) (1, 0) ≤ C) :
    ∃ (ηa : ℝ) (b : ℝ × ℝ → ℝ), 0 < ηa ∧ ηa ≤ s₀ ∧ ηa ≤ θ ∧ ContDiff ℝ ∞ b ∧
      (∀ s t, 0 < fderiv ℝ b (s, t) (1, 0)) ∧ (∀ t, Function.Surjective fun s => b (s, t)) ∧
      (∀ s t, |s| ≤ ηa → b (s, t) = f (s, t)) ∧ ∀ s t, θ ≤ s → b (s, t) = s := by
  have hC0 : 0 < C := by linarith
  obtain ⟨P, hP, hPd, hPl, hPr⟩ := exists_contDiff_expansion hC (half_pos hθ)
  have hPr' : ∀ s, θ ≤ s → P s = s := fun s hs => hPr s (by linarith)
  -- the two radii of the switch
  set ηb : ℝ := min s₀ (θ / 2 / (2 * C)) with hηb
  have hηb0 : 0 < ηb := lt_min hs₀ (by positivity)
  have hηbs : ηb ≤ s₀ := min_le_left _ _
  have hηbC : ηb ≤ θ / 2 / (2 * C) := min_le_right _ _
  have hηbC' : ηb ≤ θ / 2 / C := hηbC.trans (by
    rw [div_le_div_iff_of_pos_left (by positivity) (by positivity) hC0]
    linarith)
  have hηbθ : ηb ≤ θ / 2 := hηbC'.trans (div_le_self (by positivity) hC)
  have hab : (ηb / 2) ^ 2 < ηb ^ 2 := by nlinarith
  set w : ℝ → ℝ := fun s => MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2) (s ^ 2) with hw
  have hwc : ContDiff ℝ ∞ w :=
    (MonotoneInterpolation.contDiff_switch _ _).comp (contDiff_id.pow 2)
  have hw0 : ∀ s, |s| ≤ ηb / 2 → w s = 0 := fun s hs =>
    MonotoneInterpolation.switch_of_le hab (by rw [← sq_abs s]; gcongr)
  have hw1 : ∀ s, ηb ≤ |s| → w s = 1 := fun s hs =>
    MonotoneInterpolation.switch_of_ge hab (by rw [← sq_abs s]; gcongr)
  have hwd : ∀ s, HasDerivAt w
      (deriv (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) (s ^ 2) * (2 * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h2 : HasDerivAt (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2))
        (deriv (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) (s ^ 2)) (s ^ 2) :=
      ((MonotoneInterpolation.contDiff_switch _ _).differentiable (by simp) (s ^ 2)).hasDerivAt
    exact HasDerivAt.comp (h₂ := MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) s h2 h1
  set b : ℝ × ℝ → ℝ := fun q => (1 - w q.1) * f q + w q.1 * P q.1 with hb
  have hbc : ContDiff ℝ ∞ b :=
    ((contDiff_const.sub (hwc.comp contDiff_fst)).mul hf).add
      ((hwc.comp contDiff_fst).mul (hP.comp contDiff_fst))
  have hbdiff : ∀ q, DifferentiableAt ℝ b q := fun q => hbc.differentiable (by simp) q
  have hfdiff : ∀ q, DifferentiableAt ℝ f q := fun q => hf.differentiable (by simp) q
  have hbP : ∀ s t, ηb ≤ |s| → b (s, t) = P s := fun s t hs => by
    simp only [hb, hw1 s hs]
    ring
  refine ⟨ηb / 2, b, by positivity, by linarith, by linarith, hbc, fun s t => ?_, fun t => ?_,
    fun s t hs => ?_, fun s t hs => ?_⟩
  · -- the derivative in `s` is positive
    have hslice := hasDerivAt_comp_mk_left (hbdiff (s, t))
    rcases le_or_gt |s| ηb with hs | hs
    · have hfs := hasDerivAt_comp_mk_left (hfdiff (s, t))
      have hPs : HasDerivAt P (deriv P s) s := (hP.differentiable (by simp) s).hasDerivAt
      have hcomp : HasDerivAt (fun s => b (s, t))
          ((0 - deriv (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) (s ^ 2) * (2 * s)) *
              f (s, t) + (1 - w s) * fderiv ℝ f (s, t) (1, 0) +
            (deriv (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) (s ^ 2) * (2 * s) * P s +
              w s * deriv P s)) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hwd s)).mul hfs).add ((hwd s).mul hPs)
      rw [hslice.unique hcomp]
      have hPCs : P s = C * s := hPl s ((le_abs_self s).trans (hs.trans hηbC'))
      have hdom : 0 ≤ s * (C * s - f (s, t)) := by
        refine mul_sub_nonneg_of_deriv_le (φ := fun s => f (s, t))
          (fun x => (hasDerivAt_comp_mk_left (hfdiff (x, t))).differentiableAt) (hf0 t)
          (fun x hx => ?_) (hs.trans hηbs)
        rw [(hasDerivAt_comp_mk_left (hfdiff (x, t))).deriv]
        exact (hd x t hx).2
      have hsw := MonotoneInterpolation.deriv_switch_nonneg hab (s ^ 2)
      have hw01 : 0 ≤ w s ∧ w s ≤ 1 :=
        ⟨MonotoneInterpolation.switch_nonneg _ _ _, MonotoneInterpolation.switch_le_one _ _ _⟩
      have hfpos := (hd s t (hs.trans hηbs)).1
      have hPpos := hPd s
      have hmain : 0 < (1 - w s) * fderiv ℝ f (s, t) (1, 0) + w s * deriv P s := by
        rcases lt_or_ge (w s) 1 with h1 | h1
        · have := mul_pos (sub_pos.2 h1) hfpos
          have := mul_nonneg hw01.1 hPpos.le
          linarith
        · have h1' : w s = 1 := le_antisymm hw01.2 h1
          rw [h1']
          linarith
      have hextra : 0 ≤ deriv (MonotoneInterpolation.switch ((ηb / 2) ^ 2) (ηb ^ 2)) (s ^ 2) *
          (2 * (s * (C * s - f (s, t)))) := mul_nonneg hsw (by linarith)
      rw [hPCs]
      linarith
    · have hev : (fun s => b (s, t)) =ᶠ[𝓝 s] P := by
        have hopen : IsOpen {x : ℝ | ηb < |x|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hs] with x hx using hbP x t (le_of_lt hx)
      rw [← hslice.deriv, hev.deriv_eq]
      exact hPd s
  · -- each slice is onto
    have hcont : Continuous fun s => b (s, t) := hbc.continuous.comp (by fun_prop)
    refine hcont.surjective ?_ ?_
    · refine tendsto_id.congr' ((eventually_ge_atTop θ).mono fun s hs => ?_)
      change s = b (s, t)
      rw [hbP s t (by rw [abs_of_nonneg (by linarith)]; linarith), hPr' s hs]
    · refine (tendsto_id.const_mul_atBot hC0).congr'
        ((eventually_le_atBot (-ηb)).mono fun s hs => ?_)
      have h2 : 0 < θ / 2 / C := by positivity
      change C * s = b (s, t)
      rw [hbP s t (by rw [abs_of_nonpos (by linarith)]; linarith), hPl s (by linarith)]
  · simp only [hb, hw0 s hs]
    ring
  · rw [hbP s t (by rw [abs_of_nonneg (by linarith)]; linarith), hPr' s hs]

/-- **Inverse of a family of increasing bijections.**  A smooth family `b (·, t)` of bijections
of the line with positive derivative has a smooth family of inverses. -/
theorem exists_fibre_inverse {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbd : ∀ s t, 0 < fderiv ℝ b (s, t) (1, 0)) (hbs : ∀ t, Function.Surjective fun s => b (s, t)) :
    ∃ γ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ s t, γ (b (s, t), t) = s) ∧
      ∀ s t, b (γ (s, t), t) = s := by
  have hbdiff : ∀ q, DifferentiableAt ℝ b q := fun q => hb.differentiable (by simp) q
  have hslice : ∀ s t, HasDerivAt (fun s => b (s, t)) (fderiv ℝ b (s, t) (1, 0)) s := fun s t =>
    hasDerivAt_comp_mk_left (hbdiff (s, t))
  have hinj : ∀ t, Function.Injective fun s => b (s, t) := fun t =>
    (strictMono_of_deriv_pos fun s => by rw [(hslice s t).deriv]; exact hbd s t).injective
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => b (q.2, q.1) :=
    hb.comp (contDiff_snd.prodMk contDiff_fst)
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, b (q.2, q.1)) := contDiff_fst.prodMk hh
  have hFbij : Function.Bijective fun q : ℝ × ℝ => (q.1, b (q.2, q.1)) := by
    constructor
    · rintro ⟨t, x⟩ ⟨s, y⟩ hq
      have h1 : t = s := congrArg Prod.fst hq
      subst h1
      have h2 : b (x, t) = b (y, t) := congrArg Prod.snd hq
      rw [hinj t h2]
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := hbs t y
      exact ⟨(t, x), Prod.ext rfl hx⟩
  have hinv := PlaneIsotopy.contDiff_symm_of_bijective hF hFbij
    (PlaneIsotopy.exists_equiv_hasFDerivAt_prodMk_fst (h := fun t s => b (s, t)) hh
      fun t s => ⟨_, (hslice s t).hasFDerivAt_equiv (hbd s t).ne'⟩)
  set e := Equiv.ofBijective _ hFbij with he
  have he_apply : ∀ q : ℝ × ℝ, e q = (q.1, b (q.2, q.1)) := fun q => rfl
  refine ⟨fun q => (e.symm (q.2, q.1)).2, contDiff_snd.comp (hinv.comp
    (contDiff_snd.prodMk contDiff_fst)), fun s t => ?_, fun s t => ?_⟩
  · have h1 : e.symm (t, b (s, t)) = (t, s) := by
      rw [Equiv.symm_apply_eq, he_apply]
    simp only [h1]
  · have h1 := e.apply_symm_apply (t, s)
    rw [he_apply] at h1
    have h2 : (e.symm (t, s)).1 = t := congrArg Prod.fst h1
    have h3 : b ((e.symm (t, s)).2, (e.symm (t, s)).1) = s := congrArg Prod.snd h1
    rw [h2] at h3
    exact h3

/-- Two functions of a real variable that agree on `[-1, 1]` have the same derivative at the
points of `[-1, 1]`, its end points included. -/
theorem hasDerivAt_unique_of_eqOn_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c c₀ : ℝ → F} {c' c₀' : F} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hc : HasDerivAt c c' t)
    (hc₀ : HasDerivAt c₀ c₀' t) (heq : ∀ τ ∈ Icc (-1 : ℝ) 1, c τ = c₀ τ) : c' = c₀' :=
  (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ hc.hasDerivWithinAt
    (hc₀.hasDerivWithinAt.congr heq (heq t ht))

/-- A family of maps `g (·, t)` that are bijections of `S` for `t` in `T` gives a bijection of
`S × T` that keeps the second coordinate. -/
theorem bijOn_prodMk_snd {g : ℝ × ℝ → ℝ} {S T : Set ℝ}
    (h : ∀ t ∈ T, BijOn (fun s => g (s, t)) S S) :
    BijOn (fun p : ℝ × ℝ => (g p, p.2)) (S ×ˢ T) (S ×ˢ T) := by
  refine ⟨fun p hp => ⟨(h p.2 hp.2).mapsTo hp.1, hp.2⟩, ?_, ?_⟩
  · rintro ⟨s, t⟩ hp ⟨s', t'⟩ hp' hpp'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp'
    have h2' : t = t' := h2
    subst h2'
    exact Prod.ext ((h t hp.2).injOn hp.1 hp'.1 h1) rfl
  · rintro ⟨s', t⟩ hp
    obtain ⟨s, hs, hs'⟩ := (h t hp.2).surjOn hp.1
    exact ⟨(s, t), ⟨hs, hp.2⟩, Prod.ext hs' rfl⟩

/-- A family of maps `g (s, ·)` that are bijections of `T` for `s` in `S` gives a bijection of
`S × T` that keeps the first coordinate. -/
theorem bijOn_prodMk_fst {g : ℝ × ℝ → ℝ} {S T : Set ℝ}
    (h : ∀ s ∈ S, BijOn (fun t => g (s, t)) T T) :
    BijOn (fun p : ℝ × ℝ => (p.1, g p)) (S ×ˢ T) (S ×ˢ T) := by
  refine ⟨fun p hp => ⟨hp.1, (h p.1 hp.1).mapsTo hp.2⟩, ?_, ?_⟩
  · rintro ⟨s, t⟩ hp ⟨s', t'⟩ hp' hpp'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp'
    have h1' : s = s' := h1
    subst h1'
    exact Prod.ext rfl ((h s hp.1).injOn hp.2 hp'.2 h2)
  · rintro ⟨s, t'⟩ hp
    obtain ⟨t, ht, ht'⟩ := (h s hp.1).surjOn hp.2
    exact ⟨(s, t), ⟨hp.1, ht⟩, Prod.ext rfl ht'⟩

/-- At a point of the end edge, the first coordinate of a smooth map of the plane which fixes
the end edge, does not decrease the first coordinate below `0` and has injective derivative
there, has positive derivative in the first variable. -/
theorem fderiv_fst_pos_of_end_edge {Θ : ℝ × ℝ → ℝ × ℝ} {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hΘ : ContDiff ℝ ∞ Θ) (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t))
    (hin : ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ (Θ (s, t)).1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hder : Function.Injective (fderiv ℝ Θ (0, t))) :
    0 < fderiv ℝ (fun q => (Θ q).1) (0, t) (1, 0) := by
  have hdiff : DifferentiableAt ℝ Θ (0, t) := hΘ.differentiable (by simp) _
  set L := fderiv ℝ Θ (0, t) with hL
  have hfst : fderiv ℝ (fun q => (Θ q).1) (0, t) (1, 0) = (L (1, 0)).1 := by
    rw [hdiff.hasFDerivAt.fst.fderiv]
    rfl
  -- the derivative along the end edge
  have h01 : L (0, 1) = (0, 1) := by
    have hc : HasDerivAt (fun τ : ℝ => Θ (0, τ)) (L (0, 1)) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    have hc₀ : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    exact hasDerivAt_unique_of_eqOn_Icc ht hc hc₀ h0
  -- the derivative across the end edge does not vanish
  have hne : (L (1, 0)).1 ≠ 0 := by
    intro hx
    have h1 : L (1, 0) = L ((L (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) := by
      rw [map_smul, h01]
      ext
      · simpa using hx
      · simp
    have h2 := congrArg Prod.fst (hder h1)
    simp at h2
  -- and is not negative
  have hslice : HasDerivAt (fun s => (Θ (s, t)).1) ((L (1, 0)).1) 0 := by
    have := hasDerivAt_comp_mk_left (f := fun q => (Θ q).1) (p := (0, t))
      (hdiff.hasFDerivAt.fst.differentiableAt)
    rwa [hfst] at this
  have hnonneg : 0 ≤ (L (1, 0)).1 := by
    have hlim : Tendsto (slope (fun s => (Θ (s, t)).1) 0) (𝓝[>] 0) (𝓝 (L (1, 0)).1) :=
      (hasDerivAt_iff_tendsto_slope.1 hslice).mono_left
        (nhdsWithin_mono _ fun s (hs : 0 < s) => ne_of_gt hs)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hη₁] with s hs
    rw [slope_def_field, sub_zero]
    have h00 : (Θ (0, t)).1 = 0 := by rw [h0 t ht]
    rw [h00, sub_zero]
    exact div_nonneg (hin s ⟨hs.1.le, hs.2.le⟩ t ht) hs.1.le
  rw [hfst]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

end RectIsotopy

open RectIsotopy

/-- **Isotopy of the rectangle to a transition germ** (pure analysis in the plane; used
by `exists_reparam_family`).  A smooth map `Θ` of the plane that fixes the end edge `s = 0` of the
rectangle
`[0, 1] × [-1, 1]` pointwise, maps the side edges into the side lines near it, does not decrease
`s` below `0` and has invertible derivative along the end edge, agrees near the end edge (for
`s ≤ η`, with `η` possibly much smaller than `η₀`: `Θ` may stretch) with the last member of a
smooth family of diffeomorphisms of the rectangle onto itself which starts at the identity and
does not move the points with `s ≥ η₀` or `s ≥ 1/2`.  No slow cut-off is needed: write
`Θ = Θ_A ∘ Θ_B`, `Θ_B (s, t) = (Θ₁ (s, t), t)`, `Θ_A (s, t) = (s, a (s, t))`, and interpolate each
factor to the identity by convex combinations of increasing bijections of an interval. -/
theorem exists_rect_isotopy {Θ : ℝ × ℝ → ℝ × ℝ} {η₁ : ℝ} (hη₁ : 0 < η₁) (hΘ : ContDiff ℝ ∞ Θ)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t))
    (htop : ∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, 1)).2 = 1)
    (hbot : ∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, -1)).2 = -1)
    (hder : ∀ t ∈ Icc (-1 : ℝ) 1, Function.Injective (fderiv ℝ Θ (0, t)))
    (hin : ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ (Θ (s, t)).1) {η₀ : ℝ}
    (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ), 0 < η ∧ η ≤ η₀ ∧ η ≤ η₁ ∧ 2 * η ≤ 1 ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Φ 0 p = p) ∧
      (∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1, Φ 1 (s, t) = Θ (s, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        Φ u '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        InjOn (Φ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          Function.Injective (fderivWithin ℝ (Φ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, Φ u (0, t) = (0, t)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, η₀ ≤ s ∨ 1 / 2 ≤ s → Φ u (s, t) = (s, t) := by
  -- the two coordinates of `Θ`
  set Θ₁ : ℝ × ℝ → ℝ := fun q => (Θ q).1 with hΘ₁
  set Θ₂ : ℝ × ℝ → ℝ := fun q => (Θ q).2 with hΘ₂
  have hΘ₁c : ContDiff ℝ ∞ Θ₁ := contDiff_fst.comp hΘ
  have hΘ₂c : ContDiff ℝ ∞ Θ₂ := contDiff_snd.comp hΘ
  have hΘ₁d : ∀ q, DifferentiableAt ℝ Θ₁ q := fun q => hΘ₁c.differentiable (by simp) q
  have hΘ₁0 : ∀ t ∈ Icc (-1 : ℝ) 1, Θ₁ (0, t) = 0 := fun t ht => by
    simp only [hΘ₁, h0 t ht]
  have hΘ₂0 : ∀ t ∈ Icc (-1 : ℝ) 1, Θ₂ (0, t) = t := fun t ht => by
    simp only [hΘ₂, h0 t ht]
  -- a rectangle around the end edge on which the derivative of `Θ₁` in `s` is positive
  obtain ⟨s₀, ε₀, hs₀, hε₀, hpos⟩ := exists_pos_of_pos_on_segment
    (continuous_fderiv_apply hΘ₁c (1, 0))
    fun t ht => fderiv_fst_pos_of_end_edge hη₁ hΘ h0 hin ht (hder t ht)
  obtain ⟨C₁, hC₁⟩ := ((isCompact_Icc (a := -s₀) (b := s₀)).prod
    (isCompact_Icc (a := -(1 + ε₀)) (b := 1 + ε₀))).exists_bound_of_continuousOn
    (continuous_fderiv_apply hΘ₁c (1, 0)).continuousOn
  set C : ℝ := max C₁ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  -- the germ, made independent of the behaviour of `Θ` for `|t| > 1`
  obtain ⟨κ, hκ, hκ1, hκb⟩ := exists_contDiff_stripClamp hε₀
  set f : ℝ × ℝ → ℝ := fun q => Θ₁ (q.1, κ q.2) - Θ₁ (0, κ q.2) with hf
  have hfc : ContDiff ℝ ∞ f :=
    (hΘ₁c.comp (contDiff_fst.prodMk (hκ.comp contDiff_snd))).sub
      (hΘ₁c.comp (contDiff_const.prodMk (hκ.comp contDiff_snd)))
  have hfd : ∀ q, DifferentiableAt ℝ f q := fun q => hfc.differentiable (by simp) q
  have hf0 : ∀ t, f (0, t) = 0 := fun t => by simp [hf]
  have hfΘ : ∀ s t, t ∈ Icc (-1 : ℝ) 1 → f (s, t) = Θ₁ (s, t) := fun s t ht => by
    simp only [hf, hκ1 t (abs_le.2 ht), hΘ₁0 t ht, sub_zero]
  have hfderiv : ∀ s t, fderiv ℝ f (s, t) (1, 0) = fderiv ℝ Θ₁ (s, κ t) (1, 0) := fun s t => by
    have h1 := hasDerivAt_comp_mk_left (hfd (s, t))
    have h2 : HasDerivAt (fun s => Θ₁ (s, κ t) - Θ₁ (0, κ t))
        (fderiv ℝ Θ₁ (s, κ t) (1, 0) - 0) s :=
      (hasDerivAt_comp_mk_left (hΘ₁d (s, κ t))).sub (hasDerivAt_const s (Θ₁ (0, κ t)))
    rw [sub_zero] at h2
    exact h1.unique h2
  have hd : ∀ s t, |s| ≤ s₀ →
      0 < fderiv ℝ f (s, t) (1, 0) ∧ fderiv ℝ f (s, t) (1, 0) ≤ C := fun s t hs => by
    rw [hfderiv]
    have hκt : |κ t| ≤ 1 + ε₀ := (hκb t).le
    refine ⟨hpos s (κ t) hs hκt, le_trans ?_ (le_max_left _ _)⟩
    exact (le_abs_self _).trans (hC₁ (s, κ t) ⟨abs_le.1 hs, abs_le.1 hκt⟩)
  -- the horizontal factor and its inverse
  set θ : ℝ := min η₀ (min η₁ (1 / 2)) with hθ
  have hθ0 : 0 < θ := lt_min hη₀ (lt_min hη₁ (by norm_num))
  have hθη₀ : θ ≤ η₀ := min_le_left _ _
  have hθη₁ : θ ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hθhalf : θ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ηa, b, hηa, hηas, hηaθ, hbc, hbd, hbs, hbf, hbid⟩ :=
    exists_germ_extension hfc hf0 hs₀ hC1 hθ0 hd
  have hbdiff : ∀ q, DifferentiableAt ℝ b q := fun q => hbc.differentiable (by simp) q
  have hb0 : ∀ t, b (0, t) = 0 := fun t => by
    rw [hbf 0 t (by rw [abs_zero]; exact hηa.le), hf0]
  have hbmono : ∀ t, StrictMono fun s => b (s, t) := fun t =>
    strictMono_of_deriv_pos fun s => by
      rw [(hasDerivAt_comp_mk_left (hbdiff (s, t))).deriv]
      exact hbd s t
  obtain ⟨γ, hγc, hγb, hbγ⟩ := exists_fibre_inverse hbc hbd hbs
  have hγ0 : ∀ t, γ (0, t) = 0 := fun t => by
    have := hγb 0 t
    rwa [hb0] at this
  have hγmem : ∀ s t, 0 ≤ s → s ≤ θ → γ (s, t) ∈ Icc (0 : ℝ) θ := fun s t hs hsθ => by
    constructor
    · by_contra hneg
      have := hbmono t (not_le.1 hneg)
      simp only [hbγ, hb0] at this
      linarith
    · by_contra hgt
      have := hbmono t (not_le.1 hgt)
      simp only [hbγ, hbid θ t le_rfl] at this
      linarith
  -- the vertical factor
  set a : ℝ × ℝ → ℝ := fun q => Θ₂ (γ q, q.2) with ha
  have hac : ContDiff ℝ ∞ a := hΘ₂c.comp (hγc.prodMk contDiff_snd)
  have hadiff : ∀ q, DifferentiableAt ℝ a q := fun q => hac.differentiable (by simp) q
  have ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = t := fun t ht => by
    simp only [ha, hγ0, hΘ₂0 t ht]
  have hatop : ∀ s, 0 ≤ s → s ≤ θ → a (s, 1) = 1 := fun s hs hsθ => by
    have := hγmem s 1 hs hsθ
    exact htop _ ⟨this.1, this.2.trans hθη₁⟩
  have habot : ∀ s, 0 ≤ s → s ≤ θ → a (s, -1) = -1 := fun s hs hsθ => by
    have := hγmem s (-1) hs hsθ
    exact hbot _ ⟨this.1, this.2.trans hθη₁⟩
  have hadt : ∀ t ∈ Icc (-1 : ℝ) 1, fderiv ℝ a (0, t) (0, 1) = 1 := fun t ht =>
    hasDerivAt_unique_of_eqOn_Icc ht (hasDerivAt_comp_mk_right (hadiff (0, t)))
      (hasDerivAt_id t) ha0
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hapos⟩ := exists_pos_of_pos_on_segment
    (continuous_fderiv_apply hac (0, 1)) fun t ht => by rw [hadt t ht]; exact one_pos
  set ε : ℝ := min ε₁ θ with hε
  have hε0 : 0 < ε := lt_min hε₁ hθ0
  have hεθ : ε ≤ θ := min_le_right _ _
  have hεε₁ : ε ≤ ε₁ := min_le_left _ _
  have hk : ε / 3 < 2 * ε / 3 := by linarith
  set kA : ℝ → ℝ := fun s => 1 - MonotoneInterpolation.switch (ε / 3) (2 * ε / 3) s with hkA
  have hkAc : ContDiff ℝ ∞ kA := contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _)
  have hkA1 : ∀ s, s ≤ ε / 3 → kA s = 1 := fun s hs => by
    simp only [hkA, MonotoneInterpolation.switch_of_le hk hs, sub_zero]
  have hkA0 : ∀ s, 2 * ε / 3 ≤ s → kA s = 0 := fun s hs => by
    simp only [hkA, MonotoneInterpolation.switch_of_ge hk hs, sub_self]
  have hkA01 : ∀ s, 0 ≤ kA s ∧ kA s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _),
      sub_le_self _ (MonotoneInterpolation.switch_nonneg _ _ _)⟩
  -- the two families
  set fB : ℝ → ℝ × ℝ → ℝ := fun u q => q.1 + u * (b q - q.1) with hfB
  set fA : ℝ → ℝ × ℝ → ℝ := fun u q => q.2 + u * kA q.1 * (a q - q.2) with hfA
  have hfBc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => fB q.1 q.2 :=
    contDiff_snd.fst.add (contDiff_fst.mul ((hbc.comp contDiff_snd).sub contDiff_snd.fst))
  have hfAc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => fA q.1 q.2 :=
    contDiff_snd.snd.add ((contDiff_fst.mul (hkAc.comp contDiff_snd.fst)).mul
      ((hac.comp contDiff_snd).sub contDiff_snd.snd))
  have hfBd : ∀ u q, DifferentiableAt ℝ (fB u) q := fun u q =>
    (hfBc.comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => fB u q).differentiable (by simp) q
  have hfAd : ∀ u q, DifferentiableAt ℝ (fA u) q := fun u q =>
    (hfAc.comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => fA u q).differentiable (by simp) q
  -- their derivatives along the fibres
  have hBslice : ∀ u s t, HasDerivAt (fun s => fB u (s, t))
      (1 + u * (fderiv ℝ b (s, t) (1, 0) - 1)) s := fun u s t =>
    (hasDerivAt_id s).add (((hasDerivAt_comp_mk_left (hbdiff (s, t))).sub
      (hasDerivAt_id s)).const_mul u)
  have hAslice : ∀ u s t, HasDerivAt (fun t => fA u (s, t))
      (1 + u * kA s * (fderiv ℝ a (s, t) (0, 1) - 1)) t := fun u s t =>
    (hasDerivAt_id t).add (((hasDerivAt_comp_mk_right (hadiff (s, t))).sub
      (hasDerivAt_id t)).const_mul (u * kA s))
  have hBpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, 0 < 1 + u * (fderiv ℝ b (s, t) (1, 0) - 1) :=
    fun u hu s t => by
      have := hbd s t
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 this.le]
  have hApos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < 1 + u * kA s * (fderiv ℝ a (s, t) (0, 1) - 1) := fun u hu s hs t ht => by
    rcases le_or_gt s ε with hsε | hsε
    · have hd := hapos s t (by rw [abs_of_nonneg hs.1]; exact hsε.trans hεε₁)
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      have hl0 : 0 ≤ u * kA s := mul_nonneg hu.1 (hkA01 s).1
      have hl1 : u * kA s ≤ 1 := mul_le_one₀ hu.2 (hkA01 s).1 (hkA01 s).2
      nlinarith [mul_nonneg hl0 hd.le]
    · rw [hkA0 s (by linarith)]
      simp
  -- the isotopy
  refine ⟨min ηa (ε / (3 * C)), fun u p => (fun q : ℝ × ℝ => (q.1, fA u q)) ((fun q : ℝ × ℝ =>
    (fB u q, q.2)) p), lt_min hηa (by positivity), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans (hηaθ.trans hθη₀)
  · exact (min_le_left _ _).trans (hηaθ.trans hθη₁)
  · have := (min_le_left ηa (ε / (3 * C))).trans (hηaθ.trans hθhalf)
    linarith
  · refine ContDiff.contDiffOn ?_
    have hBfull : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, (fB q.1 q.2, q.2.2)) :=
      contDiff_fst.prodMk (hfBc.prodMk contDiff_snd.snd)
    exact ((contDiff_snd.fst.prodMk hfAc).comp hBfull :)
  · rintro ⟨s, t⟩ -
    simp [hfA, hfB]
  · -- the last member is `Θ` near the end edge
    intro s hs t ht
    have hsa : |s| ≤ ηa := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans (min_le_left _ _)
    have hbΘ : b (s, t) = Θ₁ (s, t) := by rw [hbf s t hsa, hfΘ s t ht]
    have hle : Θ₁ (s, t) ≤ ε / 3 := by
      have hdom : 0 ≤ s * (C * s - f (s, t)) := by
        refine mul_sub_nonneg_of_deriv_le (φ := fun s => f (s, t))
          (fun x => (hasDerivAt_comp_mk_left (hfd (x, t))).differentiableAt) (hf0 t)
          (fun x hx => ?_) (hsa.trans hηas)
        rw [(hasDerivAt_comp_mk_left (hfd (x, t))).deriv]
        exact (hd x t hx).2
      rw [← hfΘ s t ht]
      have hsC : C * s ≤ ε / 3 := by
        have h1 : s ≤ ε / (3 * C) := hs.2.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      rcases hs.1.eq_or_lt with h0s | h0s
      · rw [← h0s, hf0]
        positivity
      · have := nonneg_of_mul_nonneg_right hdom h0s
        linarith
    have hγs : γ (Θ₁ (s, t), t) = s := by rw [← hbΘ, hγb]
    change (fB 1 (s, t), fA 1 (fB 1 (s, t), t)) = Θ (s, t)
    have hB1 : fB 1 (s, t) = Θ₁ (s, t) := by
      simp only [hfB, one_mul, add_sub_cancel, hbΘ]
    rw [hB1]
    refine Prod.ext rfl ?_
    simp only [hfA, ha, hkA1 _ hle, hγs, one_mul, mul_one, add_sub_cancel]
    rfl
  · -- the members of the family
    intro u hu
    have hR : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
    have hBbij : BijOn (fun q : ℝ × ℝ => (fB u q, q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      refine bijOn_prodMk_snd fun t _ => ?_
      refine bijOn_Icc_of_strictMonoOn zero_le_one
        (continuous_iff_continuousAt.2 fun s => (hBslice u s t).continuousAt).continuousOn
        ((strictMono_of_deriv_pos fun s => by
          rw [(hBslice u s t).deriv]; exact hBpos u hu s t).strictMonoOn _) ?_ ?_
      · simp only [hfB, hb0, sub_zero, mul_zero, add_zero]
      · simp only [hfB, hbid 1 t (by linarith), sub_self, mul_zero, add_zero]
    have hAbij : BijOn (fun q : ℝ × ℝ => (q.1, fA u q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      refine bijOn_prodMk_fst fun s hs => ?_
      have hcont : Continuous fun t => fA u (s, t) :=
        continuous_iff_continuousAt.2 fun t => (hAslice u s t).continuousAt
      refine bijOn_Icc_of_strictMonoOn (by norm_num) hcont.continuousOn
        (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht => by
          rw [(hAslice u s t).deriv]
          exact hApos u hu s hs t (interior_subset ht)) ?_ ?_
      · rcases le_or_gt s θ with hsθ | hsθ
        · simp only [hfA, habot s hs.1 hsθ, sub_self, mul_zero, add_zero]
        · simp only [hfA, hkA0 s (by linarith), mul_zero, zero_mul, add_zero]
      · rcases le_or_gt s θ with hsθ | hsθ
        · simp only [hfA, hatop s hs.1 hsθ, sub_self, mul_zero, add_zero]
        · simp only [hfA, hkA0 s (by linarith), mul_zero, zero_mul, add_zero]
    have hbij := hAbij.comp hBbij
    refine ⟨hbij.image_eq, hbij.injOn, fun p hp => ?_, fun t ht => ?_, fun s hs t ht hst => ?_⟩
    · -- the derivative is injective
      have hBd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (fB u q, q.2)) p :=
        (hfBd u p).prodMk differentiableAt_snd
      have hAd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1, fA u q))
          ((fun q : ℝ × ℝ => (fB u q, q.2)) p) :=
        differentiableAt_fst.prodMk (hfAd u _)
      have hcomp := fderiv_comp p hAd hBd
      change Function.Injective (fderivWithin ℝ ((fun q : ℝ × ℝ => (q.1, fA u q)) ∘
        (fun q : ℝ × ℝ => (fB u q, q.2))) _ p)
      rw [DifferentiableAt.fderivWithin (hAd.comp p hBd) (hR p hp), hcomp,
        ContinuousLinearMap.coe_comp]
      refine Function.Injective.comp ?_ ?_
      · refine injective_fderiv_prodMk_fst (hfAd u _) ?_
        have hmem := hBbij.mapsTo hp
        rw [(hasDerivAt_comp_mk_right (hfAd u _)).unique (hAslice u _ _)]
        exact (hApos u hu _ hmem.1 _ hmem.2).ne'
      · refine injective_fderiv_prodMk_snd (hfBd u p) ?_
        rw [(hasDerivAt_comp_mk_left (hfBd u p)).unique (hBslice u _ _)]
        exact (hBpos u hu _ _).ne'
    · -- the end edge is fixed
      change (fB u (0, t), fA u (fB u (0, t), t)) = (0, t)
      have hB0 : fB u (0, t) = 0 := by simp only [hfB, hb0, sub_zero, mul_zero, add_zero]
      rw [hB0]
      refine Prod.ext rfl ?_
      simp only [hfA, ha0 t ht, sub_self, mul_zero, add_zero]
    · -- nothing moves away from the end edge
      have hsθ : θ ≤ s := by
        rcases hst with h | h
        · exact hθη₀.trans h
        · exact hθhalf.trans h
      change (fB u (s, t), fA u (fB u (s, t), t)) = (s, t)
      have hBs : fB u (s, t) = s := by
        simp only [hfB, hbid s t hsθ, sub_self, mul_zero, add_zero]
      rw [hBs]
      refine Prod.ext rfl ?_
      simp only [hfA, hkA0 s (by linarith), mul_zero, zero_mul, add_zero]

end RelKauffmanCylinder

end Skein
