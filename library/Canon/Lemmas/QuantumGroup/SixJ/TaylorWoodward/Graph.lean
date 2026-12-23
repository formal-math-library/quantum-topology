import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Slope

/-!
# The curve of stationary phase

If the two products of sines never cancel on the real axis, the zeros of the slope form the graph
of a continuous function which starts and ends on the real axis outside all the marks of the
opposite kind.  The rate along the graph has a single, strict maximum, the saddle of the phase.
-/

noncomputable section

open Filter Topology Complex Set

namespace QuantumGroup.SixJAsymptotic.MarkConfig

variable {C : MarkConfig} {x y : ℝ}

/-- The products of sines of the two kinds of offsets do not cancel on the real axis. -/
def HasGap (C : MarkConfig) : Prop :=
  ∀ x : ℝ, ∏ a, Real.sin (Real.pi * (C.κ a - x)) + ∏ a, Real.sin (Real.pi * (x - C.τ a)) ≠ 0

/-- Some point of the vertical line is on the curve. -/
def Crossed (C : MarkConfig) (x : ℝ) : Prop := ∃ y, 0 < y ∧ C.slope x y = 0

/-- On the vertical line every zero of the slope is a descent. -/
def Regular (C : MarkConfig) (x : ℝ) : Prop :=
  (∀ y : ℝ, (x : ℂ) + y * I ∈ C.domain) ∧
    ∀ y : ℝ, 0 < y → C.slope x y = 0 → (C.phaseDeriv2 (x + y * I)).re < 0

open scoped Classical in
/-- The height of the curve, `0` off it. -/
def height (C : MarkConfig) (x : ℝ) : ℝ := if h : C.Crossed x then h.choose else 0

theorem HasGap.neg (h : C.HasGap) : C.neg.HasGap := fun x => by
  rw [add_comm]
  simp only [MarkConfig.neg, sub_neg_eq_add]
  have := h (-x)
  simp only [sub_neg_eq_add] at this
  convert this using 2 <;> refine Finset.prod_congr rfl fun a _ => ?_ <;> congr 1 <;> ring

/-- Above the axis the derivative of the phase is continuous in the point. -/
theorem continuousAt_phaseDeriv (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ => C.phaseDeriv ((p.1 : ℂ) + p.2 * I)) (x, y) :=
  (hasDerivAt_phaseDeriv hx (by simpa using hy)).continuousAt.comp
    (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) (x := (x, y)) (by fun_prop)

/-- Above the axis the slope is continuous in the point. -/
theorem continuousAt_slope (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ => C.slope p.1 p.2) (x, y) :=
  continuous_im.continuousAt.comp (continuousAt_phaseDeriv hx hy)

/-- The slope changes its sign only from positive to negative. -/
theorem Regular.signs (h : C.Regular x) (hy : 0 < y) (h0 : C.slope x y = 0) :
    (∀ t, y < t → C.slope x t < 0) ∧ ∀ t, 0 < t → t < y → 0 < C.slope x t :=
  SixJ.sign_of_deriv_neg_at_zero
    (fun t ht => (hasDerivAt_slope (h.1 t) ht).differentiableAt)
    (fun t ht h' => by rw [(hasDerivAt_slope (h.1 t) ht).deriv]; exact h.2 t ht h') hy h0

theorem height_spec (h : C.Crossed x) : 0 < C.height x ∧ C.slope x (C.height x) = 0 := by
  rw [height, dif_pos h]
  exact h.choose_spec

/-- Above the height the slope is negative, below positive. -/
theorem slope_signs (h : C.Regular x) (hc : C.Crossed x) :
    (∀ t, C.height x < t → C.slope x t < 0) ∧
      ∀ t, 0 < t → t < C.height x → 0 < C.slope x t :=
  h.signs (height_spec hc).1 (height_spec hc).2

/-- A positive value of the slope forces a crossing. -/
theorem crossed_of_pos (hd : ∀ t : ℝ, (x : ℂ) + t * I ∈ C.domain) (hy : 0 < y)
    (h : 0 < C.slope x y) : C.Crossed x := by
  obtain ⟨Y, hY, hY'⟩ := ((tendsto_slope_atTop (hd 1)).eventually
    (eventually_lt_nhds (show -2 * Real.pi < 0 by nlinarith [Real.pi_pos]))).and
    (eventually_gt_atTop y) |>.exists
  have hc : ContinuousOn (fun t => C.slope x t) (Icc y Y) := fun t ht =>
    (hasDerivAt_slope (hd t) (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hY'.le hc ⟨hY.le, h.le⟩
  exact ⟨t, lt_of_lt_of_le hy ht.1, ht0⟩

/-- Without a crossing the slope is negative. -/
theorem slope_neg_of_not_crossed (hd : ∀ t : ℝ, (x : ℂ) + t * I ∈ C.domain) (h : ¬C.Crossed x)
    (hy : 0 < y) : C.slope x y < 0 := by
  rcases lt_trichotomy (C.slope x y) 0 with h' | h' | h'
  · exact h'
  · exact absurd ⟨y, hy, h'⟩ h
  · exact absurd (crossed_of_pos hd hy h') h

/-- Crossings persist nearby. -/
theorem Regular.eventually_crossed (h : C.Regular x) (hc : C.Crossed x)
    (hdom : ∀ᶠ t : ℝ in 𝓝 x, ∀ s : ℝ, (t : ℂ) + s * I ∈ C.domain) :
    ∀ᶠ t in 𝓝 x, C.Crossed t := by
  obtain ⟨hy, -⟩ := height_spec hc
  have hpos := (slope_signs h hc).2 (C.height x / 2) (by linarith) (by linarith)
  have hev : ∀ᶠ t in 𝓝 x, 0 < C.slope t (C.height x / 2) := by
    have := (continuousAt_slope (h.1 _) (half_pos hy)).comp
      (f := fun t : ℝ => (t, C.height x / 2)) (x := x) (by fun_prop)
    exact this.eventually (eventually_gt_nhds hpos)
  filter_upwards [hev, hdom] with t ht hd
  exact crossed_of_pos hd (half_pos hy) ht

/-- **The left end of the curve.** -/
theorem exists_left_end (hgap : C.HasGap) :
    ∃ xL : ℝ, (∃ a, C.τ a ≤ xL) ∧ (∃ a, xL ≤ C.τ a) ∧
      (∀ x, xL < x → (∀ b, x < C.κ b) → C.Regular x ∧ C.Crossed x) ∧
      (∀ y, 0 < y → C.slope xL y < 0) ∧
      (∏ a, |Real.sin (Real.pi * (xL - C.τ a))| < ∏ a, |Real.sin (Real.pi * (C.κ a - xL))|) := by
  obtain ⟨a₀, -, hmax⟩ := Finset.exists_max_image Finset.univ C.τ Finset.univ_nonempty
  simp only [Finset.mem_univ, forall_const] at hmax
  set t₄ := C.τ a₀
  have hκ : ∀ b, t₄ < C.κ b := C.lt a₀
  have hsinκ : ∀ x, (∃ a, C.τ a ≤ x) → x ≤ t₄ → ∀ b, 0 < Real.sin (Real.pi * (C.κ b - x)) := by
    rintro x ⟨a, ha⟩ hx b
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hκ b]))
      (by nlinarith [C.lt_add_one a b, Real.pi_pos])
  -- the products do not cancel, and at `t₄` their sum is positive
  have hF : ∀ x : ℝ,
      0 < ∏ a, Real.sin (Real.pi * (C.κ a - x)) + ∏ a, Real.sin (Real.pi * (x - C.τ a)) := by
    have hF0 : 0 < ∏ a, Real.sin (Real.pi * (C.κ a - t₄)) +
        ∏ a, Real.sin (Real.pi * (t₄ - C.τ a)) := by
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (f := fun a => Real.sin (Real.pi * (t₄ - C.τ a)))
        (by simp [t₄]), add_zero]
      exact Finset.prod_pos fun b _ => hsinκ t₄ ⟨a₀, le_rfl⟩ le_rfl b
    intro x
    by_contra hle
    push Not at hle
    have hcont : Continuous fun s : ℝ =>
        ∏ a, Real.sin (Real.pi * (C.κ a - s)) + ∏ a, Real.sin (Real.pi * (s - C.τ a)) := by fun_prop
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, hle⟩ ⟨t₄, hF0.le⟩
    exact hgap s hs
  have hprod : ∀ x, (∃ a, C.τ a ≤ x) → x ≤ t₄ → (∀ a, a ≠ a₀ → C.τ a ≤ x) →
      ∏ a, |Real.sin (Real.pi * (x - C.τ a))| < ∏ a, |Real.sin (Real.pi * (C.κ a - x))| := by
    intro x hx hx4 hne
    have e : ∏ a, |Real.sin (Real.pi * (C.κ a - x))| = ∏ a, Real.sin (Real.pi * (C.κ a - x)) :=
      Finset.prod_congr rfl fun b _ => abs_of_pos (hsinκ x hx hx4 b)
    have hnp : ∏ a, Real.sin (Real.pi * (x - C.τ a)) ≤ 0 := by
      rw [Fin.prod_univ_succAbove _ a₀]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
      · obtain ⟨a, ha⟩ := hx
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, C.lt a₀ 0, C.lt_add_one a 0])
      · exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (sub_nonneg.2 (hne _ (Fin.succAbove_ne a₀ i))))
          (by nlinarith [Real.pi_pos, C.lt a₀ 0, C.lt_add_one (a₀.succAbove i) 0])
    rw [e, ← Finset.abs_prod, abs_of_nonpos hnp]
    linarith [hF x]
  -- to the right of all lower marks
  have hmid : ∀ x, (∀ a, C.τ a < x) → (∀ b, x < C.κ b) → C.Regular x ∧ C.Crossed x := by
    intro x h1 h2
    have hd : ∀ t : ℝ, (x : ℂ) + t * I ∈ C.domain := fun t =>
      mem_domain_of_between ⟨a₀, (h1 a₀).le⟩ ⟨0, (h2 0).le⟩
    refine ⟨⟨hd, fun y hy h =>
      phaseDeriv2_re_neg_of_between (fun a => (h1 a).le) (fun b => (h2 b).le) hy h⟩, ?_⟩
    obtain ⟨y, hy, hy'⟩ := exists_slope_pos (a₀ := a₀) (fun a => (h1 a).le) (fun a _ => h1 a) h2
    exact crossed_of_pos hd hy hy'
  by_cases hdouble : ∃ a₁, a₁ ≠ a₀ ∧ C.τ a₁ = t₄
  · obtain ⟨a₁, hne, ha₁⟩ := hdouble
    exact ⟨t₄, ⟨a₀, le_rfl⟩, ⟨a₀, le_rfl⟩,
      fun x hx hxκ => hmid x (fun a => lt_of_le_of_lt (hmax a) hx) hxκ,
      fun y hy => slope_neg_of_double hne.symm rfl ha₁ hmax hy,
      hprod t₄ ⟨a₀, le_rfl⟩ le_rfl fun a _ => hmax a⟩
  push Not at hdouble
  obtain ⟨a₁, ha₁, hmax₁⟩ := Finset.exists_max_image (Finset.univ.erase a₀) C.τ
    ⟨a₀ + 1, by simp⟩
  have ha₁' : a₁ ≠ a₀ := (Finset.mem_erase.1 ha₁).1
  set t₃ := C.τ a₁
  have h34 : t₃ < t₄ := lt_of_le_of_ne (hmax a₁) (hdouble a₁ ha₁')
  have hothers : ∀ {x}, t₃ < x → ∀ a, a ≠ a₀ → C.τ a < x := fun hx a ha =>
    lt_of_le_of_lt (hmax₁ a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)) hx
  have hd : ∀ x, t₃ ≤ x → x ≤ t₄ → ∀ t : ℝ, (x : ℂ) + t * I ∈ C.domain := fun x h1 h2 t =>
    mem_domain_of_between ⟨a₁, h1⟩ ⟨0, h2.trans (hκ 0).le⟩
  have hreg : ∀ x, t₃ < x → x ≤ t₄ → C.Regular x := by
    intro x h1 h2
    refine ⟨hd x h1.le h2, fun y hy h => ?_⟩
    rcases eq_or_lt_of_le h2 with h2 | h2
    · exact phaseDeriv2_re_neg_of_between (fun a => h2 ▸ hmax a)
        (fun b => h2 ▸ (hκ b).le) hy h
    · exact phaseDeriv2_re_neg_of_reversed h2 (hothers h1) hy h
  have h4 : C.Crossed t₄ := by
    obtain ⟨y, hy, hy'⟩ := exists_slope_pos (a₀ := a₀) (x := t₄) hmax
      (fun a ha => lt_of_le_of_ne (hmax a) (hdouble a ha)) hκ
    exact crossed_of_pos (hd t₄ h34.le le_rfl) hy hy'
  set q := (3 * t₃ + t₄) / 4 with hq
  set S := {x | x ∈ Icc q t₄ ∧ ¬C.Crossed x}
  have hqS : q ∈ S := ⟨⟨le_rfl, by linarith⟩, fun ⟨y, hy, hy0⟩ =>
    (slope_neg_of_near (x := q) (a₀ := a₀) (a₁ := a₁) (show q < t₄ by linarith)
      (hothers (show t₃ < q by linarith)) ha₁' (show q - t₃ < t₄ - q by linarith) hy).ne hy0⟩
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxI : x ∈ Icc q t₄ := closure_minimal (fun z hz => hz.1) isClosed_Icc hx
    refine ⟨hxI, fun hcr => ?_⟩
    have hxd : ∀ s : ℝ, (x : ℂ) + s * I ∈ C.domain := hd x (by linarith [hxI.1]) hxI.2
    have hdom : ∀ᶠ t : ℝ in 𝓝 x, ∀ s : ℝ, (t : ℂ) + s * I ∈ C.domain := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) + (0 : ℝ) * I ∈ C.domain :=
        (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (0 : ℝ) * I).continuousAt.eventually_mem
          (isOpen_domain.mem_nhds (hxd 0))
      filter_upwards [h0] with t ht s a
      simpa using ht a
    obtain ⟨z, hz, hzS⟩ := mem_closure_iff_nhds.1 hx _
      ((hreg x (by linarith [hxI.1]) hxI.2).eventually_crossed hcr hdom)
    exact hzS.2 hz
  have hSb : BddAbove S := ⟨t₄, fun z hz => hz.1.2⟩
  obtain ⟨⟨hL1, hL2⟩, hLnc⟩ := hSc.csSup_mem ⟨q, hqS⟩ hSb
  set xL := sSup S
  have hL3 : t₃ < xL := by linarith
  refine ⟨xL, ⟨a₁, hL3.le⟩, ⟨a₀, hL2⟩, fun x hx hxκ => ?_,
    fun y hy => slope_neg_of_not_crossed (hd xL hL3.le hL2) hLnc hy,
    hprod xL ⟨a₁, hL3.le⟩ hL2 fun a ha => (hothers hL3 a ha).le⟩
  rcases lt_or_ge t₄ x with h | h
  · exact hmid x (fun a => lt_of_le_of_lt (hmax a) h) hxκ
  · refine ⟨hreg x (hL3.trans hx) h, ?_⟩
    by_contra hcr
    exact (not_le.2 hx) (le_csSup hSb ⟨⟨hL1.trans hx.le, h⟩, hcr⟩)

/-- Near an end of the curve the height is small. -/
theorem tendsto_height_zero {x₀ : ℝ} {s : Set ℝ} (hd : ∀ t : ℝ, (x₀ : ℂ) + t * I ∈ C.domain)
    (h0 : ∀ y, 0 < y → C.slope x₀ y < 0) (hs : ∀ x ∈ s, C.Regular x ∧ C.Crossed x) :
    Tendsto C.height (𝓝[s] x₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ x in 𝓝[s] x₀, C.slope x ε < 0 :=
    nhdsWithin_le_nhds (((continuousAt_slope (hd ε) hε).comp
      (f := fun t : ℝ => (t, ε)) (x := x₀) (by fun_prop)).eventually (eventually_lt_nhds (h0 ε hε)))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hxs
  obtain ⟨hr, hc⟩ := hs x hxs
  obtain ⟨hy, hy0⟩ := height_spec hc
  rw [Real.dist_eq, sub_zero, abs_of_pos hy]
  rcases lt_trichotomy (C.height x) ε with h | h | h
  · exact h
  · rw [← h, hy0] at hx; exact absurd hx (lt_irrefl 0)
  · exact absurd ((slope_signs hr hc).2 ε hε h) (not_lt.2 hx.le)

/-- The height is continuous at an interior point. -/
theorem continuousAt_height {s : Set ℝ} (hs : IsOpen s)
    (hrc : ∀ x ∈ s, C.Regular x ∧ C.Crossed x) (hx : x ∈ s) : ContinuousAt C.height x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hr, hc⟩ := hrc x hx
  obtain ⟨hy, -⟩ := height_spec hc
  set d := min (ε / 2) (C.height x / 2) with hd
  have hd0 : 0 < d := lt_min (half_pos hε) (half_pos hy)
  have hlo : 0 < C.height x - d := by linarith [min_le_right (ε / 2) (C.height x / 2)]
  have ev1 : ∀ᶠ t in 𝓝 x, 0 < C.slope t (C.height x - d) :=
    ((continuousAt_slope (hr.1 _) hlo).comp (f := fun t : ℝ => (t, C.height x - d)) (x := x)
      (by fun_prop)).eventually (eventually_gt_nhds ((slope_signs hr hc).2 _ hlo (by linarith)))
  have ev2 : ∀ᶠ t in 𝓝 x, C.slope t (C.height x + d) < 0 :=
    ((continuousAt_slope (hr.1 _) (by linarith)).comp (f := fun t : ℝ => (t, C.height x + d))
      (x := x) (by fun_prop)).eventually
        (eventually_lt_nhds ((slope_signs hr hc).1 _ (by linarith)))
  filter_upwards [ev1, ev2, hs.mem_nhds hx] with t h1 h2 hts
  obtain ⟨hr', hc'⟩ := hrc t hts
  obtain ⟨hy', hy0'⟩ := height_spec hc'
  have g1 : C.height x - d < C.height t := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h | h
    · rw [← h, hy0'] at h1; exact lt_irrefl _ h1
    · linarith [(slope_signs hr' hc').1 _ h]
  have g2 : C.height t < C.height x + d := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h | h
    · rw [h, hy0'] at h2; exact lt_irrefl _ h2
    · linarith [(slope_signs hr' hc').2 _ (by linarith : (0 : ℝ) < C.height x + d) h]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (C.height x / 2)]

/-- On a vertical line the rate is smallest on the curve. -/
theorem rate_height_le (hr : C.Regular x) (hc : C.Crossed x) (hy : 0 < y) :
    C.rate x (C.height x) ≤ C.rate x y := by
  obtain ⟨hp, -⟩ := height_spec hc
  obtain ⟨hup, hdown⟩ := slope_signs hr hc
  have hd : ∀ t, 0 < t → HasDerivAt (fun s => C.rate x s) (-C.slope x t) t := fun t ht =>
    hasDerivAt_rate_vertical (hr.1 t) ht
  rcases le_total (C.height x) y with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Icc (C.height x) y)
      (fun t ht => (hd t (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    · rw [interior_Icc] at ht
      exact (hd t (hp.trans ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t (hp.trans ht.1)).deriv]
      linarith [hup t ht.1]
  · refine antitoneOn_of_deriv_nonpos (convex_Icc y (C.height x))
      (fun t ht => (hd t (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    · rw [interior_Icc] at ht
      exact (hd t (hy.trans ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t (hy.trans ht.1)).deriv]
      linarith [hdown t (hy.trans ht.1) ht.2]

/-- The horizontal derivative of the rate on the curve. -/
def drift (C : MarkConfig) (x : ℝ) : ℝ := (C.phaseDeriv (x + C.height x * I)).re

/-- Close to a point of the curve the drift is smaller to the right. -/
theorem eventually_drift_lt {s : Set ℝ} (hs : IsOpen s)
    (hrc : ∀ x ∈ s, C.Regular x ∧ C.Crossed x) (hx : x ∈ s) :
    ∀ᶠ t in 𝓝 x, x < t → C.drift t < C.drift x := by
  obtain ⟨hr, hc⟩ := hrc x hx
  obtain ⟨hy, hy0⟩ := height_spec hc
  set V : Set (ℝ × ℝ) :=
    {p | 0 < p.2 ∧ (p.1 : ℂ) + p.2 * I ∈ C.domain ∧ (C.phaseDeriv2 ((p.1 : ℂ) + p.2 * I)).re < 0}
  have hV : V ∈ 𝓝 (x, C.height x) := by
    have hne : ∀ a, sin (Real.pi * (((x : ℂ) + C.height x * I) - C.τ a)) ≠ 0 ∧
        sin (Real.pi * ((C.κ a : ℂ) - ((x : ℂ) + C.height x * I))) ≠ 0 := fun a => by
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := offsets_mem (hr.1 (C.height x)) (by simpa using hy) a
      exact ⟨exp_sinLog m1 (slitPlane_ne_zero m2) ▸ exp_ne_zero _,
        exp_sinLog m3 (slitPlane_ne_zero m4) ▸ exp_ne_zero _⟩
    have hcd : ContinuousAt C.phaseDeriv2 ((x : ℂ) + C.height x * I) := by
      unfold phaseDeriv2
      refine (tendsto_finsetSum _ fun a _ => ?_).neg.sub (tendsto_finsetSum _ fun a _ => ?_)
      · refine ContinuousAt.const_mul ?_ _
        simp only [cot_eq_cos_div_sin]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (hne a).1
      · refine ContinuousAt.const_mul ?_ _
        simp only [cot_eq_cos_div_sin]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (hne a).2
    have hcd' : ContinuousAt (fun p : ℝ × ℝ => (C.phaseDeriv2 ((p.1 : ℂ) + p.2 * I)).re)
        (x, C.height x) :=
      continuous_re.continuousAt.comp (hcd.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I)
        (x := (x, C.height x)) (by fun_prop))
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds hy),
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I).continuousAt.eventually_mem
        (isOpen_domain.mem_nhds (hr.1 (C.height x))),
      hcd'.eventually (eventually_lt_nhds (hr.2 _ hy hy0))] with p a b c
    exact ⟨a, b, c⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hevh := Metric.tendsto_nhds.1 (continuousAt_height hs hrc hx) δ hδ
  filter_upwards [Metric.ball_mem_nhds x hδ, hevh, hs.mem_nhds hx] with t htx hth hts hlt
  have hin : ∀ c, dist c (C.height x) < δ → ∀ u ∈ Icc x t, (u, c) ∈ V := fun c hc u hu => by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt ?_ (Metric.mem_ball.1 htx), hc⟩
    show dist u x ≤ dist t x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hu.1]),
      abs_of_nonneg (by linarith)]
    linarith [hu.2]
  -- the rate lies below its tangent on both horizontal segments
  have hconc : ∀ c, (∀ u ∈ Icc x t, (u, c) ∈ V) →
      C.rate t c - C.rate x c < (C.phaseDeriv (x + c * I)).re * (t - x) ∧
      (C.phaseDeriv (t + c * I)).re * (t - x) < C.rate t c - C.rate x c := by
    intro c hc
    have hD : ∀ u ∈ Icc x t, HasDerivAt (fun v => C.rate v c) (C.phaseDeriv (u + c * I)).re u :=
      fun u hu => hasDerivAt_rate_horizontal (hc u hu).2.1 (hc u hu).1
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (fun v => C.rate v c) _ hlt
      (fun v hv => (hD v hv).continuousAt.continuousWithinAt)
      fun v hv => hD v (Ioo_subset_Icc_self hv)
    have hanti : StrictAntiOn (fun v : ℝ => (C.phaseDeriv (v + c * I)).re) (Icc x t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x t) (fun v hv =>
        (hasDerivAt_phaseDeriv_re (hc v hv).2.1 (hc v hv).1).continuousAt.continuousWithinAt)
        fun v hv => ?_
      rw [interior_Icc] at hv
      have hv' := hc v (Ioo_subset_Icc_self hv)
      rw [(hasDerivAt_phaseDeriv_re hv'.2.1 hv'.1).deriv]
      exact hv'.2.2
    have e : C.rate t c - C.rate x c = (C.phaseDeriv (u + c * I)).re * (t - x) := by
      rw [hu', div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
    rw [e]
    exact ⟨mul_lt_mul_of_pos_right
        (hanti (left_mem_Icc.2 hlt.le) (Ioo_subset_Icc_self hu) hu.1) (sub_pos.2 hlt),
      mul_lt_mul_of_pos_right
        (hanti (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hlt.le) hu.2) (sub_pos.2 hlt)⟩
  obtain ⟨k1, -⟩ := hconc (C.height x) (hin _ (by simpa using hδ))
  obtain ⟨-, k2⟩ := hconc (C.height t) (hin _ hth)
  obtain ⟨hr', hc'⟩ := hrc t hts
  have m1 := rate_height_le hr' hc' hy
  have m2 := rate_height_le hr hc (height_spec hc').1
  exact lt_of_mul_lt_mul_right (show C.drift t * (t - x) < C.drift x * (t - x) by
    simp only [drift]; linarith) (sub_pos.2 hlt).le

/-- The drift decreases strictly along the curve. -/
theorem drift_strictAntiOn {p q : ℝ} (hrc : ∀ x ∈ Ioo p q, C.Regular x ∧ C.Crossed x) :
    StrictAntiOn C.drift (Ioo p q) := by
  intro a ha b hb hab
  have hcont : ∀ u ∈ Icc a b, ContinuousWithinAt C.drift (Icc a b) u := fun u hu => by
    have hu' : u ∈ Ioo p q := ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
    obtain ⟨hr, hc⟩ := hrc u hu'
    exact (continuous_re.continuousAt.comp ((continuousAt_phaseDeriv (hr.1 _)
      (height_spec hc).1).comp (f := fun v => (v, C.height v)) (x := u)
        (continuousAt_id.prodMk (continuousAt_height isOpen_Ioo hrc hu')))).continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hcont
  have hstep : ∀ u ∈ Ico a b, ∃ v ∈ Icc a b, C.drift v < C.drift u := by
    intro u hu
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
      (eventually_drift_lt isOpen_Ioo hrc (⟨ha.1.trans_le hu.1, hu.2.trans hb.2⟩ : u ∈ Ioo p q))
    refine ⟨min b (u + δ / 2), ⟨le_min hab.le (by linarith [hu.1]), min_le_left _ _⟩,
      hev ?_ (lt_min hu.2 (by linarith))⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_min hu.2.le (by linarith)))]
    linarith [min_le_right b (u + δ / 2)]
  have hmb : m = b := by
    by_contra h
    obtain ⟨v, hv, hlt⟩ := hstep m ⟨hm.1, lt_of_le_of_ne hm.2 h⟩
    exact (not_le.2 hlt) (hmin hv)
  obtain ⟨v, hv, hlt⟩ := hstep a ⟨le_rfl, hab⟩
  calc C.drift b ≤ C.drift v := hmb ▸ hmin hv
    _ < C.drift a := hlt

/-- Where the drift is positive the rate along the curve increases. -/
theorem rate_height_strictMonoOn {p q : ℝ} (hrc : ∀ x ∈ Ioo p q, C.Regular x ∧ C.Crossed x)
    {a b : ℝ} (ha : p < a) (hab : a < b) (hb : b < q) (hpos : ∀ u ∈ Ico a b, 0 < C.drift u) :
    C.rate a (C.height a) < C.rate b (C.height b) := by
  have hmem : ∀ u ∈ Icc a b, u ∈ Ioo p q := fun u hu =>
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hcont : ContinuousOn (fun u => C.rate u (C.height u)) (Icc a b) := by
    have h : ContinuousOn (fun u : ℝ => (u : ℂ) + C.height u * I) (Icc a b) := fun u hu =>
      ((continuous_ofReal.continuousAt).add ((continuous_ofReal.continuousAt.comp
        (continuousAt_height isOpen_Ioo hrc (hmem u hu))).mul continuousAt_const)).continuousWithinAt
    simpa [Function.comp_def] using
      (continuousOn_rate (C := C)).comp h fun u hu => (hrc u (hmem u hu)).1.1 _
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont
  have hstep : ∀ u ∈ Ico a b,
      ∃ v ∈ Icc a b, C.rate u (C.height u) < C.rate v (C.height v) := by
    intro u hu
    obtain ⟨hr, hc⟩ := hrc u (hmem u (Ico_subset_Icc_self hu))
    obtain ⟨hy, -⟩ := height_spec hc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((((continuousAt_phaseDeriv (hr.1 _) hy).eventually (p := fun z : ℂ => 0 < z.re)
        (continuous_re.continuousAt.eventually (eventually_gt_nhds (hpos u hu)))).and
        (continuous_snd.continuousAt.eventually (eventually_gt_nhds hy))).and
        ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I).continuousAt.eventually_mem
          (isOpen_domain.mem_nhds (hr.1 (C.height u)))))
    obtain ⟨η, hη, hevh⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 (continuousAt_height isOpen_Ioo hrc
        (hmem u (Ico_subset_Icc_self hu))) δ hδ)
    set t := min b (u + min δ η / 2)
    have hd0 : 0 < min δ η := lt_min hδ hη
    have hut : u < t := lt_min hu.2 (by linarith)
    have htd : t - u < min δ η := by linarith [min_le_right b (u + min δ η / 2)]
    refine ⟨t, ⟨hu.1.trans hut.le, min_le_left _ _⟩, ?_⟩
    have hcl : dist (C.height t) (C.height u) < δ := hevh (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hut)]; linarith [min_le_right δ η])
    have hp : ∀ v ∈ Icc u t, (0 < (C.phaseDeriv ((v : ℂ) + C.height t * I)).re ∧
        0 < C.height t) ∧ (v : ℂ) + C.height t * I ∈ C.domain := fun v hv => by
      refine hball (y := (v, C.height t)) ?_
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hcl⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2, min_le_left δ η]
    obtain ⟨hr', hc'⟩ := hrc t (hmem t ⟨hu.1.trans hut.le, min_le_left _ _⟩)
    refine lt_of_le_of_lt (rate_height_le hr hc (height_spec hc').1) ?_
    refine strictMonoOn_of_deriv_pos (convex_Icc u t) (fun v hv =>
      (hasDerivAt_rate_horizontal (hp v hv).2 (hp v hv).1.2).continuousAt.continuousWithinAt)
      (fun v hv => ?_) (left_mem_Icc.2 hut.le) (right_mem_Icc.2 hut.le) hut
    rw [interior_Icc] at hv
    have hv' := hp v (Ioo_subset_Icc_self hv)
    rw [(hasDerivAt_rate_horizontal hv'.2 hv'.1.2).deriv]
    exact hv'.1.1
  have hmb : m = b := by
    by_contra h
    obtain ⟨v, hv, hlt⟩ := hstep m ⟨hm.1, lt_of_le_of_ne hm.2 h⟩
    exact (not_le.2 hlt) (hmax hv)
  obtain ⟨v, hv, hlt⟩ := hstep a ⟨le_rfl, hab⟩
  exact lt_of_lt_of_le hlt (hmb ▸ hmax hv)

/-- The drift compares the two products of sines. -/
theorem drift_eq (hd : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    (C.phaseDeriv (x + y * I)).re =
      Real.log (∏ a, ‖sin (Real.pi * ((C.κ a : ℂ) - (x + y * I)))‖) -
        Real.log (∏ a, ‖sin (Real.pi * ((x : ℂ) + y * I - C.τ a))‖) := by
  have m := fun a => offsets_mem hd (by simpa using hy) a
  have hκ : ∀ a, (sinLog ((C.κ a : ℂ) - (x + y * I))).re =
      Real.log ‖sin (Real.pi * ((C.κ a : ℂ) - (x + y * I)))‖ := fun a => by
    rw [← exp_sinLog (m a).2.1 (slitPlane_ne_zero (m a).2.2), norm_exp, Real.log_exp]
  have hτ : ∀ a, (sinLog ((x : ℂ) + y * I - C.τ a)).re =
      Real.log ‖sin (Real.pi * ((x : ℂ) + y * I - C.τ a))‖ := fun a => by
    rw [← exp_sinLog (m a).1.1 (slitPlane_ne_zero (m a).1.2), norm_exp, Real.log_exp]
  have n : ∀ a, ‖sin (Real.pi * ((C.κ a : ℂ) - (x + y * I)))‖ ≠ 0 ∧
      ‖sin (Real.pi * ((x : ℂ) + y * I - C.τ a))‖ ≠ 0 := fun a =>
    ⟨by rw [← exp_sinLog (m a).2.1 (slitPlane_ne_zero (m a).2.2), norm_exp]; positivity,
      by rw [← exp_sinLog (m a).1.1 (slitPlane_ne_zero (m a).1.2), norm_exp]; positivity⟩
  rw [Real.log_prod (fun a _ => (n a).1), Real.log_prod fun a _ => (n a).2]
  simp [phaseDeriv, re_sum, hκ, hτ]
  ring

/-- Near an end where the upper product is larger the drift is positive. -/
theorem eventually_drift_pos {x₀ : ℝ} {s : Set ℝ} (hd : ∀ t : ℝ, (x₀ : ℂ) + t * I ∈ C.domain)
    (h0 : ∀ y, 0 < y → C.slope x₀ y < 0) (hs : ∀ x ∈ s, C.Regular x ∧ C.Crossed x)
    (hgap : ∏ a, |Real.sin (Real.pi * (x₀ - C.τ a))| <
      ∏ a, |Real.sin (Real.pi * (C.κ a - x₀))|) :
    ∀ᶠ x in 𝓝[s] x₀, 0 < C.drift x := by
  set f : ℝ × ℝ → ℝ := fun p => ∏ a, ‖sin (Real.pi * ((C.κ a : ℂ) - (p.1 + p.2 * I)))‖ -
    ∏ a, ‖sin (Real.pi * ((p.1 : ℂ) + p.2 * I - C.τ a))‖ with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : 0 < f (x₀, 0) := by
    simp only [hf, ofReal_zero, zero_mul, add_zero]
    simp only [← ofReal_sub, ← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]
    linarith
  have ht := (hfc.tendsto (x₀, 0)).comp
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_height_zero hd h0 hs))
  filter_upwards [ht.eventually (eventually_gt_nhds hf0), self_mem_nhdsWithin] with x hx hxs
  obtain ⟨hr, hc⟩ := hs x hxs
  obtain ⟨hy, -⟩ := height_spec hc
  rw [drift, drift_eq (hr.1 _) hy, sub_pos]
  refine Real.log_lt_log (Finset.prod_pos fun a _ => norm_pos_iff.2 ?_) (by simpa [hf] using hx)
  obtain ⟨m1, m2⟩ := (offsets_mem (hr.1 (C.height x)) (by simpa using hy) a).1
  exact exp_sinLog m1 (slitPlane_ne_zero m2) ▸ exp_ne_zero _

/-- Near an end where the upper product is smaller the drift is negative. -/
theorem eventually_drift_neg {x₀ : ℝ} {s : Set ℝ} (hd : ∀ t : ℝ, (x₀ : ℂ) + t * I ∈ C.domain)
    (h0 : ∀ y, 0 < y → C.slope x₀ y < 0) (hs : ∀ x ∈ s, C.Regular x ∧ C.Crossed x)
    (hgap : ∏ a, |Real.sin (Real.pi * (C.κ a - x₀))| <
      ∏ a, |Real.sin (Real.pi * (x₀ - C.τ a))|) :
    ∀ᶠ x in 𝓝[s] x₀, C.drift x < 0 := by
  set f : ℝ × ℝ → ℝ := fun p => ∏ a, ‖sin (Real.pi * ((p.1 : ℂ) + p.2 * I - C.τ a))‖ -
    ∏ a, ‖sin (Real.pi * ((C.κ a : ℂ) - (p.1 + p.2 * I)))‖ with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : 0 < f (x₀, 0) := by
    simp only [hf, ofReal_zero, zero_mul, add_zero]
    simp only [← ofReal_sub, ← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]
    linarith
  have ht := (hfc.tendsto (x₀, 0)).comp
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_height_zero hd h0 hs))
  filter_upwards [ht.eventually (eventually_gt_nhds hf0), self_mem_nhdsWithin] with x hx hxs
  obtain ⟨hr, hc⟩ := hs x hxs
  obtain ⟨hy, -⟩ := height_spec hc
  rw [drift, drift_eq (hr.1 _) hy, sub_neg]
  refine Real.log_lt_log (Finset.prod_pos fun a _ => norm_pos_iff.2 ?_) (by simpa [hf] using hx)
  obtain ⟨m1, m2⟩ := (offsets_mem (hr.1 (C.height x)) (by simpa using hy) a).2
  exact exp_sinLog m1 (slitPlane_ne_zero m2) ▸ exp_ne_zero _

/-- The mirror is regular where the configuration is. -/
theorem regular_of_neg (h : C.neg.Regular (-x)) :
    C.Regular x ∧ (C.neg.Crossed (-x) → C.Crossed x) := by
  have hd : ∀ y : ℝ, (x : ℂ) + y * I ∈ C.domain := fun y a => by
    obtain ⟨h1, h2⟩ := h.1 y a
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero, MarkConfig.neg] at h1 h2 ⊢
    exact ⟨by rwa [show x - C.τ a = -C.τ a - -x by ring],
      by rwa [show C.κ a - x = -x - -C.κ a by ring]⟩
  refine ⟨⟨hd, fun y hy h0 => ?_⟩, fun ⟨y, hy, h0⟩ => ⟨y, hy, by rwa [← slope_neg (hd y) hy]⟩⟩
  rw [← phaseDeriv2_re_neg (hd y) hy]
  exact h.2 y hy (by rwa [slope_neg (hd y) hy])

/-- **The curve of stationary phase and its saddle.** -/
theorem exists_saddle (hgap : C.HasGap) :
    ∃ xL xs xR : ℝ, xL < xs ∧ xs < xR ∧ (∃ a, C.τ a ≤ xL) ∧ (∃ a, xL ≤ C.τ a) ∧
      (∃ b, C.κ b ≤ xR) ∧ (∃ b, xR ≤ C.κ b) ∧
      (∀ x ∈ Ioo xL xR, C.Regular x ∧ C.Crossed x) ∧
      (∀ x ∈ Ioo xL xR, x ≠ xs → C.rate x (C.height x) < C.rate xs (C.height xs)) ∧
      C.phaseDeriv (xs + C.height xs * I) = 0 ∧
      C.rate xL 0 < C.rate xs (C.height xs) ∧ C.rate xR 0 < C.rate xs (C.height xs) ∧
      Tendsto C.height (𝓝[Ioo xL xR] xL) (𝓝 0) ∧ Tendsto C.height (𝓝[Ioo xL xR] xR) (𝓝 0) := by
  obtain ⟨xL, hL1, hL2, hLrc, hLs, hLg⟩ := exists_left_end hgap
  obtain ⟨xM, ⟨bR1, hR1⟩, ⟨bR2, hR2⟩, hRrc, hRs, hRg⟩ := exists_left_end hgap.neg
  simp only [MarkConfig.neg] at hR1 hR2
  set xR := -xM with hxR
  have hLR : xL < xR := by
    obtain ⟨a, ha⟩ := hL2
    linarith [C.lt a bR2]
  have hrc : ∀ x ∈ Ioo xL xR, C.Regular x ∧ C.Crossed x := by
    intro x hx
    by_cases h : ∀ b, x < C.κ b
    · exact hLrc x hx.1 h
    · push Not at h
      obtain ⟨b, hb⟩ := h
      obtain ⟨h1, h2⟩ := hRrc (-x) (by linarith [hx.2]) fun a => by
        show -x < -C.τ a
        linarith [C.lt a b]
      obtain ⟨g1, g2⟩ := regular_of_neg h1
      exact ⟨g1, g2 h2⟩
  have hdL : ∀ t : ℝ, (xL : ℂ) + t * I ∈ C.domain := fun t => by
    obtain ⟨a, ha⟩ := hL2
    exact mem_domain_of_between hL1 ⟨0, ha.trans (C.lt a 0).le⟩
  have hdR : ∀ t : ℝ, (xR : ℂ) + t * I ∈ C.domain := fun t =>
    mem_domain_of_between ⟨0, by linarith [C.lt 0 bR2]⟩ ⟨bR1, by linarith⟩
  have hRs' : ∀ y, 0 < y → C.slope xR y < 0 := fun y hy => by
    have := hRs y hy
    rwa [show xM = -xR by rw [hxR, neg_neg], slope_neg (hdR y) hy] at this
  have hRg' : ∏ a, |Real.sin (Real.pi * (C.κ a - xR))| <
      ∏ a, |Real.sin (Real.pi * (xR - C.τ a))| := by
    simp only [MarkConfig.neg, sub_neg_eq_add] at hRg
    convert hRg using 2 <;> rw [hxR] <;> congr 2 <;> ring
  have hcd : ∀ u ∈ Ioo xL xR, ContinuousAt C.drift u := fun u hu => by
    obtain ⟨hr, hc⟩ := hrc u hu
    exact continuous_re.continuousAt.comp ((continuousAt_phaseDeriv (hr.1 _)
      (height_spec hc).1).comp (f := fun v => (v, C.height v)) (x := u)
        (continuousAt_id.prodMk (continuousAt_height isOpen_Ioo hrc hu)))
  have := left_nhdsWithin_Ioo_neBot hLR
  have := right_nhdsWithin_Ioo_neBot hLR
  obtain ⟨p, hp, hpI⟩ := ((eventually_drift_pos hdL hLs hrc hLg).and self_mem_nhdsWithin).exists
  obtain ⟨q, hq, hqI⟩ := ((eventually_drift_neg hdR hRs' hrc hRg').and self_mem_nhdsWithin).exists
  have hanti := drift_strictAntiOn hrc
  have hpq : p < q := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with h | h
    · rw [h] at hq; exact lt_irrefl _ (hq.trans hp)
    · linarith [hanti hqI hpI h]
  obtain ⟨xs, hxs, hxs0⟩ := intermediate_value_Icc' hpq.le
    (fun u hu => (hcd u ⟨hpI.1.trans_le hu.1, hu.2.trans_lt hqI.2⟩).continuousWithinAt)
    (show (0 : ℝ) ∈ Icc (C.drift q) (C.drift p) from ⟨hq.le, hp.le⟩)
  have hxsI : xs ∈ Ioo xL xR := ⟨hpI.1.trans_le hxs.1, hxs.2.trans_lt hqI.2⟩
  obtain ⟨hrs, hcs⟩ := hrc xs hxsI
  -- the mirror of the curve
  have hrcN : ∀ x ∈ Ioo (-xR) (-xL), C.neg.Regular x ∧ C.neg.Crossed x := fun x hx => by
    obtain ⟨hr, hy, h0, h00⟩ := hrc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd : ∀ y : ℝ, (x : ℂ) + y * I ∈ C.neg.domain := fun y => by
      simpa using mem_domain_neg (hr.1 y)
    refine ⟨⟨hd, fun y hy hsl => ?_⟩, hy, h0, by
      rwa [← neg_neg x, slope_neg (hr.1 _) h0]⟩
    have e := phaseDeriv2_re_neg (hr.1 y) hy
    rw [neg_neg] at e
    rw [e]
    exact hr.2 y hy (by rwa [← slope_neg (hr.1 y) hy, neg_neg])
  have hheight : ∀ u ∈ Ioo xL xR, C.neg.height (-u) = C.height u := fun u hu => by
    obtain ⟨hr, hc⟩ := hrc u hu
    obtain ⟨hrN, hcN⟩ := hrcN (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨hy, hy0⟩ := height_spec hc
    obtain ⟨hyN, hyN0⟩ := height_spec hcN
    rw [slope_neg (hr.1 _) hyN] at hyN0
    rcases lt_trichotomy (C.neg.height (-u)) (C.height u) with h | h | h
    · linarith [(slope_signs hr hc).2 _ hyN h]
    · exact h
    · linarith [(slope_signs hr hc).1 _ h]
  have hdriftN : ∀ u ∈ Ioo xL xR, C.neg.drift (-u) = -C.drift u := fun u hu => by
    obtain ⟨hr, hc⟩ := hrc u hu
    obtain ⟨hy, -⟩ := height_spec hc
    have h1 := hasDerivAt_rate_horizontal (mem_domain_neg (hr.1 (C.height u))) hy
    have h2 : HasDerivAt (fun t => C.neg.rate (-t) (C.height u)) (C.drift u) u := by
      refine (hasDerivAt_rate_horizontal (hr.1 (C.height u)) hy).congr_of_eventuallyEq ?_
      filter_upwards [(by fun_prop : Continuous fun t : ℝ => (t : ℂ) + C.height u * I
        ).continuousAt.eventually_mem (isOpen_domain.mem_nhds (hr.1 (C.height u)))] with t ht
      exact rate_neg ht
    have h3 := (h1.comp u (hasDerivAt_neg u)).unique h2
    simp only [drift, hheight u hu, mul_neg_one] at h3 ⊢
    linarith
  have hleft : ∀ u ∈ Ioo xL xs, C.rate u (C.height u) < C.rate xs (C.height xs) := fun u hu =>
    rate_height_strictMonoOn hrc hu.1 hu.2 hxsI.2 fun v hv => by
      rw [← hxs0]; exact hanti ⟨hu.1.trans_le hv.1, hv.2.trans hxsI.2⟩ hxsI hv.2
  have hright : ∀ u ∈ Ioo xs xR, C.rate u (C.height u) < C.rate xs (C.height xs) := fun u hu => by
    have huI : u ∈ Ioo xL xR := ⟨hxsI.1.trans hu.1, hu.2⟩
    have h := rate_height_strictMonoOn hrcN (a := -u) (b := -xs) (by linarith [hu.2])
      (by linarith [hu.1]) (by linarith [hxsI.1]) fun v hv => by
        have hvI : -v ∈ Ioo xL xR := ⟨by linarith [hv.2, hxsI.1], by linarith [hv.1, hu.2]⟩
        rw [← neg_neg v, hdriftN _ hvI, neg_pos, ← hxs0]
        exact hanti hxsI hvI (by linarith [hv.2])
    rwa [hheight u huI, hheight xs hxsI, rate_neg ((hrc u huI).1.1 _),
      rate_neg (hrs.1 _)] at h
  have hmax : ∀ x ∈ Ioo xL xR, x ≠ xs → C.rate x (C.height x) < C.rate xs (C.height xs) :=
    fun x hx hne => (lt_or_gt_of_ne hne).elim (fun h => hleft x ⟨hx.1, h⟩)
      fun h => hright x ⟨h, hx.2⟩
  have htL := tendsto_height_zero hdL hLs hrc
  have htR := tendsto_height_zero hdR hRs' hrc
  have hlim : ∀ x₀ : ℝ, (∀ t : ℝ, (x₀ : ℂ) + t * I ∈ C.domain) →
      Tendsto C.height (𝓝[Ioo xL xR] x₀) (𝓝 0) →
      Tendsto (fun x => C.rate x (C.height x)) (𝓝[Ioo xL xR] x₀) (𝓝 (C.rate x₀ 0)) := by
    intro x₀ hd ht
    have hg : Tendsto (fun x : ℝ => (x : ℂ) + C.height x * I) (𝓝[Ioo xL xR] x₀) (𝓝 (x₀ : ℂ)) := by
      simpa using ((continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds).add
        (((continuous_ofReal.tendsto 0).comp ht).mul_const I)
    have hc := (continuousOn_rate (C := C)).continuousAt
      (isOpen_domain.mem_nhds (show (x₀ : ℂ) ∈ C.domain by simpa using hd 0))
    simpa [Function.comp_def] using hc.tendsto.comp hg
  have hendL : C.rate xL 0 < C.rate xs (C.height xs) := by
    obtain ⟨m, hm1, hm2⟩ := exists_between hxsI.1
    refine lt_of_le_of_lt (le_of_tendsto (hlim xL hdL htL) ?_) (hleft m ⟨hm1, hm2⟩)
    have hev : ∀ᶠ x in 𝓝[Ioo xL xR] xL, x < m :=
      nhdsWithin_le_nhds (Iio_mem_nhds hm1)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxI
    refine (rate_height_strictMonoOn hrc hxI.1 hx (hm2.trans hxsI.2) fun v hv => ?_).le
    rw [← hxs0]
    exact hanti ⟨hxI.1.trans_le hv.1, (hv.2.trans hm2).trans hxsI.2⟩ hxsI (hv.2.trans hm2)
  have hendR : C.rate xR 0 < C.rate xs (C.height xs) := by
    obtain ⟨m, hm1, hm2⟩ := exists_between hxsI.2
    refine lt_of_le_of_lt (le_of_tendsto (hlim xR hdR htR) ?_) (hright m ⟨hm1, hm2⟩)
    have hev : ∀ᶠ x in 𝓝[Ioo xL xR] xR, m < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hm2)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxI
    have hmI : m ∈ Ioo xL xR := ⟨hxsI.1.trans hm1, hm2⟩
    have h := rate_height_strictMonoOn hrcN (a := -x) (b := -m) (by linarith [hxI.2])
      (by linarith) (by linarith [hmI.1]) fun v hv => by
        have hvI : -v ∈ Ioo xL xR := ⟨by linarith [hv.2, hmI.1], by linarith [hv.1, hxI.2]⟩
        rw [← neg_neg v, hdriftN _ hvI, neg_pos, ← hxs0]
        exact hanti hxsI hvI (by linarith [hv.2])
    rw [hheight x hxI, hheight m hmI, rate_neg ((hrc x hxI).1.1 _),
      rate_neg ((hrc m hmI).1.1 _)] at h
    exact h.le
  refine ⟨xL, xs, xR, hxsI.1, hxsI.2, hL1, hL2, ⟨bR2, by linarith⟩, ⟨bR1, by linarith⟩, hrc,
    hmax, ?_, hendL, hendR, htL, htR⟩
  apply Complex.ext
  · simpa [drift] using hxs0
  · simpa [slope] using (height_spec hcs).2

end QuantumGroup.SixJAsymptotic.MarkConfig
