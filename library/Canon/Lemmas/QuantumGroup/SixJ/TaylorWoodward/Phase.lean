import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SinLog

/-!
# The phase of the quantum Racah sum

For four lower marks `τ` and four upper marks `κ` with `∑ κ = ∑ τ + 1` the phase is
`π i w - ∑ sinPotential (w - τ) - ∑ sinPotential (κ - w)`.  Its real part is the exponential rate
of the analytically continued summand; its derivative and second derivative are computed.
-/

noncomputable section

open Filter Topology Complex Finset

namespace QuantumGroup.SixJAsymptotic

/-- Four lower marks and four upper marks, at mutual distances in `(0, 1)`, of total excess `1`. -/
structure MarkConfig where
  /-- The lower marks. -/
  τ : Fin 4 → ℝ
  /-- The upper marks. -/
  κ : Fin 4 → ℝ
  sum_eq : ∑ a, κ a = ∑ a, τ a + 1
  lt : ∀ a b, τ a < κ b
  lt_add_one : ∀ a b, κ b < τ a + 1

namespace MarkConfig

variable (C : MarkConfig)

/-- The vertical strip on which all the offsets stay within `(-1, 1)`. -/
def domain : Set ℂ := {w | ∀ a, |w.re - C.τ a| < 1 ∧ |C.κ a - w.re| < 1}

/-- The phase. -/
def phase (w : ℂ) : ℂ :=
  Real.pi * I * w - ∑ a, sinPotential (w - C.τ a) - ∑ a, sinPotential (C.κ a - w)

/-- The derivative of the phase above the real axis. -/
def phaseDeriv (w : ℂ) : ℂ :=
  Real.pi * I - ∑ a, sinLog (w - C.τ a) + ∑ a, sinLog (C.κ a - w)

/-- The second derivative of the phase. -/
def phaseDeriv2 (w : ℂ) : ℂ :=
  -∑ a, (Real.pi * cot (Real.pi * (w - C.τ a))) - ∑ a, (Real.pi * cot (Real.pi * (C.κ a - w)))

/-- The exponential rate. -/
def rate (x y : ℝ) : ℝ := (C.phase (x + y * I)).re

/-- The imaginary part of the derivative of the phase. -/
def slope (x y : ℝ) : ℝ := (C.phaseDeriv (x + y * I)).im

end MarkConfig

/-- The imaginary part of `sinLog` above a real offset. -/
def offsetAngle (a b : ℝ) : ℝ := (sinLog (a + b * I)).im

theorem ofReal_add_mul_I_mem {a b : ℝ} (ha : |a| < 1) (hb : 0 < b) :
    (a : ℂ) + b * I ∈ unitStrip ∧ (a : ℂ) + b * I ∈ slitPlane :=
  ⟨show |((a : ℂ) + b * I).re| < 1 by simpa using ha, Or.inr (by simp [hb.ne'])⟩

/-- For a non-negative offset it is the angle of the sine. -/
theorem offsetAngle_of_nonneg {a b : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (hb : 0 < b) :
    offsetAngle a b = sineAngle a b := by
  rw [offsetAngle, sinLog_im (by simpa using h0) (by simpa using h1) (by simpa using hb.le)
    (fun h => hb.ne' (by simpa using congrArg Complex.im h))]
  simp

/-- Reversing the offset. -/
theorem offsetAngle_neg {a b : ℝ} (ha : |a| < 1) (hb : 0 < b) :
    offsetAngle (-a) b = Real.pi - offsetAngle a b := by
  obtain ⟨h1, h2⟩ := ofReal_add_mul_I_mem (a := -a) (by rwa [abs_neg]) hb
  have e := sinLog_neg (v := (a : ℂ) + b * I) (by simpa using hb)
  rw [show -((a : ℂ) + b * I) = (starRingEnd ℂ) (((-a : ℝ) : ℂ) + b * I) by
    simp; ring, (sinLog_conj h1 h2).1] at e
  have := congrArg Complex.im e
  simp only [conj_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
    add_zero] at this
  rw [offsetAngle, offsetAngle]
  linarith

/-- The derivative of the logarithm of the sine. -/
theorem hasDerivAt_sinLog {v : ℂ} (hv : v ∈ unitStrip) (hs : v ∈ slitPlane) :
    HasDerivAt sinLog (Real.pi * cot (Real.pi * v)) v := by
  have hd := (differentiableAt_sinLog hv hs).hasDerivAt
  refine hd.congr_deriv ?_
  have hev : (fun w => exp (sinLog w)) =ᶠ[𝓝 v] fun w => sin (Real.pi * w) := by
    filter_upwards [(isOpen_unitStrip.inter isOpen_slitPlane).mem_nhds ⟨hv, hs⟩] with w hw
    exact exp_sinLog hw.1 (slitPlane_ne_zero hw.2)
  have h2 := (hd.cexp.congr_of_eventuallyEq hev.symm).unique
    (((hasDerivAt_id v).const_mul (Real.pi : ℂ)).csin)
  rw [exp_sinLog hv (slitPlane_ne_zero hs)] at h2
  have hne : sin (Real.pi * v) ≠ 0 := exp_sinLog hv (slitPlane_ne_zero hs) ▸ exp_ne_zero _
  rw [cot_eq_cos_div_sin, mul_div_assoc', eq_div_iff hne]
  simp only [id_eq, mul_one] at h2
  linear_combination h2

/-- The real part of the cotangent is the sine of twice the angle, up to a positive factor. -/
theorem sin_two_mul_offsetAngle {a b : ℝ} (ha : |a| < 1) (hb : 0 < b) :
    Real.sin (2 * offsetAngle a b) =
      Real.sinh (2 * (Real.pi * b)) * (cot (Real.pi * ((a : ℂ) + b * I))).re := by
  obtain ⟨h1, h2⟩ := ofReal_add_mul_I_mem ha hb
  set L := sinLog ((a : ℂ) + b * I) with hL
  set z := sin (Real.pi * ((a : ℂ) + b * I)) with hz
  have he : exp L = z := exp_sinLog h1 (slitPlane_ne_zero h2)
  have hre : z.re = Real.exp L.re * Real.cos L.im := by rw [← he, exp_re]
  have him : z.im = Real.exp L.re * Real.sin L.im := by rw [← he, exp_im]
  have hzz : z = sin ((Real.pi : ℂ) * a + Real.pi * b * I) := by rw [hz]; ring_nf
  have hn : normSq z = Real.exp L.re ^ 2 := by
    rw [normSq_apply, hre, him]
    linear_combination Real.exp L.re ^ 2 * Real.sin_sq_add_cos_sq L.im
  have e1 : Real.sin (2 * offsetAngle a b) * normSq z = 2 * z.re * z.im := by
    rw [Real.sin_two_mul, hn, hre, him, offsetAngle, hL]
    ring
  have hcos : cos (Real.pi * ((a : ℂ) + b * I)) =
      (Real.cos (Real.pi * a) * Real.cosh (Real.pi * b) : ℝ) -
        (Real.sin (Real.pi * a) * Real.sinh (Real.pi * b) : ℝ) * I := by
    rw [cos_eq]
    simp
  have hpos : 0 < normSq z := by rw [hn]; positivity
  have e2 : (cot (Real.pi * ((a : ℂ) + b * I))).re * normSq z =
      Real.sin (Real.pi * a) * Real.cos (Real.pi * a) := by
    rw [cot_eq_cos_div_sin, ← hz, div_re, ← add_div, div_mul_cancel₀ _ hpos.ne', hcos, hzz,
      sin_re, sin_im]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination Real.sin (Real.pi * a) * Real.cos (Real.pi * a) *
      Real.cosh_sq_sub_sinh_sq (Real.pi * b)
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [mul_assoc, e2, e1, hzz, sin_re, sin_im, Real.sinh_two_mul]
  ring

namespace MarkConfig

variable {C : MarkConfig}

theorem isOpen_domain : IsOpen C.domain := by
  simp only [domain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a => (isOpen_lt (continuous_re.sub continuous_const).abs
    continuous_const).inter (isOpen_lt (continuous_const.sub continuous_re).abs continuous_const)

/-- Between the least lower and the largest upper mark one is in the domain. -/
theorem mem_domain_of_between {x y : ℝ} (hτ : ∃ a, C.τ a ≤ x) (hκ : ∃ b, x ≤ C.κ b) :
    (x : ℂ) + y * I ∈ C.domain := by
  obtain ⟨a₀, ha₀⟩ := hτ
  obtain ⟨b₀, hb₀⟩ := hκ
  intro a
  have e : ((x : ℂ) + y * I).re = x := by simp
  rw [e, abs_lt, abs_lt]
  have h1 := C.lt a b₀
  have h2 := C.lt_add_one a b₀
  have h3 := C.lt a₀ a
  have h4 := C.lt_add_one a₀ a
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h5 := C.lt a₀ b₀
    have h6 := C.lt_add_one a₀ b₀
    by_contra hc
    push Not at hc
    linarith
  · linarith
  · linarith [C.lt a a]
  · linarith

/-- The offsets of a point of the upper half of the domain. -/
theorem offsets_mem {w : ℂ} (hw : w ∈ C.domain) (hi : 0 < w.im) (a : Fin 4) :
    (w - C.τ a ∈ unitStrip ∧ w - C.τ a ∈ slitPlane) ∧
      ((C.κ a : ℂ) - w ∈ unitStrip ∧ (C.κ a : ℂ) - w ∈ slitPlane) :=
  ⟨⟨show |(w - C.τ a).re| < 1 by simpa using (hw a).1, Or.inr (by simpa using hi.ne')⟩,
    show |((C.κ a : ℂ) - w).re| < 1 by simpa using (hw a).2, Or.inr (by simpa using hi.ne')⟩

/-- The derivative of the phase. -/
theorem hasDerivAt_phase {w : ℂ} (hw : w ∈ C.domain) (hi : 0 < w.im) :
    HasDerivAt C.phase (C.phaseDeriv w) w := by
  refine ((((hasDerivAt_id w).const_mul ((Real.pi : ℂ) * I)).sub
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      (hasDerivAt_sinPotential (offsets_mem hw hi a).1.1 (offsets_mem hw hi a).1.2).comp w
        ((hasDerivAt_id w).sub_const (C.τ a : ℂ)))).sub
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      (hasDerivAt_sinPotential (offsets_mem hw hi a).2.1 (offsets_mem hw hi a).2.2).comp w
        ((hasDerivAt_id w).const_sub (C.κ a : ℂ)))).congr_deriv ?_
  simp [phaseDeriv, sum_neg_distrib]

/-- The second derivative of the phase. -/
theorem hasDerivAt_phaseDeriv {w : ℂ} (hw : w ∈ C.domain) (hi : 0 < w.im) :
    HasDerivAt C.phaseDeriv (C.phaseDeriv2 w) w := by
  refine (((hasDerivAt_const w ((Real.pi : ℂ) * I)).sub
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      (hasDerivAt_sinLog (offsets_mem hw hi a).1.1 (offsets_mem hw hi a).1.2).comp w
        ((hasDerivAt_id w).sub_const (C.τ a : ℂ)))).add
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      (hasDerivAt_sinLog (offsets_mem hw hi a).2.1 (offsets_mem hw hi a).2.2).comp w
        ((hasDerivAt_id w).const_sub (C.κ a : ℂ)))).congr_deriv ?_
  simp [phaseDeriv2, sum_neg_distrib, ← sub_eq_add_neg]

/-- The rate as a sum of rates of the offsets. -/
theorem rate_eq (x y : ℝ) : C.rate x y = -(Real.pi * y) -
    ∑ a, sinRate ((x : ℂ) + y * I - C.τ a) - ∑ a, sinRate ((C.κ a : ℂ) - (x + y * I)) := by
  simp [rate, phase, sinRate, re_sum]

/-- The rate is continuous up to the real axis. -/
theorem continuousOn_rate :
    ContinuousOn (fun w : ℂ => C.rate w.re w.im) C.domain := by
  have e : (fun w : ℂ => C.rate w.re w.im) = fun w : ℂ =>
      -(Real.pi * w.im) - ∑ a, sinRate (w - C.τ a) - ∑ a, sinRate ((C.κ a : ℂ) - w) := by
    funext w
    rw [rate_eq, re_add_im]
  rw [e]
  refine (((continuous_const.mul continuous_im).neg.continuousOn).sub
    (continuousOn_finsetSum _ fun a _ => continuousOn_sinRate.comp
      (continuous_id.sub continuous_const).continuousOn fun w hw => ?_)).sub
    (continuousOn_finsetSum _ fun a _ => continuousOn_sinRate.comp
      (continuous_const.sub continuous_id).continuousOn fun w hw => ?_)
  · exact show |(w - C.τ a).re| < 1 by simpa using (hw a).1
  · exact show |((C.κ a : ℂ) - w).re| < 1 by simpa using (hw a).2

/-- Above the axis the rate has vertical derivative minus the slope. -/
theorem hasDerivAt_rate_vertical {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    HasDerivAt (fun t => C.rate x t) (-C.slope x y) y := by
  have h := (hasDerivAt_phase hx (by simpa using hy)).comp y
    (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ))
  exact (reCLM.hasFDerivAt.comp_hasDerivAt y h).congr_deriv (by simp [slope])

/-- Along a horizontal line the rate has the derivative `re phaseDeriv`. -/
theorem hasDerivAt_rate_horizontal {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    HasDerivAt (fun t => C.rate t y) (C.phaseDeriv (x + y * I)).re x := by
  have h := (hasDerivAt_phase hx (by simpa using hy)).comp x
    ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I))
  exact (reCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv (by simp)

/-- The second horizontal derivative of the rate. -/
theorem hasDerivAt_phaseDeriv_re {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (C.phaseDeriv (t + y * I)).re) (C.phaseDeriv2 (x + y * I)).re x := by
  have h := (hasDerivAt_phaseDeriv hx (by simpa using hy)).comp x
    ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I))
  exact (reCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv (by simp)

/-- The vertical derivative of the slope. -/
theorem hasDerivAt_slope {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    HasDerivAt (fun t => C.slope x t) (C.phaseDeriv2 (x + y * I)).re y := by
  have h := (hasDerivAt_phaseDeriv hx (by simpa using hy)).comp y
    (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ))
  exact (imCLM.hasFDerivAt.comp_hasDerivAt y h).congr_deriv (by simp)

/-- The slope as a sum of angles. -/
theorem slope_eq {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    C.slope x y = Real.pi - ∑ a, offsetAngle (x - C.τ a) y - ∑ a, offsetAngle (C.κ a - x) y := by
  have hκ : ∀ a, (sinLog ((C.κ a : ℂ) - (x + y * I))).im = -offsetAngle (C.κ a - x) y := fun a => by
    obtain ⟨h1, h2⟩ := ofReal_add_mul_I_mem (a := C.κ a - x) (by simpa using (hx a).2) hy
    rw [show (C.κ a : ℂ) - (x + y * I) = (starRingEnd ℂ) (((C.κ a - x : ℝ) : ℂ) + y * I) by
      simp; ring, (sinLog_conj h1 h2).1, conj_im]
    rfl
  have hτ : ∀ a, (sinLog ((x : ℂ) + y * I - C.τ a)).im = offsetAngle (x - C.τ a) y := fun a => by
    rw [offsetAngle]; congr 2; push_cast; ring
  simp only [slope, phaseDeriv, add_im, sub_im, im_sum, hκ, hτ, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, sum_neg_distrib]
  ring

/-- The real part of the second derivative as a sum of sines of twice the angles. -/
theorem phaseDeriv2_re_eq {x y : ℝ} (hx : (x : ℂ) + y * I ∈ C.domain) (hy : 0 < y) :
    (C.phaseDeriv2 (x + y * I)).re = -(Real.pi / Real.sinh (2 * (Real.pi * y)) *
      (∑ a, Real.sin (2 * offsetAngle (x - C.τ a) y) +
        ∑ a, Real.sin (2 * offsetAngle (C.κ a - x) y))) := by
  have hs : Real.sinh (2 * (Real.pi * y)) ≠ 0 := (Real.sinh_pos_iff.2 (by positivity)).ne'
  have hτ : ∀ a, Real.sin (2 * offsetAngle (x - C.τ a) y) = Real.sinh (2 * (Real.pi * y)) *
      (cot (Real.pi * ((x : ℂ) + y * I - C.τ a))).re := fun a => by
    rw [sin_two_mul_offsetAngle (by simpa using (hx a).1) hy]
    congr 3; push_cast; ring
  have hκ : ∀ a, Real.sin (2 * offsetAngle (C.κ a - x) y) = Real.sinh (2 * (Real.pi * y)) *
      (cot (Real.pi * ((C.κ a : ℂ) - (x + y * I)))).re := fun a => by
    rw [sin_two_mul_offsetAngle (by simpa using (hx a).2) hy, ← conj_re (cot _)]
    congr 2
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, map_div₀, ← cos_conj, ← sin_conj]
    simp only [map_mul, map_add, conj_ofReal, conj_I]
    push_cast
    ring_nf
  simp only [hτ, hκ, phaseDeriv2, sub_re, neg_re, re_sum, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, ← mul_sum]
  field_simp
  ring

end MarkConfig

end QuantumGroup.SixJAsymptotic
