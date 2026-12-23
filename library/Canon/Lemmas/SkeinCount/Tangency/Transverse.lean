/-
Transversality of the discs with a tangency.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.DiscMaps
import Canon.Lemmas.SkeinCount.Tangency.Disc

/-!
# Transversality of the discs with a tangency

For a small parameter `s` the discs are transverse to the flat brane, except at the point `1`
when `s = 0`, where the boundary is tangent to the field.  The chain is met only on the real
diameter, where the function `gauge` vanishes, and there transversely as `gauge` has simple zeros.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Tangency

/-! ### The diameter -/

/-- The height on the diameter. -/
def axisHeight (a : ℝ) : ℝ :=
  (1 - a ^ 2) / 2

/-- The first coordinate on the diameter. -/
def axisCosine (a : ℝ) : ℝ :=
  (1 + axisHeight a) * a

/-- The second imaginary part on the diameter, divided by the height. -/
def gauge (s a : ℝ) : ℝ :=
  -(axisHeight a ^ 2 * a ^ 3) + s * a * (1 - 2 * scaleN * axisHeight a ^ 4 * a ^ 4) +
    axisHeight a * cut (axisCosine a) - a * farCut (axisCosine a)

theorem contDiff_axisHeight : ContDiff ℝ ∞ axisHeight :=
  (contDiff_const.sub (contDiff_id.pow 2)).div_const 2

theorem contDiff_axisCosine : ContDiff ℝ ∞ axisCosine :=
  (contDiff_const.add contDiff_axisHeight).mul contDiff_id

theorem contDiff_gauge : ContDiff ℝ ∞ fun q : ℝ × ℝ => gauge q.1 q.2 := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => axisHeight q.2 := contDiff_axisHeight.comp contDiff_snd
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ => axisCosine q.2 := contDiff_axisCosine.comp contDiff_snd
  exact (((((hh.pow 2).mul (contDiff_snd.pow 3)).neg).add ((contDiff_fst.mul contDiff_snd).mul
    (contDiff_const.sub ((contDiff_const.mul (hh.pow 4)).mul (contDiff_snd.pow 4))))).add
      (hh.mul (contDiff_cut.comp hX))).sub (contDiff_snd.mul (contDiff_farCut.comp hX))

theorem contDiff_gauge_right (s : ℝ) : ContDiff ℝ ∞ (gauge s) := by
  have h := contDiff_gauge.comp
    ((contDiff_const (c := s)).prodMk (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)))
  exact h

theorem height_ofReal (a : ℝ) : height (a : ℂ) = axisHeight a := by
  simp [height, axisHeight]

theorem formula_axis_im (s a : ℝ) : (formula s (a : ℂ) 1).im = axisHeight a * gauge s a := by
  have hs : sine (a : ℂ) = mk 0 (axisHeight a * a) := by
    apply Complex.ext <;> simp [height_ofReal]
  have hc : cosine (a : ℂ) = (axisCosine a : ℂ) := by
    apply Complex.ext <;> simp [height_ofReal, axisCosine]
  simp only [formula, Matrix.cons_val_one, Matrix.cons_val_zero, hs, hc, height_ofReal]
  simp [extend, factor, mk, gauge, pow_succ]
  ring

theorem hasDerivAt_axisHeight (a : ℝ) : HasDerivAt axisHeight (-a) a := by
  refine (((hasDerivAt_pow 2 a).const_sub 1).div_const 2).congr_deriv ?_
  simp
  ring

theorem hasDerivAt_axisCosine (a : ℝ) :
    HasDerivAt axisCosine (-a * a + (1 + axisHeight a)) a := by
  refine (((hasDerivAt_axisHeight a).const_add 1).mul (hasDerivAt_id a)).congr_deriv ?_
  simp

theorem axisHeight_pos {a : ℝ} (h₀ : -1 < a) (h₁ : a < 1) : 0 < axisHeight a := by
  simp only [axisHeight]
  nlinarith

theorem axisHeight_nonneg {a : ℝ} (h₀ : -1 ≤ a) (h₁ : a ≤ 1) : 0 ≤ axisHeight a := by
  simp only [axisHeight]
  nlinarith

/-- Beyond `3/4` on the diameter the first coordinate exceeds `7/8`. -/
theorem lt_axisCosine {a : ℝ} (h₀ : 3 / 4 ≤ a) (h₁ : a ≤ 1) : 7 / 8 < axisCosine a := by
  have h := axisHeight_nonneg (by linarith : -1 ≤ a) h₁
  simp only [axisCosine, axisHeight] at *
  nlinarith [mul_nonneg (sub_nonneg.2 h₀) (sub_nonneg.2 h₁), sq_nonneg (a - 1)]

/-- At the parameter zero the zeros of the gauge are simple, short of `7/8`. -/
theorem gauge_zero_simple {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) (7 / 8)) :
    gauge 0 a ≠ 0 ∨ deriv (gauge 0) a ≠ 0 := by
  have hh := axisHeight_nonneg ha.1 (by linarith [ha.2])
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · left
    have hX : axisCosine a < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    have h1 := mul_nonneg hh (cut_nonneg (axisCosine a))
    have h2 := mul_pos (neg_pos.2 hneg) (farCut_pos hX)
    have h3 : 0 ≤ axisHeight a ^ 2 * (-a) ^ 3 :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (neg_nonneg.2 hneg.le) 3)
    simp only [gauge]
    nlinarith
  · left
    have := cut_pos (show (0 : ℝ) < 7 / 8 by norm_num)
    simp [gauge, axisHeight, axisCosine]
    exact this.ne'
  · have hhp := axisHeight_pos (by linarith : -1 < a) (by linarith [ha.2])
    have hX0 : 0 < axisCosine a := mul_pos (by linarith) hpos
    have hfar := farCut_eq_zero hX0.le
    rcases le_or_gt (7 / 8) (axisCosine a) with hX | hX
    · left
      have : 0 < axisHeight a ^ 2 * a ^ 3 := by positivity
      simp [gauge, cut_eq_zero hX, hfar]
      exact ⟨hhp.ne', hpos.ne'⟩
    by_cases h0 : gauge 0 a = 0
    swap
    · exact Or.inl h0
    right
    have ha34 : a < 3 / 4 := by
      by_contra hc
      linarith [lt_axisCosine (not_lt.1 hc) (by linarith [ha.2])]
    have hev : gauge 0 =ᶠ[𝓝 a]
        fun y => axisHeight y * cut (axisCosine y) - axisHeight y ^ 2 * y ^ 3 := by
      filter_upwards [(isOpen_Ioi.preimage contDiff_axisCosine.continuous).mem_nhds hX0] with y hy
      simp only [gauge, farCut_eq_zero (le_of_lt hy)]
      ring
    have hf : cut (axisCosine a) = axisHeight a * a ^ 3 := by
      simp [gauge, hfar] at h0
      refine mul_left_cancel₀ hhp.ne' ?_
      linarith [show axisHeight a * (axisHeight a * a ^ 3) = axisHeight a ^ 2 * a ^ 3 by ring]
    have hd := ((hasDerivAt_axisHeight a).mul
      ((contDiff_cut.differentiable (by norm_num) _).hasDerivAt.comp a
        (hasDerivAt_axisCosine a))).sub
      (((hasDerivAt_axisHeight a).pow 2).mul (hasDerivAt_pow 3 a))
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hX' : 0 ≤ -a * a + (1 + axisHeight a) := by
      simp only [axisHeight]
      nlinarith
    have hle := mul_nonpos_of_nonpos_of_nonneg (deriv_cut_nonpos (axisCosine a)) hX'
    simp [hf]
    intro hz
    have hk : 0 < 3 * axisHeight a - a ^ 2 := by
      simp only [axisHeight]
      nlinarith
    nlinarith [mul_pos (mul_pos hhp (pow_pos hpos 2)) hk, mul_nonpos_of_nonneg_of_nonpos hhp.le hle]

/-- Beyond `7/8` the zeros of the gauge are simple, for small parameters. -/
theorem gauge_simple_of_large {s a : ℝ} (hs : |s| < 1 / (4 * scaleN)) (h₀ : 7 / 8 < a)
    (h₁ : a < 1) : gauge s a ≠ 0 ∨ deriv (gauge s) a ≠ 0 := by
  by_cases h0 : gauge s a = 0
  swap
  · exact Or.inl h0
  right
  have hh := axisHeight_pos (by linarith : -1 < a) h₁
  have hX := lt_axisCosine (by linarith : 3 / 4 ≤ a) h₁.le
  let P : ℝ → ℝ := fun y =>
    -((axisHeight y * y) ^ 2) + s * (1 - 2 * scaleN * (axisHeight y * y) ^ 4)
  have hev : gauge s =ᶠ[𝓝 a] fun y => y * P y := by
    filter_upwards [(isOpen_Ioi.preimage contDiff_axisCosine.continuous).mem_nhds hX] with y hy
    have hy' : 7 / 8 < axisCosine y := hy
    simp only [gauge, P, cut_eq_zero hy'.le, farCut_eq_zero (by linarith : 0 ≤ axisCosine y)]
    ring
  have hP : P a = 0 := by
    have := hev.self_of_nhds
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by linarith : 0 < a).ne'
  have hy := (hasDerivAt_axisHeight a).mul (hasDerivAt_id a)
  have hd := (hasDerivAt_id a).mul ((hy.pow 2).neg.add
    ((((hy.pow 4).const_mul (2 * scaleN)).const_sub 1).const_mul s))
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  simp only [P] at hP
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.add_apply, id_eq]
  set y := axisHeight a * a with hydef
  have hy0 : 0 < y := mul_pos hh (by linarith)
  have hy' : -a * a + axisHeight a * 1 < 0 := by
    simp only [axisHeight]
    nlinarith
  have hk : 0 < y + 4 * s * scaleN * y ^ 3 := by
    have hy1 : y ≤ 1 := by rw [hydef, axisHeight]; nlinarith
    have hN : 0 < scaleN := by norm_num [scaleN]
    have hs' : |s| * (4 * scaleN) < 1 := by
      have := mul_lt_mul_of_pos_right hs (by positivity : 0 < 4 * scaleN)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have : |4 * s * scaleN * y ^ 2| < 1 := by
      rw [show 4 * s * scaleN * y ^ 2 = s * ((4 * scaleN) * y ^ 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * scaleN * y ^ 2), ← mul_assoc]
      calc |s| * (4 * scaleN) * y ^ 2 ≤ |s| * (4 * scaleN) * 1 := by
            exact mul_le_mul_of_nonneg_left (pow_le_one₀ hy0.le hy1) (by positivity)
        _ < 1 := by simpa using hs'
    have := mul_pos hy0 (show 0 < 1 + 4 * s * scaleN * y ^ 2 by linarith [(abs_lt.1 this).1])
    linarith
  refine ne_of_gt ?_
  push_cast
  nlinarith [mul_pos (mul_pos (by linarith : 0 < a) hk) (neg_pos.2 hy')]

/-- Zeros of the gauge are simple for all small parameters. -/
theorem exists_small : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ s : ℝ, |s| < ε →
    ∀ a ∈ Ioo (-1 : ℝ) 1, gauge s a ≠ 0 ∨ deriv (gauge s) a ≠ 0 := by
  have hderiv : ∀ s a,
      deriv (gauge s) a = fderiv ℝ (fun q : ℝ × ℝ => gauge q.1 q.2) (s, a) (0, 1) :=
    fun s a => by
      have h := (((contDiff_gauge.differentiable (by norm_num))
        (s, a)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_const a s).prodMk (hasDerivAt_id a)))
      exact h.deriv
  have hc : Continuous fun q : ℝ × ℝ => deriv (gauge q.1) q.2 := by
    simp only [hderiv]
    exact (contDiff_gauge.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a ∈ Icc (-1 : ℝ) (7 / 8),
      gauge s a ≠ 0 ∨ deriv (gauge s) a ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha =>
      ((isOpen_ne_fun contDiff_gauge.continuous continuous_const).union
        (isOpen_ne_fun hc continuous_const)).mem_nhds (gauge_zero_simple ha)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ (1 / (4 * scaleN)), lt_min hδ (by norm_num [scaleN]),
    (min_le_right _ _).trans (by norm_num [scaleN]), fun s hs a ha => ?_⟩
  rcases le_or_gt a (7 / 8) with h | h
  · exact hball (by simpa using hs.trans_le (min_le_left _ _)) a ⟨ha.1.le, h⟩
  · exact gauge_simple_of_large (hs.trans_le (min_le_right _ _)) h ha.2

/-- A bound for the parameters. -/
def small : ℝ :=
  exists_small.choose

theorem small_pos : 0 < small :=
  exists_small.choose_spec.1

theorem small_le : small ≤ 1 / 4 :=
  exists_small.choose_spec.2.1

theorem gauge_simple {s a : ℝ} (hs : |s| < small) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    gauge s a ≠ 0 ∨ deriv (gauge s) a ≠ 0 :=
  exists_small.choose_spec.2.2 s hs a ha

/-! ### The boundary tangent -/

theorem formula_zero_im (s : ℝ) (w : ℂ) : (formula s w 0).im =
    height w * w.im * (2 * (cosine w).re - deriv cut (cosine w).re) := by
  simp [formula, extend, pow_two]
  ring

theorem tangent_ne_zero {s a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : tangent s a b ≠ 0 := fun h0 => by
  have e0 : tangent s a b 0 = 0 := by rw [h0]; rfl
  have e2 : tangent s a b 2 = 0 := by rw [h0]; rfl
  simp [tangent] at e0 e2
  subst e2
  have hd := two_mul_sub_deriv_cut_pos (show (-1 : ℝ) ≤ 0 by norm_num)
  rcases e0 with e0 | e0
  · simp [e0] at h
  · linarith

/-- The tangent is along the field only at `1`, for the parameter zero. -/
theorem tangent_transverse {s a b : ℝ} (hs : |s| < small) (h : a ^ 2 + b ^ 2 = 1)
    (h0 : tangent s a b 0 = 0) (h1 : tangent s a b 1 = 0) : a = 1 ∧ b = 0 ∧ s = 0 := by
  simp [tangent] at h0 h1
  have hd := two_mul_sub_deriv_cut_pos (show -1 ≤ a by nlinarith [sq_nonneg b])
  have hb : b = 0 := h0.resolve_right hd.ne'
  subst hb
  have ha : a = 1 ∨ a = -1 := sq_eq_one_iff.1 (by linarith)
  rcases ha with rfl | rfl
  · refine ⟨rfl, rfl, ?_⟩
    have := farCut_eq_zero (show (0 : ℝ) ≤ 1 by norm_num)
    simp [this] at h1
    exact h1
  · exfalso
    have hfar : 1 / 3 ≤ farCut (-1) := by
      have h3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
      simp [farCut, expNegInvGlue, not_le.2 (zero_lt_one (α := ℝ))]
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h3
    simp at h1
    have := abs_lt.1 (hs.trans_le small_le)
    linarith [this.2]

/-! ### The discs -/

/-- The disc with parameter `s`. -/
abbrev disc (s : ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := formula s (val p)
  contMDiff_toFun := (contDiff_formula_right s).contMDiff.comp Disc.contMDiff_val
  nodes := ∅
  isNodeSet := isNodeSet_empty _

theorem mfderiv_disc (s : ℝ) (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => formula s (val x)) p v =
      fderiv ℝ (formula s) (val p)
        (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
  have h := ((contDiff_formula_right s).differentiable (by norm_num)
    (val p)).hasFDerivAt.hasMFDerivAt.comp p
      ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← Disc.mfderiv_val]
  exact DFunLike.congr_fun h.mfderiv v

theorem height_boundary {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) : height (val p) = 0 := by
  simp [height, Disc.sq_add_sq hp]

theorem height_interior {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    0 < height (val p) := by
  have := Disc.norm_lt_one hp
  simp only [height]
  linarith

/-- The derivatives at a boundary point. -/
theorem mfderiv_boundary (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => formula s (val x)) p (EuclideanSpace.single 1 1) =
        Disc.stretch p • Flat.real (tangent s (val p).re (val p).im) ∧
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => formula s (val x)) p (EuclideanSpace.single 0 1) =
        Disc.stretch p • Complex.I • Flat.real (tangent s (val p).re (val p).im) := by
  obtain ⟨h1, h2⟩ := fderiv_formula_boundary s (height_boundary hp)
  have hsc := Disc.scale_boundary (Disc.index p) ((mem_boundary_iff p).1 hp)
  refine ⟨(mfderiv_disc s p _).trans ?_, (mfderiv_disc s p _).trans ?_⟩
  · rw [Disc.planeEquiv_single_one, mul_one, hsc,
      show ((‖centre (Disc.index p) - val p‖ ^ 2 / 2 : ℝ) : ℂ) * (Complex.I * val p) =
        Disc.stretch p • (Complex.I * val p) from (Complex.real_smul).symm, map_smul, h1]
  · rw [Disc.planeEquiv_single_zero, hsc,
      show ((‖centre (Disc.index p) - val p‖ ^ 2 / 2 : ℝ) : ℂ) * (Complex.I * val p) * Complex.I =
        Disc.stretch p • (-val p) by
          rw [Complex.real_smul, Disc.stretch]; linear_combination
            ((‖centre (Disc.index p) - val p‖ ^ 2 / 2 : ℝ) : ℂ) * val p * Complex.I_sq,
      map_smul, h2]

theorem mapsTo_boundary (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    formula s (val p) = Flat.real (realCurve s (val p).re (val p).im) :=
  formula_boundary s (height_boundary hp)

theorem eq_of_disc {s s' : ℝ} {p q : Surface}
    (h : formula s (val p) = formula s' (val q)) : p = q :=
  val_injective (eq_of_formula (s := s) (s' := s') (norm_val_le p) (norm_val_le q)
    (congrFun h 0) (congrFun h 2))

theorem isEmbedded_disc (s : ℝ) : (disc s).IsEmbedded := by
  refine ⟨rfl, fun p q h => eq_of_disc h, fun (p : Surface) v w h => ?_⟩
  have h' := (mfderiv_disc s p v).symm.trans (h.trans (mfderiv_disc s p w))
  exact Disc.planeEquiv.injective
    (mul_left_cancel₀ (Disc.scale_ne_zero p) (injective_fderiv_formula s (norm_val_le p) h'))

/-- The field, pushed into `ℂ³`. -/
theorem field_push (m : EuclideanSpace ℝ (Fin 3)) :
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m
      (Flat.brane.vectorField 0 m)) = Flat.real Flat.field := by
  show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m Flat.field = _
  rw [mfderiv_eq_fderiv, Flat.real.fderiv]
  rfl

/-- Where the boundary tangent is not along the field it is independent of it. -/
theorem linearIndependent_boundary (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface)
    (hne : ¬ (tangent s (val p).re (val p).im 0 = 0 ∧ tangent s (val p).re (val p).im 1 = 0))
    (m : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ ![(show Fin 3 → ℂ from (disc s).partialDeriv p 1),
      (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m
        (Flat.brane.vectorField 0 m))] := by
  rw [field_push, show (disc s).partialDeriv p 1 = Disc.stretch p •
    Flat.real (tangent s (val p).re (val p).im) from (mfderiv_boundary s hp).1,
    LinearIndependent.pair_iff]
  intro a b hab
  have hs := (Disc.stretch_pos p).ne'
  have e0 := congrArg Complex.re (congrFun hab 0)
  have e1 := congrArg Complex.re (congrFun hab 1)
  have e2 := congrArg Complex.re (congrFun hab 2)
  simp [Flat.real_apply, Flat.field, hs] at e0 e1 e2
  have ha : a = 0 := by
    by_contra ha
    exact hne ⟨e0.resolve_left ha, e1.resolve_left ha⟩
  subst ha
  simpa using e2

/-- Along the boundary the discs are symplectic. -/
theorem symplectic_boundary (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    0 < Flat.form ![(show Fin 3 → ℂ from (disc s).partialDeriv p 1),
      (show Fin 3 → ℂ from (disc s).partialDeriv p 0)] := by
  rw [show (disc s).partialDeriv p 1 = Disc.stretch p •
    Flat.real (tangent s (val p).re (val p).im) from (mfderiv_boundary s hp).1,
    show (disc s).partialDeriv p 0 = Disc.stretch p •
      Complex.I • Flat.real (tangent s (val p).re (val p).im) from (mfderiv_boundary s hp).2]
  have hne : Disc.stretch p • Flat.real (tangent s (val p).re (val p).im) ≠ 0 := fun h =>
    tangent_ne_zero (Disc.sq_add_sq hp)
      (Flat.real_injective (((smul_eq_zero.1 h).resolve_left (Disc.stretch_pos p).ne').trans
        (map_zero _).symm))
  rw [smul_comm (Disc.stretch p) Complex.I]
  exact Flat.isTamed 0 _ hne

/-- Along the boundary the discs are holomorphic. -/
theorem isHolomorphicAlongBoundary_disc (s : ℝ) :
    (disc s).IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) := by
  intro p hp
  rw [show (disc s).partialDeriv p 1 = Disc.stretch p •
    Flat.real (tangent s (val p).re (val p).im) from (mfderiv_boundary s hp).1,
    show (disc s).partialDeriv p 0 = Disc.stretch p •
      Complex.I • Flat.real (tangent s (val p).re (val p).im) from (mfderiv_boundary s hp).2]
  exact smul_comm (Disc.stretch p) Complex.I _

/-- Inside, the disc has real first coordinates on a diameter only. -/
theorem eq_re_of_im_eq_zero {s : ℝ} {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : (formula s (val p) 0).im = 0) : val p = ((val p).re : ℂ) := by
  rw [formula_zero_im] at h
  rcases mul_eq_zero.1 h with h | h
  · exact Complex.ext rfl (by simpa using (mul_eq_zero.1 h).resolve_left (height_interior hp).ne')
  · exact absurd h (two_mul_sub_deriv_cut_pos (neg_one_le_cosine_re (norm_val_le p))).ne'

/-- Inside, the disc does not meet `ℝ³`. -/
theorem notMem_interior (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    formula s (val p) ∉ range Flat.real := by
  rintro ⟨x, hx⟩
  have hv := eq_re_of_im_eq_zero hp (s := s) (by rw [← hx, Flat.real_apply]; simp)
  have h2 : (formula s (val p) 2).im = 0 := by rw [← hx, Flat.real_apply]; simp
  have hs2 : height (val p) * (val p).re = 0 := by simpa [formula] using h2
  have hre : (val p).re = 0 := (mul_eq_zero.1 hs2).resolve_left (height_interior hp).ne'
  have h1 : (formula s (val p) 1).im = 0 := by rw [← hx, Flat.real_apply]; simp
  rw [hv, hre, formula_axis_im] at h1
  simp [axisHeight, gauge, axisCosine] at h1
  exact (cut_pos (show (0 : ℝ) < 7 / 8 by norm_num)).ne' h1

/-- Inside, the disc meets `ℝ³` nowhere and the chain transversely. -/
theorem transverse_interior {s : ℝ} (hs : |s| < small) {p : Surface}
    (hp : p ∈ (𝓡∂ 2).interior Surface) :
    formula s (val p) ∉ range (Flat.brane.map 0) ∧
      ∀ w, formula s (val p) = Flat.brane.chainMap 0 w → Function.Surjective
        (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
          (fun x => formula s (val x)) (Flat.brane.chainMap 0) p w) := by
  have hh := height_interior hp
  have hK := two_mul_sub_deriv_cut_pos (neg_one_le_cosine_re (norm_val_le p))
  refine ⟨notMem_interior s hp, fun w hw => ?_⟩
  have hw' : formula s (val p) = Flat.chainMap w := hw
  have hchain : (formula s (val p) 0).im = 0 ∧ (formula s (val p) 1).im = 0 := by
    rw [hw']
    rcases w with v | v <;> simp [Flat.chainMap, Flat.halfLinear_apply]
  have hv := eq_re_of_im_eq_zero hp hchain.1
  set a := (val p).re with ha_def
  have ha : a ∈ Ioo (-1 : ℝ) 1 := by
    have := Disc.norm_lt_one hp
    constructor <;> nlinarith [sq_nonneg (val p).im]
  have hha : axisHeight a = height (val p) := by rw [hv, height_ofReal]
  have hG : gauge s a = 0 := by
    have h1 := hchain.2
    rw [hv, formula_axis_im] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hha ▸ hh.ne')
  have hG' := (gauge_simple hs ha).resolve_left (not_not.2 hG)
  set L := fderiv ℝ (formula s) (val p)
  have hF := ((contDiff_formula_right s).differentiable (by norm_num) (val p)).hasFDerivAt
  have hI1 : (L 1 1).im = axisHeight a * deriv (gauge s) a := by
    have hline : HasDerivAt (fun y : ℝ => (formula s (y : ℂ) 1).im) (L 1 1).im a := by
      have hd := (Complex.imCLM.hasFDerivAt.comp (val p) ((hasFDerivAt_pi'.1 hF) 1))
      rw [hv] at hd
      have h := hd.comp_hasDerivAt a
        ((hasDerivAt_id a).ofReal_comp.congr_deriv Complex.ofReal_one)
      rw [show L = fderiv ℝ (formula s) (a : ℂ) from congrArg _ hv]
      exact h
    have hprod : HasDerivAt (fun y : ℝ => (formula s (y : ℂ) 1).im)
        (-a * gauge s a + axisHeight a * deriv (gauge s) a) a := by
      simp only [formula_axis_im]
      exact (hasDerivAt_axisHeight a).mul
        ((contDiff_gauge_right s).differentiable (by norm_num) a).hasDerivAt
    rw [hline.unique hprod, hG]
    ring
  have him0 : ∀ δ : ℂ, (L δ 0).im =
      height (val p) * δ.im * (2 * (cosine (val p)).re - deriv cut (cosine (val p)).re) :=
      fun δ => by
    have hd := (Complex.imCLM.hasFDerivAt.comp (val p) ((hasFDerivAt_pi'.1 hF) 0))
    have hk : ContDiff ℝ ∞ fun z => 2 * (cosine z).re - deriv cut (cosine z).re :=
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_cosine)).sub
        ((contDiff_infty_iff_deriv.1 contDiff_cut).2.comp
          (Complex.reCLM.contDiff.comp contDiff_cosine))
    have hprod := ((contDiff_height.differentiable (by norm_num) (val p)).hasFDerivAt.mul
      (Complex.imCLM.hasFDerivAt (x := val p))).mul
        ((hk.differentiable (by norm_num)) (val p)).hasFDerivAt
    have e := DFunLike.congr_fun (hd.unique (hprod.congr_of_eventuallyEq
      (Eventually.of_forall fun z => formula_zero_im s z))) δ
    have hb : (val p).im = 0 := by rw [hv]; simp
    simp [hb] at e
    refine e.trans ?_
    simp
    ring
  intro q
  let β : ℝ :=
    (q 0).im / (height (val p) * (2 * (cosine (val p)).re - deriv cut (cosine (val p)).re))
  let α : ℝ := ((q 1).im - β * (L Complex.I 1).im) / (L 1 1).im
  let δ : ℂ := α • (1 : ℂ) + β • Complex.I
  have hd0 : (L δ 0).im = (q 0).im := by
    rw [him0, show δ.im = β by simp [δ]]
    simp only [β]
    field_simp
  have hd1 : (L δ 1).im = (q 1).im := by
    have hne : (L 1 1).im ≠ 0 := by
      rw [hI1]
      exact mul_ne_zero (axisHeight_pos ha.1 ha.2).ne' hG'
    simp only [δ, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im,
      smul_eq_mul, α]
    field_simp
    ring
  let u := Disc.planeEquiv.symm (δ / Disc.scale (Disc.index p) (val p))
  have hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => formula s (val x)) p u = L δ := by
    rw [mfderiv_disc, ContinuousLinearEquiv.apply_symm_apply,
      mul_div_cancel₀ _ (Disc.scale_ne_zero p)]
  rcases w with y | y
  · refine ⟨(u, WithLp.toLp 2 ![(q 2).im - (L δ 2).im, (q 0).re - (L δ 0).re, (q 1).re - (L δ 1).re,
      (q 2).re - (L δ 2).re]), ?_⟩
    refine (congrArg₂ (fun a b : Fin 3 → ℂ => a + b) hu
      (Flat.mfderiv_chainMap_inl y _)).trans ?_
    rw [Flat.halfLinear_apply]
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [hd0, hd1]
  · refine ⟨(u, WithLp.toLp 2 ![-((q 2).im - (L δ 2).im), (q 0).re - (L δ 0).re,
      (q 1).re - (L δ 1).re, (q 2).re - (L δ 2).re]), ?_⟩
    refine (congrArg₂ (fun a b : Fin 3 → ℂ => a + b) hu
      (Flat.mfderiv_chainMap_inr y _)).trans ?_
    rw [Flat.halfLinear_apply]
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [hd0, hd1]

/-- The point of tangency. -/
def point : Surface :=
  ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩

theorem val_point : val point = 1 := rfl

theorem point_mem_boundary : point ∈ (𝓡∂ 2).boundary Surface :=
  (mem_boundary_iff point).2 (by simp [val_point])

/-- A disc with small parameter is transverse off the point `1`, and it is symplectic there. -/
theorem isTransverseOff_disc {s : ℝ} (hs : |s| < small) :
    (disc s).IsTransverseOff Flat.brane.toBraneFamily 0 {point} ∧
      0 < Flat.form ![(show Fin 3 → ℂ from (disc s).partialDeriv point 1),
        (show Fin 3 → ℂ from (disc s).partialDeriv point 0)] := by
  refine ⟨NodalMap.isTransverseOff_of_radial ⟨fun p hp => ⟨_, (mapsTo_boundary s hp).symm⟩,
    fun p hp => ⟨?_, fun m _ => ?_⟩, fun p hp => transverse_interior hs hp.1⟩,
      symplectic_boundary s point_mem_boundary⟩
  · exact symplectic_boundary s hp.1
  · refine linearIndependent_boundary s hp.1 (fun h => hp.2 ?_) m
    obtain ⟨ha, hb, -⟩ := tangent_transverse hs (Disc.sq_add_sq hp.1) h.1 h.2
    exact val_injective
      (Complex.ext (by simpa [val_point] using ha) (by simpa [val_point] using hb))

/-- Off the parameter zero the discs are transverse. -/
theorem isTransverse_disc {s : ℝ} (hs : |s| < small) (h0 : s ≠ 0) :
    (disc s).IsTransverse Flat.brane.toBraneFamily 0 := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ⟨_, (mapsTo_boundary s hp).symm⟩,
    fun p hp => ⟨?_, fun m _ => ?_⟩, fun p hp => transverse_interior hs hp.1⟩
  · exact symplectic_boundary s hp.1
  · exact linearIndependent_boundary s hp.1
      (fun h => h0 (tangent_transverse hs (Disc.sq_add_sq hp.1) h.1 h.2).2.2) m

/-- At the parameter zero the boundary is tangent to the field at `1`. -/
theorem not_linearIndependent_point (m : EuclideanSpace ℝ (Fin 3)) :
    ¬ LinearIndependent ℝ ![(show Fin 3 → ℂ from (disc 0).partialDeriv point 1),
      (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m
        (Flat.brane.vectorField 0 m))] := by
  rw [field_push, show (disc 0).partialDeriv point 1 = Disc.stretch point •
    Flat.real (tangent 0 (val point).re (val point).im) from
      (mfderiv_boundary 0 point_mem_boundary).1,
    LinearIndependent.pair_iff]
  intro h
  have := (h 1 (-Disc.stretch point) ?_).1
  · exact one_ne_zero this
  funext k
  apply Complex.ext <;> fin_cases k <;>
    simp [val_point, tangent, Flat.real_apply, Flat.field, farCut_eq_zero]

end SkeinsOnBranes.Tangency
