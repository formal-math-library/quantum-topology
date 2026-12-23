import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Standard

/-!
# The profiles of the split of an edge

Increasing changes of one variable, each made from affine maps by smooth blends: the placement
`axisMap` of the axis of the standard chain in the axis of an edge, the map `holeShift` which
moves the hole of the second new leaf across the core, and the first coordinates `cutAxis b` of
the two maps that cut an edge.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.SplitModel

open ClaspModel (clamp)

/-- A smooth step from `0` at `p` to `1` at `q`. -/
def step (p q t : ℝ) : ℝ := Real.smoothTransition ((t - p) / (q - p))

/-- The function `f` up to `p`, continued by a blend to `g` from `q` on. -/
def blend (p q : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := (1 - step p q t) * f t + step p q t * g t

section Blend

variable {p q t : ℝ} (hpq : p < q)

theorem contDiff_step : ContDiff ℝ ∞ (step p q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_mem : step p q t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_blend {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (blend p q f g) :=
  ((contDiff_const.sub contDiff_step).mul hf).add (contDiff_step.mul hg)

include hpq

theorem blend_eq_left {f g : ℝ → ℝ} (h : t ≤ p) : blend p q f g t = f t := by
  rw [blend, step, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem blend_eq_right {f g : ℝ → ℝ} (h : q ≤ t) : blend p q f g t = g t := by
  rw [blend, step, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by linarith)).2 (by linarith))]
  ring

omit hpq in
theorem lt_blend (f g : ℝ → ℝ) {c : ℝ} (hf : c < f t) (hg : c < g t) : c < blend p q f g t := by
  obtain ⟨h0, h1⟩ := step_mem (p := p) (q := q) (t := t)
  rw [blend]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_le_mul_of_nonneg_left hf.le (sub_nonneg.2 h1), mul_lt_mul_of_pos_left hg h]

omit hpq in
theorem blend_le (f g : ℝ → ℝ) {c : ℝ} (hf : f t ≤ c) (hg : g t ≤ c) : blend p q f g t ≤ c := by
  obtain ⟨h0, h1⟩ := step_mem (p := p) (q := q) (t := t)
  rw [blend]
  nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hg h0]

/-- A blend of two increasing functions is increasing when the second is above the first on the
window. -/
theorem exists_hasDerivAt_blend {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (ha : 0 < a) (hb : 0 < b) (hfg : t ∈ Icc p q → f t ≤ g t) :
    ∃ d, 0 < d ∧ HasDerivAt (blend p q f g) d t := by
  have hs : HasDerivAt (step p q) (deriv (step p q) t) t :=
    (contDiff_step.differentiable (by simp) t).hasDerivAt
  have hmono : 0 ≤ deriv (step p q) t :=
    (Real.smoothTransition.monotone.comp fun x y h => by
      exact div_le_div_of_nonneg_right (sub_le_sub_right h p) (by linarith)).deriv_nonneg
  obtain ⟨h0, h1⟩ := step_mem (p := p) (q := q) (t := t)
  refine ⟨(1 - step p q t) * a + step p q t * b + deriv (step p q) t * (g t - f t), ?_,
    (((hs.const_sub 1).mul hf).add (hs.mul hg)).congr_deriv (by ring)⟩
  have hin : 0 ≤ deriv (step p q) t * (g t - f t) := by
    by_cases ht : t ∈ Icc p q
    · exact mul_nonneg hmono (sub_nonneg.2 (hfg ht))
    · have h : deriv (step p q) t = 0 := by
        rcases lt_or_gt_of_ne (fun e : t = p => ht ⟨e.ge, e.le.trans hpq.le⟩) with hl | hl
        · rw [(show step p q =ᶠ[𝓝 t] fun _ => (0 : ℝ) from (gt_mem_nhds hl).mono fun x hx =>
            Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx.le) (by linarith))).deriv_eq,
            deriv_const]
        · have hq : q < t := lt_of_not_ge fun hge => ht ⟨hl.le, hge⟩
          rw [(show step p q =ᶠ[𝓝 t] fun _ => (1 : ℝ) from (lt_mem_nhds hq).mono fun x hx =>
            Real.smoothTransition.one_of_one_le
              ((le_div_iff₀ (by linarith)).2 (by linarith [le_of_lt hx]))).deriv_eq, deriv_const]
      rw [h, zero_mul]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 h1) ha.le]

end Blend

/-- A function with positive derivative everywhere is strictly increasing. -/
theorem strictMono_of_exists_hasDerivAt {f : ℝ → ℝ} (h : ∀ t, ∃ d, 0 < d ∧ HasDerivAt f d t) :
    StrictMono f :=
  strictMono_of_deriv_pos fun t => by obtain ⟨d, hd, h⟩ := h t; rwa [h.deriv]

theorem hasDerivAt_line (a b t : ℝ) : HasDerivAt (fun x => a * x + b) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const b

/-! ### The placement of the axis -/

/-- The line through the turn at the far end. -/
def farLine (X : ℝ) : ℝ := 13 / 16 * X + 3 / 2

/-- The line through the turn in the hole. -/
def holeLine (X : ℝ) : ℝ := 13 / 2 * X + 5

/-- The line between the two. -/
def midLine (X : ℝ) : ℝ := 39 / 160 * X + 3 / 16

/-- The unbounded placement of the axis. -/
def axisBlend : ℝ → ℝ :=
  blend (-10 / 13) (-9 / 13) (blend (-32 / 13) (-30 / 13) farLine midLine) holeLine

/-- The placement of the axis of the standard chain in the axis of an edge, inside `(-3, 3)`. -/
def axisMap (X : ℝ) : ℝ := clamp 2 3 (axisBlend X)

theorem exists_hasDerivAt_axisBlend (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt axisBlend d t := by
  obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_blend (p := -32 / 13) (q := -30 / 13) (t := t)
    (by norm_num) (hasDerivAt_line (13 / 16) (3 / 2) t) (hasDerivAt_line (39 / 160) (3 / 16) t)
    (by norm_num) (by norm_num) fun h => by linarith [h.2]
  refine exists_hasDerivAt_blend (by norm_num) hA (hasDerivAt_line (13 / 2) 5 t) ha (by norm_num)
    fun h => ?_
  show blend _ _ farLine midLine t ≤ holeLine t
  rw [blend_eq_right (by norm_num) (by linarith [h.1]), midLine, holeLine]
  linarith [h.1]

theorem contDiff_axisMap : ContDiff ℝ ∞ axisMap :=
  ClaspModel.contDiff_clamp.comp (contDiff_blend (contDiff_blend
    (by unfold farLine; fun_prop) (by unfold midLine; fun_prop)) (by unfold holeLine; fun_prop))

theorem exists_hasDerivAt_axisMap (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt axisMap d t := by
  obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_axisBlend t
  obtain ⟨c, hc, hC⟩ := ClaspModel.exists_hasDerivAt_clamp (b := 2) (B := 3) (by norm_num)
    (by norm_num) (axisBlend t)
  exact ⟨c * a, mul_pos hc ha, hC.comp t hA⟩

theorem strictMono_axisMap : StrictMono axisMap :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_axisMap

theorem axisMap_mem (X : ℝ) : axisMap X ∈ Ioo (-3 : ℝ) 3 :=
  abs_lt.1 (ClaspModel.clamp_props (by norm_num) (by norm_num) (axisBlend X)).2

/-- Near the turn at the far end the placement is affine. -/
theorem axisMap_eq_far {X : ℝ} (h₁ : -48 / 13 ≤ X) (h₂ : X ≤ -32 / 13) :
    axisMap X = 13 / 16 * X + 3 / 2 := by
  have e : axisBlend X = 13 / 16 * X + 3 / 2 := by
    rw [axisBlend, blend_eq_left (by norm_num) (by linarith), blend_eq_left (by norm_num) h₂]
    rfl
  rw [axisMap, e, (ClaspModel.clamp_props (by norm_num) (by norm_num) _).1
    (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- Near the turn in the hole the placement is affine. -/
theorem axisMap_eq_hole {X : ℝ} (h₁ : -9 / 13 ≤ X) (h₂ : X ≤ -7 / 13) :
    axisMap X = 13 / 2 * X + 5 := by
  have e : axisBlend X = 13 / 2 * X + 5 := by
    rw [axisBlend, blend_eq_right (by norm_num) h₁]
    rfl
  rw [axisMap, e, (ClaspModel.clamp_props (by norm_num) (by norm_num) _).1
    (abs_le.2 ⟨by linarith, by linarith⟩)]

/-! ### Moving the hole -/

/-- The line on which the hole is moved. -/
def shiftLine (u : ℝ) : ℝ := 3 / 10 + (u + 46 / 65) / 10

/-- The change of the real part on the second oval which moves the hole to the core: it is the
identity outside `(-54/65, 1/2)` and at least `3/10` from `-46/65` on. -/
def holeShift : ℝ → ℝ :=
  blend (9 / 20) (1 / 2) (blend (-54 / 65) (-46 / 65) (fun u => u) shiftLine) fun u => u

theorem contDiff_holeShift : ContDiff ℝ ∞ holeShift :=
  contDiff_blend (contDiff_blend contDiff_id (by unfold shiftLine; fun_prop)) contDiff_id

theorem exists_hasDerivAt_holeShift (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt holeShift d t := by
  obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_blend (p := -54 / 65) (q := -46 / 65) (t := t)
    (f := fun u => u) (g := shiftLine) (by norm_num) (hasDerivAt_id t)
    ((((hasDerivAt_id t).add_const _).div_const _).const_add _) one_pos (by norm_num)
    fun h => by unfold shiftLine; linarith [h.2]
  refine exists_hasDerivAt_blend (by norm_num) hA (hasDerivAt_id t) ha one_pos fun h => ?_
  rw [blend_eq_right (by norm_num) (by linarith [h.1]), shiftLine]
  linarith [h.1]

theorem strictMono_holeShift : StrictMono holeShift :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeShift

theorem holeShift_eq_self {u : ℝ} (h : u ≤ -54 / 65 ∨ 1 / 2 ≤ u) : holeShift u = u := by
  rcases h with h | h
  · rw [holeShift, blend_eq_left (by norm_num) (by linarith), blend_eq_left (by norm_num) h]
  · rw [holeShift, blend_eq_right (by norm_num) h]

theorem le_holeShift {u : ℝ} (h : -46 / 65 ≤ u) : 3 / 10 ≤ holeShift u := by
  refine le_trans (le_of_eq ?_) (strictMono_holeShift.monotone h)
  rw [holeShift, blend_eq_left (by norm_num) (by norm_num), blend_eq_right (by norm_num) le_rfl,
    shiftLine]
  norm_num

/-- The real part on the second oval in the coordinate `a` of the cut edge. -/
def ovalParam (a : ℝ) : ℝ := holeShift (2 / 13 * a + 10 / 13)

/-! ### The axes of the two cuts -/

/-- The first coordinate of the cut at the side `b`. -/
def cutAxis : Bool → ℝ → ℝ
  | false => blend (-4) (-3) (fun a => a) fun a => axisMap (2 / 13 * a + -10 / 13)
  | true => blend 3 4 (fun a => axisMap (radius (ovalParam a))) fun a => a

theorem contDiff_cutAxis : ∀ b, ContDiff ℝ ∞ (cutAxis b)
  | false => contDiff_blend contDiff_id (contDiff_axisMap.comp (by fun_prop))
  | true => contDiff_blend (contDiff_axisMap.comp (contDiff_radius.comp
      (contDiff_holeShift.comp (by fun_prop)))) contDiff_id

theorem exists_hasDerivAt_cutAxis (b : Bool) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (cutAxis b) d t := by
  cases b
  · obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_axisMap (2 / 13 * t + -10 / 13)
    have h1 :=
      hA.comp t (hasDerivAt_line (2 / 13) (-10 / 13) t)
    exact exists_hasDerivAt_blend (by norm_num) (hasDerivAt_id t) h1 one_pos
      (mul_pos ha (by norm_num)) fun h => le_trans h.2 (axisMap_mem _).1.le
  · obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_axisMap (radius (ovalParam t))
    obtain ⟨c, hc, hC⟩ := exists_hasDerivAt_holeShift (2 / 13 * t + 10 / 13)
    have hr : HasDerivAt radius (deriv radius (ovalParam t)) (ovalParam t) :=
      (contDiff_radius.differentiable (by simp) _).hasDerivAt
    have h0 : HasDerivAt ovalParam (c * (2 / 13)) t :=
      hC.comp t (hasDerivAt_line (2 / 13) (10 / 13) t)
    have h1 := hA.comp t (hr.comp t h0)
    exact exists_hasDerivAt_blend (by norm_num) h1 (hasDerivAt_id t)
      (mul_pos ha (mul_pos (deriv_radius_pos _) (mul_pos hc (by norm_num))))
      one_pos fun h => le_trans (axisMap_mem _).2.le h.1

theorem strictMono_cutAxis (b : Bool) : StrictMono (cutAxis b) :=
  strictMono_of_exists_hasDerivAt (exists_hasDerivAt_cutAxis b)

theorem cutAxis_false_eq {a : ℝ} (h : -3 ≤ a) :
    cutAxis false a = axisMap (2 / 13 * a + -10 / 13) :=
  by rw [cutAxis, blend_eq_right (by norm_num) h]

theorem cutAxis_true_eq {a : ℝ} (h : a ≤ 3) : cutAxis true a = axisMap (radius (ovalParam a)) :=
  by rw [cutAxis, blend_eq_left (by norm_num) h]

theorem cutAxis_eq_self {b : Bool} {a : ℝ} (h : cond b (4 ≤ a) (a ≤ -4)) : cutAxis b a = a := by
  cases b
  · rw [cutAxis, blend_eq_left (by norm_num) h]
  · rw [cutAxis, blend_eq_right (by norm_num) h]

/-- The first coordinates of the two cuts stay in the edge, off the far joint. -/
theorem cutAxis_mem {b : Bool} {a : ℝ} (ha : cond b (a ∈ Icc (-13 : ℝ) 6) (a ∈ Icc (-6 : ℝ) 13)) :
    cutAxis b a ∈ cond b (Ioc (-4 : ℝ) 6) (Ico (-6 : ℝ) 4) := by
  cases b
  · have h := strictMono_cutAxis false
    refine ⟨?_, ?_⟩
    · refine le_of_eq_of_le ?_ (h.monotone ha.1)
      exact (cutAxis_eq_self (by norm_num)).symm
    · calc cutAxis false a ≤ cutAxis false 13 := h.monotone ha.2
        _ < 4 := by
          rw [cutAxis_false_eq (by norm_num)]
          linarith [(axisMap_mem (2 / 13 * (13 : ℝ) + -10 / 13)).2]
  · have h := strictMono_cutAxis true
    refine ⟨?_, ?_⟩
    · calc (-4 : ℝ) < cutAxis true (-13) := by
            rw [cutAxis_true_eq (by norm_num)]
            linarith [(axisMap_mem (radius (ovalParam (-13)))).1]
        _ ≤ cutAxis true a := h.monotone ha.1
    · refine le_of_le_of_eq (h.monotone ha.2) ?_
      exact cutAxis_eq_self (by norm_num)

end Canon.SplitModel
