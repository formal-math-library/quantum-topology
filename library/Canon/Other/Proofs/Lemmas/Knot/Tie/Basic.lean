import Canon.Other.Proofs.Lemmas.Knot.Tie.Inversion
import Canon.Other.Proofs.Lemmas.Knot.Tie.Replace
import Canon.Other.Proofs.Lemmas.Knot.Tie.Turn
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Long knots and tying them into knots

A long knot follows the first axis outside a ball. Given a knot and a chart in which a short arc
of it is a segment of the axis, a long knot is tied into the knot by shrinking it into the chart.
The type of the result does not depend on the scale, and is unchanged along a family of long
knots.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Tie

/-- A long knot that follows the first axis for parameters of absolute value at least `R` and is
otherwise in the open ball of radius `R`. -/
structure IsLongKnot (R : ℝ) (ℓ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ ℓ
  deriv_ne_zero : ∀ s, deriv ℓ s ≠ 0
  injective : Injective ℓ
  radius_pos : 0 < R
  eq_axis : ∀ s, R ≤ |s| → ℓ s = axis s
  norm_lt : ∀ s, |s| < R → ‖ℓ s‖ < R

/-- A family of regular injective curves that are the axis outside a common window consists of
long knots with one radius. -/
theorem exists_radius {L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hL : ContDiff ℝ ∞ (uncurry L))
    {R₀ : ℝ} (heq : ∀ u s, R₀ ≤ |s| → L u s = axis s)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (L u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (L u)) :
    ∃ R, R₀ ≤ R ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsLongKnot R (L u) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -R₀) (b := R₀))).exists_bound_of_continuousOn hL.continuous.continuousOn
  refine ⟨max (max R₀ C) 0 + 1, by linarith [le_max_left (max R₀ C) 0, le_max_left R₀ C],
    fun u hu => ⟨hL.comp (contDiff_const.prodMk contDiff_id), hd u hu, hinj u hu,
      by positivity, fun s hs => heq u s ?_, fun s hs => ?_⟩⟩
  · linarith [le_max_left (max R₀ C) 0, le_max_left R₀ C]
  · rcases le_total R₀ |s| with h | h
    · rwa [heq u s h, norm_axis]
    · calc ‖L u s‖ ≤ C := hC (u, s) ⟨hu, abs_le.1 h⟩
        _ < max (max R₀ C) 0 + 1 := by linarith [le_max_left (max R₀ C) 0, le_max_right R₀ C]

/-- The scaled long knot inside a larger ball. -/
lemma IsLongKnot.norm_smul_lt {R r W : ℝ} {ℓ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsLongKnot R ℓ) (hr : 0 < r) (hW : r * R < W) {s : ℝ} (hs : |s| < W) :
    ‖r • ℓ (s / r)‖ < W := by
  rcases lt_or_ge |s / r| R with h' | h'
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (h.norm_lt _ h') hr).trans hW
  · rwa [h.eq_axis _ h', smul_axis, norm_axis, mul_div_cancel₀ _ hr.ne']

/-- `χ` is a chart of the knot at `t₀`, clear up to `W`: it sends the axis onto the arc about
`t₀` parameter by parameter, and its ball of radius `W` meets the knot in that arc alone. -/
structure IsClear (K : Knot) (χ : AmbientIsotopy) (t₀ W : ℝ) : Prop where
  pos : 0 < W
  le_half : W ≤ 1 / 2
  eq_curve : ∀ s, |s| ≤ W → χ.toFun 1 (axis s) = K.curve (t₀ + s)
  eq_offset : ∀ x t, ‖x‖ ≤ W → K.curve t = χ.toFun 1 x → x = axis (Knot.offset t₀ t)

/-- The knot in a clear chart keeps within the window. -/
lemma IsClear.abs_offset {K : Knot} {χ : AmbientIsotopy} {t₀ W : ℝ} (h : IsClear K χ t₀ W)
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : ‖x‖ ≤ W) (he : K.curve t = χ.toFun 1 x) :
    |Knot.offset t₀ t| = ‖x‖ := by
  rw [h.eq_offset x t hx he, norm_axis]

/-- A smaller window is clear too. -/
lemma IsClear.mono {K : Knot} {χ : AmbientIsotopy} {t₀ W W' : ℝ} (h : IsClear K χ t₀ W)
    (h0 : 0 < W') (hW : W' ≤ W) : IsClear K χ t₀ W' :=
  ⟨h0, hW.trans h.le_half, fun s hs => h.eq_curve s (hs.trans hW),
    fun x t hx => h.eq_offset x t (hx.trans hW)⟩

/-- A straight chart is clear up to some window. -/
theorem exists_isClear {K : Knot} {χ : AmbientIsotopy} {t₀ δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, |s| ≤ δ → χ.toFun 1 (axis s) = K.curve (t₀ + s)) :
    ∃ W, IsClear K χ t₀ W := by
  wlog hδ2 : δ ≤ 1 / 2 generalizing δ
  · exact this one_half_pos (fun s hs => h s (hs.trans (le_of_not_ge hδ2))) le_rfl
  have hχ0 : χ.toFun 1 0 = K.curve t₀ := by
    simpa using h 0 (by simp [hδ.le])
  set S := (fun t => χ.invFun 1 (K.curve t)) '' Icc (t₀ + δ) (t₀ + 1 - δ) with hS
  have hSc : IsCompact S := isCompact_Icc.image
    ((χ.smooth_inv_at 1).continuous.comp K.contDiff_curve.continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ S := by
    rintro ⟨t, ⟨h1, h2⟩, e⟩
    have hKt : K.curve t = K.curve t₀ := by
      rw [← hχ0]
      simpa [χ.right_inv] using congrArg (χ.toFun 1) e
    have he := K.coe_eq_of_curve_eq hKt
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := t - t₀)).1
      (by rw [AddCircle.coe_sub, he, sub_self])
    simp only [zsmul_eq_mul, mul_one] at hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (n : ℝ) < 1 := by linarith
    have a : (0 : ℤ) < n := by exact_mod_cast hn0
    have b : n < 1 := by exact_mod_cast hn1
    omega
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0 h0
  refine ⟨min δ (ε / 2), by positivity, (min_le_left _ _).trans hδ2,
    fun s hs => h s (hs.trans (min_le_left _ _)), fun x t hx he => ?_⟩
  have hinv : χ.invFun 1 (K.curve t) = x := by rw [he, χ.left_inv]
  set o := Knot.offset t₀ t
  have hKo : K.curve (t₀ + o) = K.curve t := K.curve_add_offset t₀ t
  rcases le_total |o| δ with ho | ho
  · rw [← hinv, ← hKo, ← h o ho, χ.left_inv]
  · exfalso
    have ho2 : |o| ≤ 1 / 2 := Knot.abs_offset_le _ _
    have hxS : x ∈ S := by
      rcases le_total 0 o with hpos | hneg
      · rw [abs_of_nonneg hpos] at ho ho2
        exact ⟨t₀ + o, ⟨by linarith, by linarith⟩, by simp only [hKo, hinv]⟩
      · rw [abs_of_nonpos hneg] at ho ho2
        refine ⟨t₀ + o + 1, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [K.periodic_curve (t₀ + o), hKo, hinv]
    exact hεS (by rw [mem_ball_zero_iff]; linarith [min_le_right δ (ε / 2)]) hxS

/-- The curve of the long knot `ℓ` scaled by `r` and put in the chart `χ` at `t₀`. -/
def tieFun (K : Knot) (χ : AmbientIsotopy) (t₀ W r : ℝ) (ℓ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  Knot.replaceFun K t₀ W fun s => χ.toFun 1 (r • ℓ (s / r))

/-- `M` is got by tying the long knot `ℓ` into the chart `χ` of `K` at `t₀`, at some scale. -/
def IsTie (K : Knot) (χ : AmbientIsotopy) (t₀ : ℝ) (ℓ : ℝ → EuclideanSpace ℝ (Fin 3))
    (M : Knot) : Prop :=
  ∃ W r R, IsClear K χ t₀ W ∧ IsLongKnot R ℓ ∧ 0 < r ∧ r * R < W ∧
    M.curve = tieFun K χ t₀ W r ℓ

variable {K : Knot} {χ : AmbientIsotopy} {t₀ W R r : ℝ} {ℓ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Beyond the scaled radius the tied curve is the knot. -/
lemma tie_eq_curve (hc : IsClear K χ t₀ W) (hℓ : IsLongKnot R ℓ) (hr : 0 < r) {s : ℝ}
    (hs : r * R ≤ |s|) (hs' : |s| ≤ W) :
    χ.toFun 1 (r • ℓ (s / r)) = K.curve (t₀ + s) := by
  rw [hℓ.eq_axis _ (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith),
    smul_axis, mul_div_cancel₀ _ hr.ne', hc.eq_curve s hs']

/-- The window does not matter once it is clear and contains the scaled radius. -/
lemma tieFun_eq {W' : ℝ} (hc : IsClear K χ t₀ W') (hℓ : IsLongKnot R ℓ) (hr : 0 < r)
    (hW : r * R < W) (hWW : W ≤ W') : tieFun K χ t₀ W r ℓ = tieFun K χ t₀ W' r ℓ := by
  funext t
  rcases lt_or_ge |Knot.offset t₀ t| W with h | h
  · rw [tieFun, tieFun, Knot.replaceFun, Knot.replaceFun, if_pos h, if_pos (h.trans_le hWW)]
  · rw [tieFun, tieFun, Knot.replaceFun, Knot.replaceFun, if_neg h.not_gt]
    split_ifs with h'
    · rw [tie_eq_curve hc hℓ hr (hW.le.trans h) h'.le, K.curve_add_offset]
    · rfl

/-- The conditions for replacing an arc by a scaled long knot. -/
lemma tie_conditions (hc : IsClear K χ t₀ W) (hℓ : IsLongKnot R ℓ) (hr : 0 < r)
    (hW : r * R < W) :
    (∀ s, |s| < W → deriv (fun s => χ.toFun 1 (r • ℓ (s / r))) s ≠ 0) ∧
    (∀ s s', |s| < W → |s'| < W → χ.toFun 1 (r • ℓ (s / r)) = χ.toFun 1 (r • ℓ (s' / r)) →
      s = s') ∧
    ∀ s t, |s| < W → χ.toFun 1 (r • ℓ (s / r)) = K.curve t → |Knot.offset t₀ t| < W := by
  refine ⟨fun s _ => ?_, fun s s' _ _ e => ?_, fun s t hs e => ?_⟩
  · have hd : HasDerivAt (fun s => ℓ (s / r)) ((1 / r) • deriv ℓ (s / r)) s := by
      simpa [Function.comp_def] using
        (hℓ.smooth.differentiable (by simp) (s / r)).hasDerivAt.scomp s
          ((hasDerivAt_id' s).div_const r)
    exact deriv_comp_ne_zero (g := fun y => χ.toFun 1 (r • y))
      (h := fun z => r⁻¹ • χ.invFun 1 z) hd.differentiableAt
      (((χ.smooth_at 1).differentiable (by simp) _).comp _ (differentiableAt_id.const_smul r))
      (((χ.smooth_inv_at 1).differentiable (by simp) _).const_smul r⁻¹)
      (Eventually.of_forall fun y => by simp [χ.left_inv, hr.ne'])
      (by rw [hd.deriv]; exact smul_ne_zero (by simp [hr.ne']) (hℓ.deriv_ne_zero _))
  · have := hℓ.injective (smul_right_injective _ hr.ne' (χ.injective_at 1 e))
    field_simp at this
    exact this
  · rw [hc.abs_offset (hℓ.norm_smul_lt hr hW hs).le e.symm]
    exact hℓ.norm_smul_lt hr hW hs

/-- A long knot can be tied into every clear chart at every small scale. -/
theorem exists_tie (hc : IsClear K χ t₀ W) (hℓ : IsLongKnot R ℓ) (hr : 0 < r)
    (hW : r * R < W) : ∃ M : Knot, M.curve = tieFun K χ t₀ W r ℓ :=
  Knot.exists_replace
    ((χ.smooth_at 1).comp ((hℓ.smooth.comp (contDiff_id.div_const r)).const_smul r)) hW hc.le_half
    (fun _ hs hs' => tie_eq_curve hc hℓ hr hs hs')
    (tie_conditions hc hℓ hr hW).1 (tie_conditions hc hℓ hr hW).2.1
    (tie_conditions hc hℓ hr hW).2.2

/-- Ties exist in every straight chart. -/
theorem exists_isTie (hc : IsClear K χ t₀ W) (hℓ : IsLongKnot R ℓ) :
    ∃ M : Knot, IsTie K χ t₀ ℓ M := by
  have hR := hℓ.radius_pos
  have hW := hc.pos
  have h1 : W / (2 * R) * R < W := by
    rw [show W / (2 * R) * R = W / 2 by field_simp]; linarith
  obtain ⟨M, hM⟩ := exists_tie hc hℓ (div_pos hW (by linarith)) h1
  exact ⟨M, W, _, R, hc, hℓ, div_pos hW (by linarith), h1, hM⟩

/-- The ends of a family of ties, with a scale moving in time, have one knot type. -/
theorem type_eq_of_tie_family {L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hL : ContDiff ℝ ∞ (uncurry L)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ u, 0 < σ u)
    {w' : ℝ} (hσR : ∀ u, σ u * R ≤ w') (hw' : w' < W) (hc : IsClear K χ t₀ W)
    (heq : ∀ u s, R ≤ |s| → L u s = axis s)
    (hlong : ∀ u ∈ Icc (0 : ℝ) 1, IsLongKnot R (L u)) {M₀ M₁ : Knot}
    (h₀ : M₀.curve = tieFun K χ t₀ W (σ 0) (L 0))
    (h₁ : M₁.curve = tieFun K χ t₀ W (σ 1) (L 1)) : M₀.type = M₁.type := by
  refine Knot.type_eq_of_replace_family (g := fun u s => χ.toFun 1 (σ u • L u (s / σ u)))
    ((χ.smooth_at 1).comp ((hσ.comp contDiff_fst).smul (hL.comp (contDiff_fst.prodMk
      (contDiff_snd.div (hσ.comp contDiff_fst) fun p => (hσ0 p.1).ne')))))
    hw' hc.le_half (fun u s hs hs' => ?_)
    (fun u hu => (tie_conditions hc (hlong u hu) (hσ0 u) ((hσR u).trans_lt hw')).1)
    (fun u hu => (tie_conditions hc (hlong u hu) (hσ0 u) ((hσR u).trans_lt hw')).2.1)
    (fun u hu => (tie_conditions hc (hlong u hu) (hσ0 u) ((hσR u).trans_lt hw')).2.2) h₀ h₁
  rw [heq u _ (by rw [abs_div, abs_of_pos (hσ0 u), le_div_iff₀ (hσ0 u)]
                  linarith [hσR u]), smul_axis, mul_div_cancel₀ _ (hσ0 u).ne', hc.eq_curve s hs']

/-- The type of a tie does not depend on the scale. -/
theorem IsTie.type_eq {M M' : Knot} (h : IsTie K χ t₀ ℓ M) (h' : IsTie K χ t₀ ℓ M') :
    M.type = M'.type := by
  obtain ⟨W₁, r₁, R₁, hc₁, hℓ₁, hr₁, hW₁, hM⟩ := h
  obtain ⟨W₂, r₂, R₂, hc₂, hℓ₂, hr₂, hW₂, hM'⟩ := h'
  rw [tieFun_eq (W' := max W₁ W₂) (by rcases max_choice W₁ W₂ with e | e <;> rw [e] <;>
    assumption) hℓ₁ hr₁ hW₁ (le_max_left _ _)] at hM
  rw [tieFun_eq (W' := max W₁ W₂) (by rcases max_choice W₁ W₂ with e | e <;> rw [e] <;>
    assumption) hℓ₂ hr₂ hW₂ (le_max_right _ _)] at hM'
  have hR : IsLongKnot (min R₁ R₂) ℓ := by
    rcases min_choice R₁ R₂ with e | e <;> rw [e] <;> assumption
  have hc : IsClear K χ t₀ (max W₁ W₂) := by
    rcases max_choice W₁ W₂ with e | e <;> rw [e] <;> assumption
  set σ : ℝ → ℝ := fun u => r₁ + Real.smoothTransition u * (r₂ - r₁) with hσ
  have hσm : ∀ u, min r₁ r₂ ≤ σ u ∧ σ u ≤ max r₁ r₂ := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total r₁ r₂ with e | e
    · rw [min_eq_left e, max_eq_right e]; exact ⟨by simp only [σ]; nlinarith, by simp only [σ]; nlinarith⟩
    · rw [min_eq_right e, max_eq_left e]; exact ⟨by simp only [σ]; nlinarith, by simp only [σ]; nlinarith⟩
  refine type_eq_of_tie_family (L := fun _ => ℓ) (σ := σ) (hℓ₁.smooth.comp contDiff_snd)
    (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun u => (lt_min hr₁ hr₂).trans_le (hσm u).1) (R := min R₁ R₂)
    (w' := max (r₁ * R₁) (r₂ * R₂)) (fun u => ?_)
    (max_lt (hW₁.trans_le (le_max_left _ _)) (hW₂.trans_le (le_max_right _ _))) hc
    (fun _ s hs => hR.eq_axis s hs) (fun _ _ => hR) (by simpa [σ] using hM) (by simpa [σ] using hM')
  refine (mul_le_mul_of_nonneg_right (hσm u).2 hR.radius_pos.le).trans ?_
  rcases le_total r₁ r₂ with e | e
  · rw [max_eq_right e]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hr₂.le)
  · rw [max_eq_left e]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hr₁.le)

/-- Ties of the ends of a family of long knots have one type. -/
theorem type_eq_of_longKnot_family {L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hL : ContDiff ℝ ∞ (uncurry L)) (heq : ∀ u s, R ≤ |s| → L u s = axis s)
    (hlong : ∀ u ∈ Icc (0 : ℝ) 1, IsLongKnot R (L u)) {M₀ M₁ : Knot}
    (h₀ : IsTie K χ t₀ (L 0) M₀) (h₁ : IsTie K χ t₀ (L 1) M₁) : M₀.type = M₁.type := by
  obtain ⟨W, -, -, hc, -⟩ := id h₀
  have hR := (hlong 0 (left_mem_Icc.2 zero_le_one)).radius_pos
  have hW := hc.pos
  have h2 : W / (2 * R) * R < W := by
    rw [show W / (2 * R) * R = W / 2 by field_simp]; linarith
  have hr : 0 < W / (2 * R) := div_pos hW (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_tie hc (hlong 0 (left_mem_Icc.2 zero_le_one)) hr h2
  obtain ⟨N₁, hN₁⟩ := exists_tie hc (hlong 1 (right_mem_Icc.2 zero_le_one)) hr h2
  rw [h₀.type_eq ⟨W, _, R, hc, hlong 0 (left_mem_Icc.2 zero_le_one), hr, h2, hN₀⟩,
    h₁.type_eq ⟨W, _, R, hc, hlong 1 (right_mem_Icc.2 zero_le_one), hr, h2, hN₁⟩]
  exact type_eq_of_tie_family hL contDiff_const (fun _ => hr) (fun _ => le_rfl) h2 hc heq hlong
    hN₀ hN₁

end Canon.Tie
