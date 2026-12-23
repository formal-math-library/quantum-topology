/-
The loop that runs twice around the first factor of the torus, traversed by a loop of class
`(2, 0)` that passes straight through its crossing.
-/
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.MarkedSurface.TorusLoop.Generic

/-!
# A traversal of the loop that runs twice around the torus

The set `MarkedSurface.torusDouble`, given in the angles `x`, `y` of the two factors of the torus
by `|y| = min |x| 2`, is the image of the loop `θ ↦ (exp (2 i θ), exp (i g(θ)))`, where
`g(θ) = max (-2) (min 2 (2 arcsin (sin θ)))`.

* `MarkedSurface.doubleAngle`: the function `g`.
* `MarkedSurface.exists_loop_torusDouble`: the loop; it has class `(2, 0)`, takes distinct
  parameters to distinct points except at the point `(1, 1)`, and runs along the real axis of a
  planar chart in which `torusDouble` is the cross at each of the two parameters that it sends
  to `(1, 1)`.
-/

open Set Filter Topology
open scoped Real

namespace MarkedSurface

/-- The three cases of the value `max (-2) (min 2 y)`. -/
theorem max_min_two_cases (y : ℝ) :
    (y ≤ -2 ∧ max (-2) (min 2 y) = -2) ∨ (-2 ≤ y ∧ y ≤ 2 ∧ max (-2) (min 2 y) = y) ∨
      (2 ≤ y ∧ max (-2) (min 2 y) = 2) := by
  rcases le_total y (-2) with h | h
  · exact Or.inl ⟨h, by rw [min_eq_right (by linarith), max_eq_left h]⟩
  · rcases le_total y 2 with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', by rw [min_eq_right h', max_eq_right h]⟩)
    · exact Or.inr (Or.inr ⟨h', by rw [min_eq_left h', max_eq_right (by norm_num)]⟩)

/-- The angle `max (-2) (min 2 (2 arcsin (sin θ)))`: the height of the loop that runs twice
around the torus at the parameter `θ`. -/
noncomputable def doubleAngle (θ : ℝ) : ℝ := max (-2) (min 2 (2 * Real.arcsin (Real.sin θ)))

/-- The height is a continuous function of the parameter. -/
theorem continuous_doubleAngle : Continuous doubleAngle := by
  unfold doubleAngle
  fun_prop

/-- The height has period `2π`. -/
theorem doubleAngle_periodic : Function.Periodic doubleAngle (2 * π) := fun θ => by
  unfold doubleAngle
  rw [Real.sin_add_two_pi]

/-- The height is at most `2` in absolute value. -/
theorem abs_doubleAngle_le (θ : ℝ) : |doubleAngle θ| ≤ 2 := by
  unfold doubleAngle
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Half a turn of the parameter changes the sign of the height. -/
theorem doubleAngle_add_pi (θ : ℝ) : doubleAngle (θ + π) = -doubleAngle θ := by
  unfold doubleAngle
  rw [Real.sin_add_pi, Real.arcsin_neg, mul_neg]
  generalize 2 * Real.arcsin (Real.sin θ) = y
  rcases max_min_two_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
    rcases max_min_two_cases (-y) with ⟨k, e'⟩ | ⟨k, k', e'⟩ | ⟨k, e'⟩ <;> rw [e, e'] <;>
    linarith

/-- The height vanishes exactly at the multiples of `π`. -/
theorem doubleAngle_eq_zero_iff {θ : ℝ} : doubleAngle θ = 0 ↔ Real.sin θ = 0 := by
  unfold doubleAngle
  rw [← Real.arcsin_eq_zero_iff (x := Real.sin θ)]
  generalize Real.arcsin (Real.sin θ) = a
  constructor
  · intro h
    rcases max_min_two_cases (2 * a) with ⟨k, e⟩ | ⟨k, k', e⟩ | ⟨k, e⟩ <;> rw [e] at h <;> linarith
  · rintro rfl
    rcases max_min_two_cases (2 * (0 : ℝ)) with ⟨k, e⟩ | ⟨k, k', e⟩ | ⟨k, e⟩ <;> rw [e] <;>
      linarith

/-- Near the parameter `0` the height is twice the parameter. -/
theorem doubleAngle_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : doubleAngle t = 2 * t := by
  have h1 := abs_le.1 ht
  have hpi := Real.pi_gt_three
  unfold doubleAngle
  rw [Real.arcsin_sin (by linarith) (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith)]

/-- The height and the first angle: the absolute value of the height at `θ` is `min |x| 2` for
the angle `x` of the point `exp (2 i θ)`. -/
theorem abs_doubleAngle (θ : ℝ) : |doubleAngle θ| = cutAngle (Circle.exp (2 * θ)) := by
  have ha1 := Real.neg_pi_div_two_le_arcsin (Real.sin θ)
  have ha2 := Real.arcsin_le_pi_div_two (Real.sin θ)
  have hs : Real.sin (Real.arcsin (Real.sin θ)) = Real.sin θ :=
    Real.sin_arcsin (Real.neg_one_le_sin θ) (Real.sin_le_one θ)
  have hcos : Real.cos (2 * θ) = Real.cos |2 * Real.arcsin (Real.sin θ)| := by
    rw [Real.cos_abs, Real.cos_two_mul', Real.cos_two_mul', Real.cos_sq', Real.cos_sq', hs]
  have harg : |((Circle.exp (2 * θ) : Circle) : ℂ).arg| = |2 * Real.arcsin (Real.sin θ)| := by
    rw [abs_arg_eq_arccos_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos,
      Real.arccos_cos (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)]
  unfold cutAngle doubleAngle
  rw [harg]
  generalize 2 * Real.arcsin (Real.sin θ) = y
  rcases max_min_two_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩
  · rw [e, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), min_eq_right]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [e, min_eq_left (abs_le.2 ⟨h, h'⟩)]
  · rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 2), min_eq_right]
    rw [abs_of_nonneg (by linarith)]
    exact h

/-! ### Two charts at the crossing -/

/-- Two planar charts of the torus at the point `(1, 1)` in which the loop that runs twice
around is the cross: on the points with angles `x`, `y` of absolute value less than `2` the
first chart is `(x + i y) (1 - i) / 2`, with imaginary part `(y - x) / 2`, and the second chart
is the first one turned by a right angle, with imaginary part `(x + y) / 2`. -/
theorem exists_charts_torusDouble :
    ∃ e e' : OpenPartialHomeomorph (Circle × Circle) ℂ,
      ((1 : Circle), (1 : Circle)) ∈ e.source ∧ e (1, 1) = 0 ∧
      e '' (torusDouble ∩ e.source) = cross ∩ e.target ∧
      (∀ q, (e q).im = ((q.2 : ℂ).arg - (q.1 : ℂ).arg) / 2) ∧
      ((1 : Circle), (1 : Circle)) ∈ e'.source ∧ e' (1, 1) = 0 ∧
      e' '' (torusDouble ∩ e'.source) = cross ∩ e'.target ∧
      ∀ q, (e' q).im = ((q.1 : ℂ).arg + (q.2 : ℂ).arg) / 2 := by
  obtain ⟨c, hcs, hct, hc⟩ := exists_arcChart
  have hne : ((1 - Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    ((c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
      (Homeomorph.mulLeft₀ _ hne) with he
  set e' : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) with he'
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = ((q.1 : ℂ).arg + (q.2 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have him : ∀ q : Circle × Circle, (e q).im = ((q.2 : ℂ).arg - (q.1 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have hre' : ∀ q : Circle × Circle, (e' q).re = -(e q).im := fun q => by
    change (Complex.I * e q).re = _
    simp
  have him' : ∀ q : Circle × Circle, (e' q).im = (e q).re := fun q => by
    change (Complex.I * e q).im = _
    simp
  have h1 : ((1 : Circle), (1 : Circle)) ∈ e.source := by
    rw [hsrc]
    simp
  have h0 : e (1, 1) = 0 := by
    apply Complex.ext
    · rw [hre]
      simp
    · rw [him]
      simp
  have hcross : ∀ q ∈ e.source, (q ∈ torusDouble ↔ e q ∈ cross) := by
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (e q).re = 0 ∨ (e q).im = 0
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff]
    simp only [torusDouble, cutAngle, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq
    grind
  refine ⟨e, e', h1, h0, (image_inter_source_eq_iff e).2 hcross, him, h1, ?_, ?_, fun q => ?_⟩
  · change Complex.I * e (1, 1) = 0
    rw [h0, mul_zero]
  · refine (image_inter_source_eq_iff e').2 fun q hq => ?_
    rw [hcross q hq]
    change (e q).re = 0 ∨ (e q).im = 0 ↔ (e' q).re = 0 ∨ (e' q).im = 0
    rw [hre', him', neg_eq_zero]
    exact or_comm
  · rw [him', hre]

/-! ### The loop -/

/-- The loop that runs twice around the torus passes through `(1, 1)` at the multiples of
`π`. -/
theorem torusDouble_loop_eq_one_iff {θ : ℝ} :
    ((Circle.exp (2 * θ), Circle.exp (doubleAngle θ)) : Circle × Circle) = (1, 1) ↔
      Real.sin θ = 0 := by
  constructor
  · intro h
    have h1 : Circle.exp (2 * θ) = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact (Prod.ext_iff.1 h).1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    rw [Real.sin_eq_zero_iff]
    exact ⟨n, by linarith⟩
  · intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * θ) = 1
      rw [← Circle.exp_zero, Circle.exp_eq_exp]
      exact ⟨n, by rw [← hn]; ring⟩
    · change Circle.exp (doubleAngle θ) = 1
      rw [doubleAngle_eq_zero_iff.2 h, Circle.exp_zero]

/-- **The loop that runs twice around the torus.**  The set `torusDouble` is the image of the
loop `θ ↦ (exp (2 i θ), exp (i g(θ)))` with `g(θ) = max (-2) (min 2 (2 arcsin (sin θ)))`.  This
loop has class `(2, 0)`; it takes distinct parameters to distinct points except at the point
`(1, 1)`; and at each parameter that it sends to `(1, 1)` it runs along the real axis of a planar
chart in which `torusDouble` is the cross. -/
theorem exists_loop_torusDouble :
    ∃ c : C(Circle, Circle × Circle),
      range c = torusDouble ∧ Torus.loopClass c = ![2, 0] ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ c ζ = (1, 1)) ∧
      ∀ ζ, c ζ = (1, 1) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (torusDouble ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  have hpi := Real.pi_gt_three
  have hΓ : Continuous fun θ : ℝ =>
      ((Circle.exp (2 * θ), Circle.exp (doubleAngle θ)) : Circle × Circle) :=
    (Circle.exp.continuous.comp (by fun_prop)).prodMk
      (Circle.exp.continuous.comp continuous_doubleAngle)
  have hper : Function.Periodic (fun θ : ℝ =>
      ((Circle.exp (2 * θ), Circle.exp (doubleAngle θ)) : Circle × Circle)) (2 * π) := by
    intro θ
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * (θ + 2 * π)) = Circle.exp (2 * θ)
      rw [Circle.exp_eq_exp]
      exact ⟨2, by push_cast; ring⟩
    · change Circle.exp (doubleAngle (θ + 2 * π)) = Circle.exp (doubleAngle θ)
      rw [doubleAngle_periodic θ]
  obtain ⟨c, hc⟩ := exists_loop_of_periodic hΓ hper
  have hargd : ∀ θ, ((Circle.exp (doubleAngle θ) : Circle) : ℂ).arg = doubleAngle θ := fun θ => by
    have h := abs_le.1 (abs_doubleAngle_le θ)
    exact Circle.arg_exp (by linarith) (by linarith)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · -- the image
    ext q
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      rw [hc]
      change |((Circle.exp (doubleAngle θ) : Circle) : ℂ).arg| = cutAngle (Circle.exp (2 * θ))
      rw [hargd, abs_doubleAngle]
    · intro hq
      rw [torusDouble_eq] at hq
      have h1 : Circle.exp (2 * ((q.1 : ℂ).arg / 2)) = q.1 := by
        rw [mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
      have h2 : Circle.exp (2 * ((q.1 : ℂ).arg / 2 + π)) = q.1 := by
        have h : Circle.exp (2 * ((q.1 : ℂ).arg / 2 + π)) =
            Circle.exp (2 * ((q.1 : ℂ).arg / 2)) :=
          Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
        rw [h, h1]
      have h3 := abs_doubleAngle ((q.1 : ℂ).arg / 2)
      rw [h1, abs_eq (cutAngle_nonneg _)] at h3
      have h4 := doubleAngle_add_pi ((q.1 : ℂ).arg / 2)
      rcases hq with hq | hq
      · have hq' : q.2 = Circle.exp (cutAngle q.1) := hq
        rcases h3 with h3 | h3
        · exact ⟨Circle.exp ((q.1 : ℂ).arg / 2), by rw [hc, h1, h3, ← hq']⟩
        · refine ⟨Circle.exp ((q.1 : ℂ).arg / 2 + π), ?_⟩
          rw [hc, h2, h4, h3, neg_neg, ← hq']
      · have hq' : q.2 = Circle.exp (-cutAngle q.1) := hq
        rcases h3 with h3 | h3
        · refine ⟨Circle.exp ((q.1 : ℂ).arg / 2 + π), ?_⟩
          rw [hc, h2, h4, h3, ← hq']
        · exact ⟨Circle.exp ((q.1 : ℂ).arg / 2), by rw [hc, h1, h3, ← hq']⟩
  · -- the class
    have h1 : Circle.degree (ContinuousMap.fst.comp c) = 2 :=
      Circle.degree_eq_of_lift (F := fun θ => 2 * θ) (by fun_prop)
        (fun θ => by
          change _ = (c (Circle.exp θ)).1
          rw [hc]) (t := 0) (by push_cast; ring)
    have h2 : Circle.degree (ContinuousMap.snd.comp c) = 0 :=
      Circle.degree_eq_of_lift (F := doubleAngle) continuous_doubleAngle
        (fun θ => by
          change _ = (c (Circle.exp θ)).2
          rw [hc]) (t := 0) (by rw [doubleAngle_periodic 0]; simp)
    unfold Torus.loopClass
    rw [h1, h2]
  · -- distinct parameters, distinct points, except at `(1, 1)`
    intro ζ ζ' h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective ζ'
    rw [hc, hc] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change Circle.exp (2 * θ) = Circle.exp (2 * θ') at h1
    change Circle.exp (doubleAngle θ) = Circle.exp (doubleAngle θ') at h2
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · exact Or.inl (Circle.exp_eq_exp.2 ⟨k, by push_cast at hn; linarith⟩)
    · right
      have hθ : θ = θ' + π + k * (2 * π) := by push_cast at hn; linarith
      have hd : doubleAngle θ = -doubleAngle θ' := by
        rw [hθ, (doubleAngle_periodic.int_mul k) (θ' + π), doubleAngle_add_pi]
      rw [hd] at h2
      have hb := abs_le.1 (abs_doubleAngle_le θ')
      have h0 : doubleAngle θ' = 0 := by
        rcases le_total 0 (doubleAngle θ') with hs | hs
        · exact eq_zero_of_exp_eq_exp_neg hs (by linarith) h2.symm
        · have := eq_zero_of_exp_eq_exp_neg (t := -doubleAngle θ') (by linarith) (by linarith)
            (by rw [neg_neg]; exact h2)
          linarith
      rw [hc, h, torusDouble_loop_eq_one_iff]
      exact doubleAngle_eq_zero_iff.1 h0
  · -- the loop runs along an axis at the crossing
    intro ζ hζ
    obtain ⟨e, e', h1, h0, hK, him, h1', h0', hK', him'⟩ := exists_charts_torusDouble
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    have hopen : IsOpenMap (Circle.exp : ℝ → Circle) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    rw [hc, torusDouble_loop_eq_one_iff] at hζ
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hζ
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · -- the parameter `1`
      have hexp : Circle.exp θ = Circle.exp 0 :=
        Circle.exp_eq_exp.2 ⟨k, by rw [← hn]; push_cast; ring⟩
      have hc1 : c (Circle.exp θ) = (1, 1) := by
        rw [hc, torusDouble_loop_eq_one_iff]
        exact hζ
      rw [hc1]
      refine ⟨e, h1, h0, hK, ?_⟩
      rw [hexp]
      have hnhds : Circle.exp '' Ioo (-1 : ℝ) 1 ∈ 𝓝 (Circle.exp 0) :=
        hopen.image_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hnhds] with ξ hξ
      obtain ⟨t, ht, rfl⟩ := hξ
      refine ⟨?_, fun h => ?_⟩
      · rw [hc, him, doubleAngle_of_abs_le_one (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
        simp
      · rw [hc, torusDouble_loop_eq_one_iff,
          Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])] at h
        rw [h]
    · -- the parameter `-1`
      have hexp : Circle.exp θ = Circle.exp π :=
        Circle.exp_eq_exp.2 ⟨k, by rw [← hn]; push_cast; ring⟩
      have hc1 : c (Circle.exp θ) = (1, 1) := by
        rw [hc, torusDouble_loop_eq_one_iff]
        exact hζ
      rw [hc1]
      refine ⟨e', h1', h0', hK', ?_⟩
      rw [hexp]
      have hnhds : Circle.exp '' Ioo (π - 1) (π + 1) ∈ 𝓝 (Circle.exp π) :=
        hopen.image_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hnhds] with ξ hξ
      obtain ⟨s, hs, rfl⟩ := hξ
      have ht : |s - π| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' := abs_le.1 ht
      have e1 : Circle.exp (2 * s) = Circle.exp (2 * (s - π)) :=
        Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
      have e2 : doubleAngle s = -(2 * (s - π)) := by
        have h := doubleAngle_add_pi (s - π)
        rw [sub_add_cancel] at h
        rw [h, doubleAngle_of_abs_le_one ht]
      refine ⟨?_, fun h => ?_⟩
      · rw [hc, him', e1, e2]
        change ((Circle.exp (2 * (s - π)) : ℂ).arg + (Circle.exp (-(2 * (s - π))) : ℂ).arg) / 2 = 0
        rw [Circle.arg_exp (by linarith) (by linarith), Circle.arg_exp (by linarith) (by linarith)]
        ring
      · rw [hc, torusDouble_loop_eq_one_iff, ← neg_eq_zero, ← Real.sin_sub_pi,
          Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith), sub_eq_zero] at h
        rw [h]

end MarkedSurface
