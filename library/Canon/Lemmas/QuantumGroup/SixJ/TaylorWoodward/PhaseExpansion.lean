import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SaddleBranch

/-!
# The phase of a nearby shape about its saddle

Uniformly for shapes `b` near `a`,
`phase (saddle + t) - phase (saddle) = - saddleCurvature a t² / 2 + o (t²)` for real `t → 0`.
-/

noncomputable section

open Complex Filter Topology Set

namespace QuantumGroup.SixJAsymptotic

variable {a b : Fin 6 → ℝ} {w : ℂ}

/-- The phase of the marks of a shape, as a function of both arguments. -/
def shapePhase (b : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  Real.pi * I * w - ∑ i, sinPotential (w - markTau b i) -
    ∑ i, sinPotential ((markKappa b i : ℂ) - w)

/-- The derivative of `shapeDeriv`, as a function of both arguments. -/
def shapeDeriv2 (b : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  -∑ i, (Real.pi * cot (Real.pi * (w - markTau b i))) -
    ∑ i, (Real.pi * cot (Real.pi * ((markKappa b i : ℂ) - w)))

theorem shapeDeriv2_saddlePoint (a : Fin 6 → ℝ) :
    shapeDeriv2 a (saddlePoint a) = -saddleCurvature a := by
  rw [shapeDeriv2, saddleCurvature]
  ring

namespace IsShape

theorem hasDerivAt_shapePhase (h : IsShape b) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    HasDerivAt (shapePhase b) (shapeDeriv b w) w :=
  MarkConfig.hasDerivAt_phase (C := h.marks) hw hi

theorem hasDerivAt_shapeDeriv (h : IsShape b) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    HasDerivAt (shapeDeriv b) (shapeDeriv2 b w) w :=
  MarkConfig.hasDerivAt_phaseDeriv (C := h.marks) hw hi

/-- Nearby pairs of a shape and a point lie above the axis in the domain of the marks. -/
theorem eventually_mem_domain (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    ∀ᶠ q : (Fin 6 → ℝ) × ℂ in 𝓝 (a, w),
      (∃ hb : IsShape q.1, q.2 ∈ hb.marks.domain) ∧ 0 < q.2.im := by
  have hτ : ∀ i, ∀ᶠ q : (Fin 6 → ℝ) × ℂ in 𝓝 (a, w), |q.2.re - markTau q.1 i| < 1 := fun i =>
    (show Continuous fun q : (Fin 6 → ℝ) × ℂ => |q.2.re - markTau q.1 i| by
      fin_cases i <;> simp only [markTau] <;> fun_prop).continuousAt.eventually
        (eventually_lt_nhds (by simpa [IsShape.marks] using (hw i).1))
  have hκ : ∀ i, ∀ᶠ q : (Fin 6 → ℝ) × ℂ in 𝓝 (a, w), |markKappa q.1 i - q.2.re| < 1 := fun i =>
    (show Continuous fun q : (Fin 6 → ℝ) × ℂ => |markKappa q.1 i - q.2.re| by
      fin_cases i <;> simp only [markKappa] <;> fun_prop).continuousAt.eventually
        (eventually_lt_nhds (by simpa [IsShape.marks] using (hw i).2))
  filter_upwards [eventually_all.2 hτ, eventually_all.2 hκ,
    continuous_fst.continuousAt.eventually (isOpen_setOf_isShape.mem_nhds h :
      ∀ᶠ b in 𝓝 a, IsShape b),
    (continuous_im.comp continuous_snd).continuousAt.eventually (eventually_gt_nhds hi)]
    with q h1 h2 h3 h4
  exact ⟨⟨h3, fun i => ⟨h1 i, h2 i⟩⟩, h4⟩

theorem continuousAt_shapeDeriv2 (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    ContinuousAt (fun q : (Fin 6 → ℝ) × ℂ => shapeDeriv2 q.1 q.2) (a, w) := by
  have hτ : ∀ i, ContinuousAt
      (fun q : (Fin 6 → ℝ) × ℂ => (Real.pi : ℂ) * cot (Real.pi * (q.2 - markTau q.1 i))) (a, w) :=
    fun i => by
      obtain ⟨hu, hs⟩ := (MarkConfig.offsets_mem hw hi i).1
      have hne : sin (Real.pi * (w - markTau a i)) ≠ 0 :=
        exp_sinLog hu (slitPlane_ne_zero hs) ▸ exp_ne_zero _
      have hc : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) * cot (Real.pi * z)) (w - markTau a i) := by
        simp only [cot_eq_cos_div_sin]
        fun_prop (disch := exact hne)
      exact hc.comp (f := fun q : (Fin 6 → ℝ) × ℂ => q.2 - markTau q.1 i) (x := (a, w))
        (by fin_cases i <;> simp only [markTau] <;> fun_prop)
  have hκ : ∀ i, ContinuousAt (fun q : (Fin 6 → ℝ) × ℂ =>
      (Real.pi : ℂ) * cot (Real.pi * ((markKappa q.1 i : ℂ) - q.2))) (a, w) :=
    fun i => by
      obtain ⟨hu, hs⟩ := (MarkConfig.offsets_mem hw hi i).2
      have hne : sin (Real.pi * ((markKappa a i : ℂ) - w)) ≠ 0 :=
        exp_sinLog hu (slitPlane_ne_zero hs) ▸ exp_ne_zero _
      have hc : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) * cot (Real.pi * z))
          ((markKappa a i : ℂ) - w) := by
        simp only [cot_eq_cos_div_sin]
        fun_prop (disch := exact hne)
      exact hc.comp (f := fun q : (Fin 6 → ℝ) × ℂ => (markKappa q.1 i : ℂ) - q.2) (x := (a, w))
        (by fin_cases i <;> simp only [markKappa] <;> fun_prop)
  exact (tendsto_finsetSum _ fun i _ => hτ i).neg.sub (tendsto_finsetSum _ fun i _ => hκ i)

/-- **The uniform second-order expansion.** -/
theorem exists_phase_sub_le (h : IsShape a) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ b in 𝓝 a, ∀ t : ℝ, |t| ≤ ρ →
      ((∃ hb : IsShape b, saddlePoint b + t ∈ hb.marks.domain) ∧ 0 < (saddlePoint b + t).im) ∧
      ‖shapePhase b (saddlePoint b + t) - shapePhase b (saddlePoint b) +
        saddleCurvature a / 2 * (t : ℂ) ^ 2‖ ≤ ε * t ^ 2 := by
  set β := saddleCurvature a
  have hw := h.saddlePoint_mem_domain
  have hi := h.saddlePoint_spec.im_pos
  have hev := (h.eventually_mem_domain hw hi).and
    (((h.continuousAt_shapeDeriv2 hw hi).add_const β).norm.eventually
      (eventually_le_nhds (b := ε) (by simpa [shapeDeriv2_saddlePoint, β] using hε)))
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨δ / 3, by linarith, ?_⟩
  filter_upwards [hpa, (Metric.tendsto_nhds.1 h.continuousAt_saddlePoint) (δ / 3) (by linarith)]
    with b hb hd t ht
  have hin : ∀ u ∈ uIcc (0 : ℝ) t, ((∃ hb : IsShape b, saddlePoint b + u ∈ hb.marks.domain) ∧
      0 < (saddlePoint b + u).im) ∧ ‖shapeDeriv2 b (saddlePoint b + u) + β‖ ≤ ε := fun u hu => by
    refine hp hb (hball ?_)
    have hu' : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hu
    calc dist (saddlePoint b + (u : ℂ)) (saddlePoint a)
        ≤ dist (saddlePoint b + (u : ℂ)) (saddlePoint b) + dist (saddlePoint b) (saddlePoint a) :=
          dist_triangle _ _ _
      _ < δ := by rw [dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs]; linarith
  refine ⟨(hin t right_mem_uIcc).1, ?_⟩
  obtain ⟨⟨⟨hbs, -⟩, -⟩, -⟩ := hin 0 left_mem_uIcc
  set c := saddlePoint b
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ => c + u) 1 u := fun u => by
    simpa using (ofRealCLM.hasDerivAt (x := u)).const_add c
  set g' := fun u : ℝ => shapeDeriv b (c + u) + β * u
  have hd2 : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt g' (shapeDeriv2 b (c + u) + β) u := fun u hu => by
    obtain ⟨⟨⟨hb', hm⟩, him⟩, -⟩ := hin u hu
    have h1 : HasDerivAt (fun v : ℝ => shapeDeriv b (c + v)) (shapeDeriv2 b (c + u)) u := by
      simpa [Function.comp_def] using (hb'.hasDerivAt_shapeDeriv hm him).scomp u (hline u)
    have h2 : HasDerivAt (fun v : ℝ => β * (v : ℂ)) β u := by
      simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul β
    exact h1.fun_add h2
  have hg'0 : g' 0 = 0 := by simp [g', c, hbs.saddlePoint_spec.deriv_eq]
  have hb1 : ∀ u ∈ uIcc (0 : ℝ) t, ‖g' u‖ ≤ ε * |t| := fun u hu => by
    have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hd2 v hv).hasDerivWithinAt) (fun v hv => (hin v hv).2) left_mem_uIcc hu
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hu) hε.le)
  have hd1 : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => shapePhase b (c + u) + β / 2 * (u : ℂ) ^ 2) (g' u) u := fun u hu => by
    obtain ⟨⟨⟨hb', hm⟩, him⟩, -⟩ := hin u hu
    have h1 : HasDerivAt (fun v : ℝ => shapePhase b (c + v)) (shapeDeriv b (c + u)) u := by
      simpa [Function.comp_def] using (hb'.hasDerivAt_shapePhase hm him).scomp u (hline u)
    have h2 : HasDerivAt (fun v : ℝ => β / 2 * (v : ℂ) ^ 2) (β * u) u :=
      (((ofRealCLM.hasDerivAt (x := u)).fun_pow 2).const_mul (β / 2)).congr_deriv (by simp; ring)
    exact h1.fun_add h2
  have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hd1 v hv).hasDerivWithinAt) hb1 left_mem_uIcc right_mem_uIcc
  rw [sub_zero, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at this
  refine le_of_eq_of_le (congrArg norm ?_) this
  simp
  ring

end IsShape

end QuantumGroup.SixJAsymptotic
