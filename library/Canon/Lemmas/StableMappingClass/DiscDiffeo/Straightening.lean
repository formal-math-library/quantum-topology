/-
Straightening a plane flow that is horizontal outside a square.
-/
import Canon.Lemmas.StableMappingClass.DiscDiffeo.ClosedOrbit
import Canon.Lemmas.Analysis.FamilyInverse
import Canon.Lemmas.Analysis.SmoothTransitionSlope

/-!
# Straightening a plane flow that is horizontal outside a square

Let `X` be a smooth field of the plane, equal to `1` outside the square `|re|, |im| < 1` and with a
continuous logarithm, and `Θ` its flow. Every orbit crosses the line `re = -2` exactly once, so
`w ↦ Θ (w.re) (-2 + i w.im)` is a diffeomorphism `ψ` carrying the translations to the flow. After
composition with an explicit diffeomorphism, affine in the travel time and exit height of each
orbit, it becomes a diffeomorphism `Φ` that is the identity outside `|re| < 2, |im| < 1`. If `X`
is the image of the constant field `1` under a diffeomorphism `φ` of that kind, `Φ = φ`. This is
Smale's retraction of the fields to the diffeomorphisms of the disc.

## Main definitions and results

* `StableMappingClass.DiscDiffeo.IsStandardFlow`: the hypotheses on `X` and `Θ`.
* `StableMappingClass.DiscDiffeo.straighten`: the diffeomorphism `Φ`.
* `StableMappingClass.DiscDiffeo.IsStandardFlow.bijective_straighten`,
  `StableMappingClass.DiscDiffeo.IsStandardFlow.straighten_eq_self`,
  `StableMappingClass.DiscDiffeo.IsStandardFlow.straighten_eq_of_push`.
-/

open Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableMappingClass.DiscDiffeo

/-- A field of the plane with a continuous logarithm which is `1` outside the open square of
half-side `1`, and its smooth flow. -/
structure IsStandardFlow (X : ℂ → ℂ) (Θ : ℝ → ℂ → ℂ) : Prop where
  /-- The field has a continuous logarithm. -/
  log : ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, X z = Complex.exp (L z)
  /-- The field is horizontal outside the square. -/
  eq_one : ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → X z = 1
  /-- The flow is smooth. -/
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℂ => Θ p.1 p.2
  /-- The flow starts at the identity. -/
  zero : ∀ z, Θ 0 z = z
  /-- The flow lines are integral curves of the field. -/
  hasDerivAt : ∀ t z, HasDerivAt (fun s => Θ s z) (X (Θ t z)) t
  /-- The flow is a one-parameter group. -/
  add : ∀ s t z, Θ (s + t) z = Θ s (Θ t z)

/-- A map of the plane with a linear coordinate that it preserves and nonzero derivative along
the kernel of that coordinate has injective differential. -/
theorem injective_fderiv_of_preserves {F : ℂ → ℂ} {z u d : ℂ} (π : ℂ →L[ℝ] ℝ)
    (hF : DifferentiableAt ℝ F z) (hπ : ∀ w, π (F w) = π w)
    (hker : ∀ v, π v = 0 → ∃ r : ℝ, v = r • u)
    (hd : HasDerivAt (fun r : ℝ => F (z + r • u)) d 0) (hd0 : d ≠ 0) :
    Injective (fderiv ℝ F z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : fderiv ℝ (fun w => π (F w)) z v = π v := by
    rw [show (fun w => π (F w)) = π from funext hπ, π.fderiv]
  rw [show (fun w => π (F w)) = π ∘ F from rfl, fderiv_comp z π.differentiableAt hF, π.fderiv,
    ContinuousLinearMap.comp_apply, hv, map_zero] at h1
  obtain ⟨r, rfl⟩ := hker v h1.symm
  have h2 : HasDerivAt (fun r : ℝ => F (z + r • u)) (fderiv ℝ F z u) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z) (by simp)
  rw [map_smul, ← hd.unique h2, smul_eq_zero] at hv
  rcases hv with hv | hv
  · rw [hv, zero_smul]
  · exact absurd hv hd0

variable {X : ℂ → ℂ} {Θ : ℝ → ℂ → ℂ}

namespace IsStandardFlow

variable (h : IsStandardFlow X Θ)

include h

/-- The flow undoes itself. -/
theorem neg_apply (t : ℝ) (z : ℂ) : Θ (-t) (Θ t z) = z := by
  rw [← h.add, neg_add_cancel, h.zero]

/-- Flow maps are smooth. -/
theorem contDiff_apply (t : ℝ) : ContDiff ℝ ∞ (Θ t) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The flow carries the field to itself. -/
theorem fderiv_field (t : ℝ) (y : ℂ) : fderiv ℝ (Θ t) y (X y) = X (Θ t y) := by
  have h1 : HasDerivAt (fun u : ℝ => Θ t (Θ u y)) (fderiv ℝ (Θ t) y (X y)) 0 :=
    ((h.contDiff_apply t).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa [h.zero] using h.hasDerivAt 0 y) (h.zero y).symm
  have h2 : HasDerivAt (fun u : ℝ => Θ (u + t) y) (X (Θ t y)) 0 := by
    simpa using (h.hasDerivAt (0 + t) y).comp_add_const 0 t
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => ?_))
  change Θ t (Θ u y) = Θ (u + t) y
  rw [← h.add, add_comm]

/-- An integral curve on an interval follows the flow. -/
theorem apply_eq_of_integralCurve {γ : ℝ → ℂ} {s : ℝ}
    (hγ : ∀ r ∈ uIcc 0 s, HasDerivAt γ (X (γ r)) r) : Θ s (γ 0) = γ s := by
  have hf : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r => Θ (s - r) (γ r)) 0 r := by
    intro r hr
    set D := fderiv ℝ (fun q : ℝ × ℂ => Θ q.1 q.2) (s - r, γ r)
    have hD : HasFDerivAt (fun q : ℝ × ℂ => Θ q.1 q.2) D (s - r, γ r) :=
      (h.contDiff.differentiable (by simp) _).hasFDerivAt
    have h1 : HasDerivAt (fun r => Θ (s - r) (γ r)) (D (-1, X (γ r))) r :=
      hD.comp_hasDerivAt (f := fun r => (s - r, γ r)) r
        (((hasDerivAt_id r).const_sub s).prodMk (hγ r hr))
    have h2 : D (1, 0) = X (Θ (s - r) (γ r)) :=
      (hD.comp_hasDerivAt (f := fun u => (u, γ r)) (s - r)
        ((hasDerivAt_id (s - r)).prodMk (hasDerivAt_const (s - r) (γ r)))).unique
        (h.hasDerivAt (s - r) (γ r))
    have h3 : D (0, X (γ r)) = X (Θ (s - r) (γ r)) := by
      rw [← h.fderiv_field (s - r) (γ r)]
      have := (hD.comp (γ r) ((hasFDerivAt_const (s - r) (γ r)).prodMk
        (hasFDerivAt_id (γ r)))).fderiv
      rw [show (fun q : ℝ × ℂ => Θ q.1 q.2) ∘ Prod.mk (s - r) = Θ (s - r) from rfl] at this
      rw [this]
      simp
    have h4 : D (-1, X (γ r)) = 0 := by
      rw [show ((-1 : ℝ), X (γ r)) = (0, X (γ r)) - (1, 0) by simp, map_sub, h2, h3, sub_self]
    rwa [h4] at h1
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => Θ (s - r) (γ r)) (f' := fun _ => (0 : ℂ)) (s := uIcc 0 s) (C := 0)
    (fun r hr => (hf r hr).hasDerivWithinAt) (fun _ _ => by simp) (convex_uIcc 0 s)
    left_mem_uIcc right_mem_uIcc
  simp only [sub_self, h.zero, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this.symm

/-- Orbits are straight in the region where the field is horizontal. -/
theorem apply_eq_add {z : ℂ} {s : ℝ}
    (hz : ∀ r ∈ uIcc 0 s, 1 ≤ |z.re + r| ∨ 1 ≤ |z.im|) : Θ s z = z + s := by
  have := h.apply_eq_of_integralCurve (γ := fun r : ℝ => z + r) (s := s) fun r hr => by
    rw [h.eq_one (z + r) (by simpa using hz r hr)]
    exact (Complex.ofRealCLM.hasDerivAt).const_add z
  simpa using this

/-- Orbits are straight above and below the square. -/
theorem apply_eq_add_of_im {z : ℂ} (hz : 1 ≤ |z.im|) (s : ℝ) : Θ s z = z + s :=
  h.apply_eq_add fun _ _ => Or.inr hz

/-- Left of the square orbits come straight from the left. -/
theorem apply_eq_add_of_left {z : ℂ} {s : ℝ} (hz : z.re ≤ -1) (hs : z.re + s ≤ -1) :
    Θ s z = z + s := h.apply_eq_add fun r hr => Or.inl <| by
  rcases mem_uIcc.1 hr with hr | hr <;>
  · rw [abs_of_nonpos (by linarith [hr.1, hr.2])]; linarith [hr.1, hr.2]

/-- Right of the square orbits go straight to the right. -/
theorem apply_eq_add_of_right {z : ℂ} {s : ℝ} (hz : 1 ≤ z.re) (hs : 1 ≤ z.re + s) :
    Θ s z = z + s := h.apply_eq_add fun r hr => Or.inl <| by
  rcases mem_uIcc.1 hr with hr | hr <;>
  · rw [abs_of_nonneg (by linarith [hr.1, hr.2])]; linarith [hr.1, hr.2]

/-- Reflection in the vertical axis and reversal of time preserve the class of flows. -/
theorem reflect : IsStandardFlow (fun z => conj (X (-conj z)))
    (fun s z => -conj (Θ (-s) (-conj z))) where
  log := by
    obtain ⟨L, hL, hX⟩ := h.log
    exact ⟨fun z => conj (L (-conj z)),
      Complex.continuous_conj.comp (hL.comp Complex.continuous_conj.neg),
      fun z => by rw [hX, Complex.exp_conj]⟩
  eq_one z hz := by rw [h.eq_one _ (by simpa using hz), map_one]
  contDiff := (Complex.conjCLE.contDiff.comp (h.contDiff.comp
    ((contDiff_fst.neg).prodMk (Complex.conjCLE.contDiff.comp contDiff_snd).neg))).neg
  zero z := by simp [h.zero]
  hasDerivAt t z := by
    have h1 : HasDerivAt (fun s => Θ (-s) (-conj z)) (-X (Θ (-t) (-conj z))) t := by
      simpa [Function.comp_def] using (h.hasDerivAt (-t) (-conj z)).scomp t (hasDerivAt_neg t)
    have h2 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h1).neg
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_neg, neg_neg,
      Function.comp_def] at h2
    exact (h2.congr_of_eventuallyEq (.of_forall fun _ => by simp)).congr_deriv (by simp)
  add s t z := by simp only [map_neg, Complex.conj_conj, neg_neg, ← h.add, neg_add]

/-- An orbit that is right of `re = -1` stays there. -/
theorem neg_one_le_re_apply {z : ℂ} (hz : -1 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    -1 ≤ (Θ t z).re := by
  by_contra hc
  have h1 := h.apply_eq_add_of_left (z := Θ t z) (s := -t) (le_of_not_ge hc) (by linarith)
  rw [h.neg_apply] at h1
  have := congrArg Complex.re h1
  simp at this
  linarith

/-- Every orbit leaves the square to the right. -/
theorem exists_one_lt_re (z : ℂ) : ∃ t, 1 < (Θ t z).re := by
  by_cases him : 1 ≤ |z.im|
  · exact ⟨2 - z.re, by rw [h.apply_eq_add_of_im him]; simp⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, -1 ≤ (Θ t₀ z).re := by
    by_cases hz : -1 ≤ z.re
    · exact ⟨0, by rw [h.zero]; exact hz⟩
    · exact ⟨-1 - z.re, by
        rw [h.apply_eq_add_of_left (le_of_not_ge hz) (by linarith)]; simp⟩
  obtain ⟨L, hL, hX⟩ := h.log
  obtain ⟨t, ht, hout⟩ := exists_time_notMem hX hL (h.contDiff.of_le (by simp)) h.zero h.hasDerivAt
    h.add (K := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) (isCompact_Icc.reProdIm isCompact_Icc) z t₀
  refine hout ⟨⟨?_, hcon t⟩, ?_⟩
  · have := h.neg_one_le_re_apply ht₀ (sub_nonneg.2 ht)
    rwa [← h.add, sub_add_cancel] at this
  · change (Θ t z).im ∈ Icc (-1 : ℝ) 1
    rw [mem_Icc, ← abs_le]
    by_contra hc
    have h1 := h.apply_eq_add_of_im (le_of_not_ge hc) (-t)
    rw [h.neg_apply] at h1
    have h2 := congrArg Complex.im h1
    simp only [Complex.ofReal_neg, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
      add_zero] at h2
    exact him (h2 ▸ le_of_not_ge hc)

/-- Every orbit crosses the line `re = -2`. -/
theorem exists_re_eq_neg_two (z : ℂ) : ∃ t, (Θ t z).re = -2 := by
  obtain ⟨t, ht⟩ := h.reflect.exists_one_lt_re (-conj z)
  simp only [map_neg, Complex.conj_conj, neg_neg, Complex.neg_re, Complex.conj_re] at ht
  refine ⟨-2 - (Θ (-t) z).re + -t, ?_⟩
  rw [h.add, h.apply_eq_add_of_left (by linarith) (by linarith)]
  simp

/-- An orbit crosses the line `re = -2` only once. -/
theorem eq_zero_of_re_eq_neg_two {z : ℂ} (hz : z.re = -2) {t : ℝ} (ht : (Θ t z).re = -2) :
    t = 0 := by
  rcases le_total t 0 with h' | h'
  · rw [h.apply_eq_add_of_left (by linarith) (by linarith)] at ht
    simp at ht
    linarith
  · have h1 := h.apply_eq_add_of_left (z := Θ t z) (s := -t) (by linarith) (by linarith)
    rw [h.neg_apply] at h1
    have := congrArg Complex.re h1
    simp at this
    linarith

end IsStandardFlow

/-- The coordinates in which the flow is the translation: time since the crossing of `re = -2`
and height there. -/
noncomputable def flowChart (Θ : ℝ → ℂ → ℂ) (w : ℂ) : ℂ := Θ w.re (-2 + w.im * Complex.I)

/-- The delay of an orbit at the exit of the box, indexed by the exit height. -/
noncomputable def exitDelay (Θ : ℝ → ℂ → ℂ) (y : ℝ) : ℝ :=
  (invFun (flowChart Θ) (2 + y * Complex.I)).re - 4

/-- The height of entry of an orbit, indexed by the exit height. -/
noncomputable def entryHeight (Θ : ℝ → ℂ → ℂ) (y : ℝ) : ℝ :=
  (invFun (flowChart Θ) (2 + y * Complex.I)).im

/-- The time change that matches the delays at the exit. -/
noncomputable def retime (Θ : ℝ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ((z.re + 2 + exitDelay Θ z.im * Real.smoothTransition ((z.re + 2) / 4) : ℝ) : ℂ) +
    z.im * Complex.I

/-- The change of height that matches the heights at the exit. -/
noncomputable def reheight (Θ : ℝ → ℂ → ℂ) (w : ℂ) : ℂ :=
  (w.re : ℂ) + (((1 - Real.smoothTransition (w.re - 1)) * w.im +
    Real.smoothTransition (w.re - 1) * entryHeight Θ w.im : ℝ) : ℂ) * Complex.I

/-- The diffeomorphism of the box made from a standard flow. -/
noncomputable def straighten (Θ : ℝ → ℂ → ℂ) (z : ℂ) : ℂ :=
  flowChart Θ (reheight Θ (retime Θ z))

namespace IsStandardFlow

variable (h : IsStandardFlow X Θ)

include h

/-- The chart carries translations to the flow. -/
theorem flowChart_add (w : ℂ) (s : ℝ) : flowChart Θ (w + s) = Θ s (flowChart Θ w) := by
  simp [flowChart, ← h.add, add_comm]

/-- The chart is a translation before the square. -/
theorem flowChart_eq_of_re {w : ℂ} (hw : w.re ≤ 1) : flowChart Θ w = w - 2 := by
  rw [flowChart, h.apply_eq_add_of_left (by simp) (by simp; linarith)]
  apply Complex.ext <;> simp
  ring

/-- The chart is a translation above and below the square. -/
theorem flowChart_eq_of_im {w : ℂ} (hw : 1 ≤ |w.im|) : flowChart Θ w = w - 2 := by
  rw [flowChart, h.apply_eq_add_of_im (by simpa using hw)]
  apply Complex.ext <;> simp
  ring

/-- The chart is bijective. -/
theorem bijective_flowChart : Bijective (flowChart Θ) := by
  refine ⟨fun w w' e => ?_, fun z => ?_⟩
  · have e' : Θ (w.re - w'.re) (-2 + w.im * Complex.I) = -2 + w'.im * Complex.I := by
      have := congrArg (Θ (-w'.re)) e
      simp only [flowChart, h.neg_apply] at this
      rw [← h.add] at this
      rw [sub_eq_neg_add]
      exact this
    have ht := h.eq_zero_of_re_eq_neg_two (z := -2 + w.im * Complex.I) (by simp)
      (t := w.re - w'.re) (by rw [e']; simp)
    rw [ht, h.zero] at e'
    exact Complex.ext (sub_eq_zero.1 ht) (by simpa using congrArg Complex.im e')
  · obtain ⟨t, ht⟩ := h.exists_re_eq_neg_two z
    refine ⟨((-t : ℝ) : ℂ) + (Θ t z).im * Complex.I, ?_⟩
    have e : -2 + ((Θ t z).im : ℂ) * Complex.I = Θ t z := Complex.ext (by simp [ht]) (by simp)
    simp only [flowChart, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      Complex.I_im, mul_one, zero_add]
    rw [e, h.neg_apply]

/-- The chart is smooth. -/
theorem contDiff_flowChart : ContDiff ℝ ∞ (flowChart Θ) :=
  h.contDiff.comp (f := fun w : ℂ => (w.re, -2 + (w.im : ℂ) * Complex.I))
    (Complex.reCLM.contDiff.prodMk (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)))

/-- The chart has injective differential. -/
theorem injective_fderiv_flowChart (w : ℂ) : Injective (fderiv ℝ (flowChart Θ) w) := by
  have he : (fun v => Θ (-w.re) (flowChart Θ v)) =ᶠ[𝓝 w] fun v => v - w.re - 2 := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Iio_mem_nhds (lt_add_one w.re))] with v hv
    have h1 := h.flowChart_add (v - w.re) w.re
    rw [sub_add_cancel] at h1
    rw [h1, h.neg_apply, h.flowChart_eq_of_re (by simp; linarith)]
  have h1 := ((h.contDiff_apply (-w.re)).differentiable (by simp) _).hasFDerivAt.comp w
    ((h.contDiff_flowChart.differentiable (by simp) w).hasFDerivAt)
  have h2 : HasFDerivAt (fun v : ℂ => v - (w.re : ℂ) - 2) (ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id w).sub_const _).sub_const _
  have h3 := h1.unique (h2.congr_of_eventuallyEq he)
  intro a b e
  have := congrArg (fderiv ℝ (Θ (-w.re)) (flowChart Θ w)) e
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h3] at this
  exact this

/-- The chart undoes the inverse chart. -/
theorem flowChart_invFun (z : ℂ) : flowChart Θ (invFun (flowChart Θ) z) = z :=
  rightInverse_invFun h.bijective_flowChart.2 z

/-- The inverse chart is smooth. -/
theorem contDiff_invFun : ContDiff ℝ ∞ (invFun (flowChart Θ)) := by
  obtain ⟨g, hg, hgl, -⟩ := ContDiff.exists_family_inverse (P := ℝ)
    (f := fun q : ℝ × ℂ => flowChart Θ q.2) (h.contDiff_flowChart.comp contDiff_snd)
    (fun _ => h.bijective_flowChart) fun _ y => h.injective_fderiv_flowChart y
  have e : invFun (flowChart Θ) = fun z => g (0, z) := funext fun z => by
    conv_rhs => rw [← h.flowChart_invFun z, hgl]
  rw [e]
  exact hg.comp (contDiff_const.prodMk contDiff_id)

/-- The inverse chart is translation invariant behind the square. -/
theorem invFun_add {z : ℂ} {s : ℝ} (hz : 1 ≤ z.re) (hs : 1 ≤ z.re + s) :
    invFun (flowChart Θ) (z + s) = invFun (flowChart Θ) z + s := by
  apply h.bijective_flowChart.1
  rw [h.flowChart_invFun, h.flowChart_add, h.flowChart_invFun, h.apply_eq_add_of_right hz hs]

/-- The inverse chart is a translation above and below the square. -/
theorem invFun_eq_of_im {z : ℂ} (hz : 1 ≤ |z.im|) : invFun (flowChart Θ) z = z + 2 := by
  apply h.bijective_flowChart.1
  rw [h.flowChart_invFun, h.flowChart_eq_of_im (by simpa using hz), add_sub_cancel_right]

/-- An orbit needs more than time `2` from `re = -2` to `re = 2`. -/
theorem neg_two_lt_exitDelay (y : ℝ) : -2 < exitDelay Θ y := by
  set w := invFun (flowChart Θ) (1 + y * Complex.I) with hw
  have h1 : 1 < w.re := by
    by_contra hc
    have e := h.flowChart_invFun (1 + y * Complex.I)
    rw [← hw, h.flowChart_eq_of_re (le_of_not_gt hc)] at e
    have := congrArg Complex.re e
    simp at this
    linarith
  have h2 := h.invFun_add (z := 1 + y * Complex.I) (s := 1) (by simp) (by simp)
  rw [exitDelay, show (2 : ℂ) + y * Complex.I = 1 + y * Complex.I + ((1 : ℝ) : ℂ) by
    push_cast; ring, h2, ← hw]
  simp
  linarith

/-- There is no delay above and below the square. -/
theorem exitDelay_eq_zero {y : ℝ} (hy : 1 ≤ |y|) : exitDelay Θ y = 0 := by
  rw [exitDelay, h.invFun_eq_of_im (by simpa using hy)]
  simp
  norm_num

/-- There is no change of height above and below the square. -/
theorem entryHeight_eq_self {y : ℝ} (hy : 1 ≤ |y|) : entryHeight Θ y = y := by
  rw [entryHeight, h.invFun_eq_of_im (by simpa using hy)]
  simp

/-- The delay is smooth. -/
theorem contDiff_exitDelay : ContDiff ℝ ∞ (exitDelay Θ) :=
  (Complex.reCLM.contDiff.comp (h.contDiff_invFun.comp
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))).sub contDiff_const

/-- The entry height is smooth. -/
theorem contDiff_entryHeight : ContDiff ℝ ∞ (entryHeight Θ) :=
  Complex.imCLM.contDiff.comp (h.contDiff_invFun.comp
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))

/-- The entry height increases with the exit height. -/
theorem deriv_entryHeight_pos (y : ℝ) : 0 < deriv (entryHeight Θ) y := by
  have hne : ∀ y, deriv (entryHeight Θ) y ≠ 0 := by
    intro y h0
    set g := invFun (flowChart Θ)
    set z : ℂ := 2 + y * Complex.I
    have hg := (h.contDiff_invFun.differentiable (by simp) z).hasFDerivAt
    have hline : HasDerivAt (fun y : ℝ => (2 : ℂ) + y * Complex.I) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (2 : ℂ)
    have hI := hg.comp_hasDerivAt y hline
    have him : (fderiv ℝ g z Complex.I).im = 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hI).deriv.symm.trans h0
    have h1 : fderiv ℝ g z 1 = 1 := by
      have hl : HasDerivAt (fun r : ℝ => g (z + r)) (fderiv ℝ g z 1) 0 := by
        refine hg.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      refine hl.unique ?_
      refine ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (g z)).congr_of_eventuallyEq
        ?_
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
      exact h.invFun_add (z := z) (s := r) (by simp [z])
        (by simp [z]; linarith [show -1 < r from hr])
    have hinj : Injective (fderiv ℝ g z) := by
      have hc := (h.contDiff_flowChart.differentiable (by simp) (g z)).hasFDerivAt.comp z hg
      rw [show flowChart Θ ∘ g = id from funext h.flowChart_invFun] at hc
      have := hc.unique (hasFDerivAt_id z)
      intro a b e
      simpa using (DFunLike.congr_fun this a).symm.trans
        ((congrArg (fderiv ℝ (flowChart Θ) (g z)) e).trans (DFunLike.congr_fun this b))
    have e : fderiv ℝ g z Complex.I =
        fderiv ℝ g z ((fderiv ℝ g z Complex.I).re • (1 : ℂ)) := by
      rw [map_smul, h1]
      apply Complex.ext <;> simp [him]
    have := congrArg Complex.im (hinj e)
    simp at this
  have h2 : deriv (entryHeight Θ) 2 = 1 := by
    have : entryHeight Θ =ᶠ[𝓝 (2 : ℝ)] id := by
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with r hr
      exact h.entryHeight_eq_self (by rw [abs_of_pos (by linarith [show 1 < r from hr])]
                                      exact (show 1 < r from hr).le)
    rw [this.deriv_eq, deriv_id]
  by_contra hc
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ y) (mem_univ (2 : ℝ))
    (h.contDiff_entryHeight.continuous_deriv (by simp)).continuousOn continuousOn_const
    (le_of_not_gt hc) (by rw [h2]; norm_num)
  exact hne u hu

/-- The change of time is smooth. -/
theorem contDiff_retime : ContDiff ℝ ∞ (retime Θ) :=
  (Complex.ofRealCLM.contDiff.comp ((Complex.reCLM.contDiff.add contDiff_const).add
    ((h.contDiff_exitDelay.comp Complex.imCLM.contDiff).mul
      (Real.smoothTransition.contDiff.comp
        ((Complex.reCLM.contDiff.add contDiff_const).div_const 4))))).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

/-- The change of height is smooth. -/
theorem contDiff_reheight : ContDiff ℝ ∞ (reheight Θ) :=
  have hs : ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition (w.re - 1) :=
    Real.smoothTransition.contDiff.comp (Complex.reCLM.contDiff.sub contDiff_const)
  (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub hs).mul Complex.imCLM.contDiff).add
      (hs.mul (h.contDiff_entryHeight.comp Complex.imCLM.contDiff)))).mul contDiff_const)

/-- The time change along one height has positive derivative. -/
theorem exists_deriv_time (y x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt
      (fun x => x + 2 + exitDelay Θ y * Real.smoothTransition ((x + 2) / 4)) d x := by
  refine ⟨1 + exitDelay Θ y * (deriv Real.smoothTransition ((x + 2) / 4) * (1 / 4)), ?_, ?_⟩
  · have h0 : 0 ≤ deriv Real.smoothTransition ((x + 2) / 4) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h2 := Real.deriv_smoothTransition_le_two ((x + 2) / 4)
    have hk := h.neg_two_lt_exitDelay y
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]; simp
    · nlinarith
  · have h1 : HasDerivAt (fun x : ℝ => (x + 2) / 4) (1 / 4) x :=
      ((hasDerivAt_id x).add_const 2).div_const 4
    exact ((hasDerivAt_id x).add_const 2).add
      ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
        h1).const_mul _)

/-- The time change is bijective. -/
theorem bijective_retime : Bijective (retime Θ) := by
  set f : ℝ → ℝ → ℝ := fun y x => x + 2 + exitDelay Θ y * Real.smoothTransition ((x + 2) / 4)
  have hmono : ∀ y, StrictMono (f y) := fun y => strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, hd'⟩ := h.exists_deriv_time y x
    rw [hd'.deriv]; exact hd
  refine ⟨fun z z' e => ?_, fun w => ?_⟩
  · have hy : z.im = z'.im := by simpa [retime] using congrArg Complex.im e
    refine Complex.ext ((hmono z.im).injective ?_) hy
    have := congrArg Complex.re e
    simp only [retime, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this
    rw [← hy] at this
    exact this
  · have hc : Continuous (f w.im) := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨d, -, hd'⟩ := h.exists_deriv_time w.im x
      exact hd'.continuousAt
    set k := |exitDelay Θ w.im|
    have hb : ∀ x, |exitDelay Θ w.im * Real.smoothTransition ((x + 2) / 4)| ≤ k := fun x => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show w.re - 2 - k ≤ w.re - 2 + k by linarith [abs_nonneg (exitDelay Θ w.im)]) hc.continuousOn
      (show w.re ∈ Icc (f w.im (w.re - 2 - k)) (f w.im (w.re - 2 + k)) by
        constructor <;> simp only [f] <;>
        linarith [abs_le.1 (hb (w.re - 2 - k)), abs_le.1 (hb (w.re - 2 + k))])
    refine ⟨(x : ℂ) + w.im * Complex.I, Complex.ext ?_ ?_⟩
    · simpa [retime] using hx
    · simp [retime]

/-- The change of height along one vertical line has positive derivative. -/
theorem exists_deriv_height (x y : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt
      (fun y => (1 - Real.smoothTransition (x - 1)) * y +
        Real.smoothTransition (x - 1) * entryHeight Θ y) d y := by
  refine ⟨(1 - Real.smoothTransition (x - 1)) * 1 +
    Real.smoothTransition (x - 1) * deriv (entryHeight Θ) y, ?_, ?_⟩
  · have h0 := Real.smoothTransition.nonneg (x - 1)
    have h1 := Real.smoothTransition.le_one (x - 1)
    have hd := h.deriv_entryHeight_pos y
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]; simp
    · nlinarith
  · exact ((hasDerivAt_id y).const_mul _).add
      (((h.contDiff_entryHeight.differentiable (by simp) y).hasDerivAt).const_mul _)

/-- The change of height is bijective. -/
theorem bijective_reheight : Bijective (reheight Θ) := by
  set f : ℝ → ℝ → ℝ := fun x y => (1 - Real.smoothTransition (x - 1)) * y +
    Real.smoothTransition (x - 1) * entryHeight Θ y
  have hmono : ∀ x, StrictMono (f x) := fun x => strictMono_of_deriv_pos fun y => by
    obtain ⟨d, hd, hd'⟩ := h.exists_deriv_height x y
    rw [hd'.deriv]; exact hd
  refine ⟨fun z z' e => ?_, fun w => ?_⟩
  · have hx : z.re = z'.re := by simpa [reheight] using congrArg Complex.re e
    refine Complex.ext hx ((hmono z.re).injective ?_)
    have := congrArg Complex.im e
    simp only [reheight, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, zero_mul, add_zero, zero_add] at this
    rw [← hx] at this
    exact this
  · have hc : Continuous (f w.re) := continuous_iff_continuousAt.2 fun y => by
      obtain ⟨d, -, hd'⟩ := h.exists_deriv_height w.re y
      exact hd'.continuousAt
    set M := |w.im| + 1
    have hM : (1 : ℝ) ≤ M := by simp [M]
    have hfM : f w.re M = M := by
      simp only [f]; rw [h.entryHeight_eq_self (hM.trans (le_abs_self M))]; ring
    have hfM' : f w.re (-M) = -M := by
      simp only [f]; rw [h.entryHeight_eq_self (by rw [abs_neg]; exact hM.trans (le_abs_self M))]
      ring
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hc.continuousOn
      (show w.im ∈ Icc (f w.re (-M)) (f w.re M) by
        rw [hfM, hfM']
        constructor <;> linarith [le_abs_self w.im, neg_abs_le w.im])
    refine ⟨(w.re : ℂ) + y * Complex.I, Complex.ext ?_ ?_⟩
    · simp [reheight]
    · simpa [reheight] using hy

/-- The straightening is bijective. -/
theorem bijective_straighten : Bijective (straighten Θ) :=
  h.bijective_flowChart.comp (h.bijective_reheight.comp h.bijective_retime)

/-- The straightening has injective differential. -/
theorem injective_fderiv_straighten (z : ℂ) : Injective (fderiv ℝ (straighten Θ) z) := by
  have h1 : ∀ w, Injective (fderiv ℝ (reheight Θ) w) := by
    intro w
    obtain ⟨d, hd, hd'⟩ := h.exists_deriv_height w.re w.im
    refine injective_fderiv_of_preserves Complex.reCLM (u := Complex.I) (d := (d : ℂ) * Complex.I)
      (h.contDiff_reheight.differentiable (by simp) w) (fun v => by simp [reheight])
      (fun v hv => ⟨v.im, Complex.ext (by simpa using hv) (by simp)⟩) ?_
      (by simp [hd.ne', Complex.I_ne_zero])
    have h2 : HasDerivAt (fun r : ℝ => w.im + r) 1 0 := (hasDerivAt_id 0).const_add w.im
    have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd'.comp_of_eq (0 : ℝ) h2 (by simp))).mul_const Complex.I).const_add (w.re : ℂ)
    simpa [reheight, Function.comp_def] using h3
  have h2 : ∀ w, Injective (fderiv ℝ (retime Θ) w) := by
    intro w
    obtain ⟨d, hd, hd'⟩ := h.exists_deriv_time w.im w.re
    refine injective_fderiv_of_preserves Complex.imCLM (u := 1) (d := (d : ℂ))
      (h.contDiff_retime.differentiable (by simp) w) (fun v => by simp [retime])
      (fun v hv => ⟨v.re, Complex.ext (by simp) (by simpa using hv)⟩) ?_
      (by exact_mod_cast hd.ne')
    have h2 : HasDerivAt (fun r : ℝ => w.re + r) 1 0 := (hasDerivAt_id 0).const_add w.re
    have h3 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd'.comp_of_eq (0 : ℝ) h2 (by simp))).add_const ((w.im : ℂ) * Complex.I)
    simpa [retime, Function.comp_def] using h3
  have hr := h.contDiff_retime.differentiable (by simp)
  have hh := h.contDiff_reheight.differentiable (by simp)
  rw [show straighten Θ = flowChart Θ ∘ (reheight Θ ∘ retime Θ) from rfl,
    fderiv_comp z (h.contDiff_flowChart.differentiable (by simp) _) ((hh _).comp z (hr z)),
    fderiv_comp z (hh _) (hr z)]
  exact (h.injective_fderiv_flowChart _).comp ((h1 _).comp (h2 z))

/-- The straightening is the identity outside the box. -/
theorem straighten_eq_self {z : ℂ} (hz : 2 ≤ |z.re| ∨ 1 ≤ |z.im|) : straighten Θ z = z := by
  by_cases him : 1 ≤ |z.im|
  · have e1 : retime Θ z = z + 2 := by
      apply Complex.ext <;> simp [retime, h.exitDelay_eq_zero him]
    have e2 : reheight Θ (z + 2) = z + 2 := by
      apply Complex.ext <;> simp [reheight, h.entryHeight_eq_self him]
      ring
    rw [straighten, e1, e2, h.flowChart_eq_of_im (by simpa using him), add_sub_cancel_right]
  replace hz : 2 ≤ |z.re| := hz.resolve_right him
  rcases le_total z.re 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hz
    have e1 : retime Θ z = z + 2 := by
      apply Complex.ext <;>
        simp [retime, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (show z.re + 2 ≤ 0 by linarith)
            (by norm_num : (0 : ℝ) ≤ 4))]
    have e2 : reheight Θ (z + 2) = z + 2 := by
      apply Complex.ext <;>
        simp [reheight, Real.smoothTransition.zero_of_nonpos (show z.re + 2 - 1 ≤ 0 by linarith)]
    rw [straighten, e1, e2, h.flowChart_eq_of_re (by simp; linarith), add_sub_cancel_right]
  · rw [abs_of_nonneg hpos] at hz
    set g := invFun (flowChart Θ) (2 + z.im * Complex.I) with hg
    have hgz : invFun (flowChart Θ) z = g + ((z.re - 2 : ℝ) : ℂ) := by
      have e := h.invFun_add (z := 2 + z.im * Complex.I) (s := z.re - 2) (by simp)
        (by simp; linarith)
      rw [← hg] at e
      rw [← e]
      congr 1
      apply Complex.ext <;> simp
    have hk := h.neg_two_lt_exitDelay z.im
    have e1 : retime Θ z = ((z.re + 2 + exitDelay Θ z.im : ℝ) : ℂ) + z.im * Complex.I := by
      rw [retime, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have e2 : reheight Θ (retime Θ z) = invFun (flowChart Θ) z := by
      rw [e1, hgz]
      apply Complex.ext
      · simp [reheight, exitDelay, ← hg]
        ring
      · simp [reheight, entryHeight, ← hg,
          Real.smoothTransition.one_of_one_le
            (show 1 ≤ z.re + 2 + exitDelay Θ z.im - 1 by linarith)]
    rw [straighten, e2, h.flowChart_invFun]

/-- If the field is the image of the horizontal field under a diffeomorphism supported in the
square, the straightening is that diffeomorphism. -/
theorem straighten_eq_of_push {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ)
    (hpush : ∀ w, X (φ w) = fderiv ℝ φ w 1)
    (hsupp : ∀ w : ℂ, 1 ≤ |w.re| ∨ 1 ≤ |w.im| → φ w = w) : straighten Θ = φ := by
  have hchart : ∀ w, flowChart Θ w = φ (w - 2) := by
    intro w
    have h0 : φ (-2 + w.im * Complex.I) = -2 + w.im * Complex.I := hsupp _ (Or.inl (by simp))
    have := h.apply_eq_of_integralCurve
      (γ := fun r : ℝ => φ (-2 + w.im * Complex.I + r)) (s := w.re) fun r _ => by
        rw [hpush]
        refine (hφ _).hasFDerivAt.comp_hasDerivAt r ?_
        exact (Complex.ofRealCLM.hasDerivAt).const_add _
    simp only [Complex.ofReal_zero, add_zero, h0] at this
    rw [flowChart, this]
    congr 1
    apply Complex.ext <;> simp
    ring
  have hexit : ∀ y : ℝ, invFun (flowChart Θ) (2 + y * Complex.I) = 4 + y * Complex.I := fun y => by
    apply h.bijective_flowChart.1
    rw [h.flowChart_invFun, hchart, hsupp _ (Or.inl (by norm_num))]
    ring
  funext z
  have e1 : retime Θ z = z + 2 := by
    apply Complex.ext <;> simp [retime, exitDelay, hexit]
  have e2 : reheight Θ (z + 2) = z + 2 := by
    apply Complex.ext <;> simp [reheight, entryHeight, hexit]
    ring
  rw [straighten, e1, e2, hchart, add_sub_cancel_right]

end IsStandardFlow

end StableMappingClass.DiscDiffeo
