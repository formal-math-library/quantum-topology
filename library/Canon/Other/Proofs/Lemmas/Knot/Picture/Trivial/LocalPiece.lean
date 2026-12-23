import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SublevelInterval
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital

/-!
# The piece of a moving strand over a small disc

Let a strand move in space, and let its projection, at one time, either have a velocity at one
of its points or stand there with a non-zero acceleration while the height moves. Then over every
small disc centred at that point the strand at every nearby time is one arc that crosses the rim
transversally and either projects injectively or is monotone in height.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- A function with a double zero is, times its derivative, of third order with positive leading
coefficient when its second derivative is not zero. -/
private lemma tendsto_mul_deriv_div_cube {f f' : ℝ → ℝ} {v : ℝ}
    (hf : ∀ᶠ s in 𝓝 0, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' v 0) (h : f 0 = 0)
    (h' : f' 0 = 0) : Tendsto (fun s => f s * f' s / s ^ 3) (𝓝[≠] 0) (𝓝 (v / 2 * v)) := by
  have hq : Tendsto (fun s => f' s / s) (𝓝[≠] 0) (𝓝 v) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hf').congr fun s => ?_
    rw [slope_def_field, h', sub_zero, sub_zero]
  have hp : Tendsto (fun s => f s / s ^ 2) (𝓝[≠] 0) (𝓝 (v / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := f') (g' := fun s => 2 * s)
      (hf.filter_mono nhdsWithin_le_nhds) (Eventually.of_forall fun s => ?_) ?_ ?_ ?_ ?_
    · simpa using hasDerivAt_pow 2 s
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_ne_zero two_ne_zero hs
    · exact tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa [h] using hf.self_of_nhds.continuousAt.tendsto)
    · exact tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (continuous_pow 2) 0 0 (by simp))
    · refine (hq.div_const 2).congr fun s => ?_
      rw [div_div, mul_comm s 2]
  refine (hp.mul hq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  field_simp

/-- The squared distance from a point grows away from a regular parameter, and away from one
where the velocity is zero and the acceleration is not. -/
lemma eventually_mul_radialDeriv_pos {γ γ' : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hγ : ∀ᶠ s in 𝓝 0, HasDerivAt γ (γ' s) s) (hγ' : HasDerivAt γ' v 0) (h₀ : γ 0 = 0)
    (h : γ' 0 ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ s in 𝓝[≠] 0, 0 < s * ((γ s).1 * (γ' s).1 + (γ s).2 * (γ' s).2) := by
  have hd₁ : ∀ᶠ s in 𝓝 0, HasDerivAt (fun s => (γ s).1) (γ' s).1 s := hγ.mono fun s h =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hd₂ : ∀ᶠ s in 𝓝 0, HasDerivAt (fun s => (γ s).2) (γ' s).2 s := hγ.mono fun s h =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hd₁' : HasDerivAt (fun s => (γ' s).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hd₂' : HasDerivAt (fun s => (γ' s).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hsq : ∀ {a b : ℝ}, (a, b) ≠ 0 → 0 < a * a + b * b := fun {a b} hab => by
    rcases lt_or_eq_of_le (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) with h | h
    · exact h
    · exact absurd (Prod.ext (mul_self_add_mul_self_eq_zero.1 h.symm).1
        (mul_self_add_mul_self_eq_zero.1 h.symm).2) hab
  by_cases hv : γ' 0 = 0
  · have hlim := (tendsto_mul_deriv_div_cube hd₁ hd₁' (by simp [h₀]) (by simp [hv])).add
      (tendsto_mul_deriv_div_cube hd₂ hd₂' (by simp [h₀]) (by simp [hv]))
    have hpos : 0 < v.1 / 2 * v.1 + v.2 / 2 * v.2 := by
      have := hsq (a := v.1) (b := v.2) (h.resolve_left (fun h => h hv))
      linarith
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with s hs hs0
    rw [← add_div] at hs
    have h2 : 0 < s ^ 4 := by
      have : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs0))
      nlinarith
    calc 0 < ((γ s).1 * (γ' s).1 + (γ s).2 * (γ' s).2) / s ^ 3 * s ^ 4 := mul_pos hs h2
      _ = _ := by field_simp
  · have hF : HasDerivAt (fun s => (γ s).1 * (γ' s).1 + (γ s).2 * (γ' s).2)
        ((γ' 0).1 * (γ' 0).1 + (γ' 0).2 * (γ' 0).2) 0 := by
      have := (hd₁.self_of_nhds.mul hd₁').add (hd₂.self_of_nhds.mul hd₂')
      simp only [h₀, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at this
      exact this
    have hlim := hasDerivAt_iff_tendsto_slope.1 hF
    filter_upwards [hlim.eventually (lt_mem_nhds (hsq (a := (γ' 0).1) (b := (γ' 0).2) hv)),
      self_mem_nhdsWithin] with s hs hs0
    simp only [slope_def_field, h₀, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
      sub_zero] at hs
    calc 0 < ((γ s).1 * (γ' s).1 + (γ s).2 * (γ' s).2) / s * (s * s) :=
          mul_pos hs (mul_self_pos.2 hs0)
      _ = _ := by field_simp

variable {w : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ → ℝ} {t : ℝ}

/-- The projection, or else the height, has a velocity in the whole of a small neighbourhood, so
that one of the two is injective and without stationary points on short stretches. -/
lemma eventually_injOn_or_strictMonoOn (hw : ContDiffAt ℝ 2 w (t, 0))
    (hz : ContDiffAt ℝ 2 z (t, 0)) (h : partialParam w (t, 0) ≠ 0 ∨ partialParam z (t, 0) ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t,
      (InjOn (fun s => w (τ, s)) (Icc (-η) η) ∧
          ∀ s ∈ Icc (-η) η, partialParam w (τ, s) ≠ 0) ∨
        (StrictMonoOn (fun s => z (τ, s)) (Icc (-η) η) ∨
          StrictAntiOn (fun s => z (τ, s)) (Icc (-η) η)) ∧
          ∀ s ∈ Icc (-η) η, partialParam z (τ, s) ≠ 0 := by
  have key : ∀ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 f (t, 0) → 0 < partialParam f (t, 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t, StrictMonoOn (fun s => f (τ, s)) (Icc (-η) η) ∧
        ∀ s ∈ Icc (-η) η, 0 < partialParam f (τ, s) := by
    intro f hf hpos
    have hc : ContinuousAt (partialParam f) (t, 0) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
    have hev := (hc.eventually (lt_mem_nhds hpos)).and
      ((hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
    filter_upwards [hU] with τ hτ
    have hmem : ∀ s ∈ Icc (-η) η, 0 < partialParam f (τ, s) ∧ DifferentiableAt ℝ f (τ, s) :=
      fun s hs => hUV (mk_mem_prod hτ (hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hs.1, hη.2], by linarith [hs.2, hη.2]⟩)))
    have hd : ∀ s ∈ Icc (-η) η, HasDerivAt (fun s => f (τ, s)) (partialParam f (τ, s)) s :=
      fun s hs => (hmem s hs).2.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s))
    exact ⟨strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => (hmem s (interior_subset hs)).1, fun s hs => (hmem s hs).1⟩
  have hlin : ∀ (ℓ : ℝ × ℝ →L[ℝ] ℝ) (q : ℝ × ℝ), DifferentiableAt ℝ w q →
      partialParam (fun q => ℓ (w q)) q = ℓ (partialParam w q) := fun ℓ q hq => by
    have := (ℓ.hasFDerivAt.comp q hq.hasFDerivAt).fderiv
    exact (congrArg (fun g : ℝ × ℝ →L[ℝ] ℝ => g (0, 1)) this)
  have hdiff : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), DifferentiableAt ℝ w q :=
    (hw.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
  rcases h with h | h
  · set a := partialParam w (t, 0)
    let ℓ : ℝ × ℝ →L[ℝ] ℝ := a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hℓ : 0 < ℓ a := by
      rcases lt_or_eq_of_le (add_nonneg (mul_self_nonneg a.1) (mul_self_nonneg a.2)) with h' | h'
      · simpa [ℓ] using h'
      · exact absurd (Prod.ext (mul_self_add_mul_self_eq_zero.1 h'.symm).1
          (mul_self_add_mul_self_eq_zero.1 h'.symm).2) h
    filter_upwards [key (fun q => ℓ (w q)) (ℓ.contDiff.contDiffAt.comp _ hw)
      (by rw [hlin ℓ _ hdiff.self_of_nhds]; exact hℓ), Ioo_mem_nhdsGT hδ] with η hη hηδ
    filter_upwards [hη, hA] with τ hτ hτA
    refine .inl ⟨fun s hs u hu hsu => hτ.1.injOn hs hu (congrArg ℓ hsu), fun s hs h0 => ?_⟩
    have := hτ.2 s hs
    rw [hlin ℓ _ (hAB (mk_mem_prod hτA (hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1, hηδ.2], by linarith [hs.2, hηδ.2]⟩)))), h0, map_zero] at this
    exact this.ne rfl
  · rcases h.lt_or_gt with h | h
    · have hneg : 0 < partialParam (fun q => -z q) (t, 0) := by
        rw [partialParam, fderiv_fun_neg]
        exact neg_pos.2 h
      filter_upwards [key _ hz.neg hneg] with η hη
      filter_upwards [hη] with τ hτ
      refine .inr ⟨.inr fun s hs u hu hsu => neg_lt_neg_iff.1 (hτ.1 hs hu hsu), fun s hs h0 => ?_⟩
      have := hτ.2 s hs
      rw [partialParam] at h0
      rw [partialParam, fderiv_fun_neg] at this
      simp [h0] at this
    · filter_upwards [key z hz h] with η hη
      filter_upwards [hη] with τ hτ using .inr ⟨.inl hτ.1, fun s hs => (hτ.2 s hs).ne'⟩

/-- Near a time at which the projected strand passes the centre, with a velocity or with an
acceleration, it meets every small disc in one arc crossing the rim transversally. -/
theorem eventually_exists_arc (hw : ContDiffAt ℝ 2 w (t, 0))
    (h : partialParam w (t, 0) ≠ 0 ∨ partialParam (partialParam w) (t, 0) ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t, ∃ S₁ S₂,
      -η < S₁ ∧ S₁ < S₂ ∧ S₂ < η ∧
      {s ∈ Icc (-η) η | ((w (τ, s)).1 - (w (t, 0)).1) ^ 2 + ((w (τ, s)).2 - (w (t, 0)).2) ^ 2 ≤
          r ^ 2} = Icc S₁ S₂ ∧
      (∀ s ∈ ({S₁, S₂} : Set ℝ),
        ((w (τ, s)).1 - (w (t, 0)).1) ^ 2 + ((w (τ, s)).2 - (w (t, 0)).2) ^ 2 = r ^ 2 ∧
          ((w (τ, s)).1 - (w (t, 0)).1) * (partialParam w (τ, s)).1 +
            ((w (τ, s)).2 - (w (t, 0)).2) * (partialParam w (τ, s)).2 ≠ 0) ∧
      ∀ s ∈ Ioo S₁ S₂,
        ((w (τ, s)).1 - (w (t, 0)).1) ^ 2 + ((w (τ, s)).2 - (w (t, 0)).2) ^ 2 < r ^ 2 := by
  set x := w (t, 0)
  have hline : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {τ s : ℝ},
      DifferentiableAt ℝ f (τ, s) → HasDerivAt (fun u => f (τ, u)) (partialParam f (τ, s)) s :=
    fun hf => hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hpw : ContDiffAt ℝ 1 (partialParam w) (t, 0) :=
    (hw.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), DifferentiableAt ℝ w q ∧ ContinuousAt (partialParam w) q :=
    ((hw.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)).and
      ((hpw.eventually (by simp)).mono fun q hq => hq.continuousAt)
  have hline₀ : Tendsto (fun s : ℝ => (t, s)) (𝓝 0) (𝓝 (t, 0)) :=
    (Continuous.tendsto' (by fun_prop) 0 (t, 0) rfl)
  have hsign : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < s * (((w (t, s)).1 - x.1) * (partialParam w (t, s)).1 +
      ((w (t, s)).2 - x.2) * (partialParam w (t, s)).2) := by
    refine eventually_mul_radialDeriv_pos (γ := fun s => w (t, s) - x)
      (γ' := fun s => partialParam w (t, s)) ((hline₀.eventually hev).mono fun s hs => ?_)
      (hline (hpw.differentiableAt (by norm_num))) (sub_self x) h
    exact (hline hs.1).sub_const x
  rw [eventually_nhdsWithin_iff] at hsign
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hsign hV)
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  have hmem : ∀ s ∈ Icc (-η) η, (s ∈ ({0} : Set ℝ)ᶜ →
      0 < s * (((w (t, s)).1 - x.1) * (partialParam w (t, s)).1 +
        ((w (t, s)).2 - x.2) * (partialParam w (t, s)).2)) ∧ s ∈ V := fun s hs => hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hs.1, hη.2], by linarith [hs.2, hη.2]⟩)
  set g : ℝ → ℝ → ℝ := fun τ s => ((w (τ, s)).1 - x.1) ^ 2 + ((w (τ, s)).2 - x.2) ^ 2 with hg
  set dg : ℝ → ℝ → ℝ := fun τ s => 2 * (((w (τ, s)).1 - x.1) * (partialParam w (τ, s)).1 +
    ((w (τ, s)).2 - x.2) * (partialParam w (τ, s)).2) with hdg
  have hd : ∀ τ ∈ U, ∀ s ∈ Icc (-η) η, HasDerivAt (g τ) (dg τ s) s := fun τ hτ s hs => by
    have hw' := hline (hUV (mk_mem_prod hτ (hmem s hs).2)).1
    have h₁ := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw').sub_const
      x.1).pow 2
    have h₂ := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw').sub_const
      x.2).pow 2
    exact (h₁.add h₂).congr_deriv (by simp [hdg]; ring)
  have hpos : ∀ s ∈ Icc (-η) η, s ≠ 0 → 0 < g t s := fun s hs hs0 => by
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg ((w (t, s)).1 - x.1))
      (sq_nonneg ((w (t, s)).2 - x.2))) with h' | h'
    · exact h'
    · obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h'.symm
      have := (hmem s hs).1 hs0
      simp [pow_eq_zero_iff two_ne_zero |>.1 e₁, pow_eq_zero_iff two_ne_zero |>.1 e₂] at this
  have hl := hpos (-η) ⟨le_rfl, by linarith [hη.1]⟩ (by linarith [hη.1])
  have hr := hpos η ⟨by linarith [hη.1], le_rfl⟩ hη.1.ne'
  have hsmall : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_pow 2) 0 0 (by simp))
  filter_upwards [hsmall.eventually (gt_mem_nhds hl), hsmall.eventually (gt_mem_nhds hr),
    self_mem_nhdsWithin] with r hrl hrr hr0
  have hcont : ∀ s ∈ Icc (-η) η, ContinuousAt (fun p : ℝ × ℝ => w p) (t, s) ∧
      ContinuousAt (partialParam w) (t, s) := fun s hs =>
    have h' := hUV (mk_mem_prod (mem_of_mem_nhds hU) (hmem s hs).2)
    ⟨h'.1.continuousAt, h'.2⟩
  have hev' := eventually_sublevel_eq_Icc (X := ℝ) (t := t) (η := η) (c := r ^ 2) (g := g)
    (dg := dg)
    (fun s hs => by have := (hcont s hs).1; simp only [hg]; fun_prop)
    (fun s hs => by
      have := (hcont s hs).1; have := (hcont s hs).2; simp only [hdg]; fun_prop)
    (eventually_of_mem hU hd) hη.1
    (fun s hs hs0 => by
      have := (hmem s hs).1 hs0
      simp only [hdg]
      linarith)
    (by simpa [hg, x] using pow_pos hr0 2) hrl hrr
  refine hev'.mono fun τ hτ => ?_
  obtain ⟨S₁, S₂, h₁, h₂, h₃, e₁, e₂, d₁, d₂, hset, hlt⟩ := hτ
  refine ⟨S₁, S₂, h₁, h₂, h₃, hset, ?_, hlt⟩
  rintro s (rfl | rfl)
  · exact ⟨e₁, fun e => d₁.ne (show dg τ s = 0 by simp [hdg, e])⟩
  · exact ⟨e₂, fun e => d₂.ne' (show dg τ s = 0 by simp [hdg, e])⟩

end Canon
