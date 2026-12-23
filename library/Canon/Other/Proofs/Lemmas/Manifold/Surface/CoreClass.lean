import Canon.Other.Proofs.Lemmas.Manifold.BandLifts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Topology.LoopTurnClass
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# The class of a core that does not separate

A curve crossing a non-separating core once has a circle map that turns along the core, so the
core is not homologically trivial, on the surface or on any part of it holding the band.

## Main results

* `Canon.IsAnnularBand.loopCycleClass_coreLoop_ne_zero`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

/-- A real function with exponential a loop in the circle that meets `exp π` only at the translates
of one parameter, and there changes side, is not periodic. -/
private theorem apply_add_one_ne {l : C(ℝ, ℝ)} {t₀ : ℝ}
    (honly : ∀ t, Circle.exp (l t) = Circle.exp π → ∃ n : ℤ, t = t₀ + n)
    (hside : ∀ ε > 0, ∃ t ∈ Ioo t₀ (t₀ + ε), ∃ u ∈ Ioo (t₀ - ε) t₀,
      (l t - l t₀) * (l u - l t₀) < 0)
    (h0 : Circle.exp (l t₀) = Circle.exp π) : ¬ Periodic l 1 := fun hper => by
  obtain ⟨t, ht, u, hu, hneg⟩ := hside (1 / 4) (by norm_num)
  obtain ⟨z, hz, hlz⟩ : ∃ z ∈ uIcc t (u + 1), l z = l t₀ := by
    have hmem : l t₀ ∈ uIcc (l t) (l (u + 1)) := by
      rw [hper u, mem_uIcc]
      rcases mul_neg_iff.1 hneg with h | h
      · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    exact intermediate_value_uIcc l.continuous.continuousOn hmem
  obtain ⟨n, hn⟩ := honly z (by rw [hlz, h0])
  rw [uIcc_of_le (by linarith [ht.2, hu.1])] at hz
  have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [hz.1, ht.1])
  have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hz.2, hu.2])
  omega

/-- Near a zero with non-zero derivative a function takes both signs on the two sides. -/
private theorem eventually_mul_neg {s : ℝ → ℝ} {t₀ D : ℝ} (hs : HasDerivAt s D t₀) (hD : D ≠ 0)
    (h0 : s t₀ = 0) : ∀ᶠ t in 𝓝[≠] t₀, 0 < s t * D * (t - t₀) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hs).mul_const D
  have hpos : (0 : ℝ) < D * D := mul_self_pos.2 hD
  filter_upwards [h.eventually_const_lt hpos, self_mem_nhdsWithin] with t ht hne
  rw [slope_def_field, h0, sub_zero, div_mul_eq_mul_div, div_pos_iff] at ht
  have hne' : t - t₀ ≠ 0 := sub_ne_zero.2 hne
  rcases ht with h | h <;> nlinarith [h.1, h.2]

variable {S : ClosedOrientedManifold 2} {e : ℝ × ℝ → S.carrier}
  {P : Set S.carrier}

/-- The core of a band that does not separate a closed surface has a non-zero class in
the first homology of the complement of any set off the band. -/
theorem IsAnnularBand.loopCycleClass_coreLoop_ne_zero (he : IsAnnularBand (𝓡 2) e)
    (hP : Disjoint (range e) P) (hsep : IsPreconnected (Band.core e)ᶜ) :
    loopCycleClass (Band.coreLoop he hP) ≠ 0 := by
  set a : SimpleClosedCurve (𝓡 2) S.carrier := he.parallel 0 with ha
  obtain ⟨d, -, had, hone⟩ := exists_dual S.orientation isOpen_univ (subset_univ a.range)
    (by rw [← compl_eq_univ_sdiff]; exact hsep)
  obtain ⟨f, hf, hcore, -⟩ := d.exists_band_subset S.orientation isOpen_univ (subset_univ _)
  -- the dual map of the crossing curve along the core
  have hq : Continuous (dualMap f) := continuous_induced_rng.2 hf.contMDiff_dualMap.continuous
  let c : C(ℝ, Circle) := ⟨fun t => dualMap f (a t), hq.comp a.contMDiff_toFun.continuous⟩
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  obtain ⟨⟨t₀, ht₀⟩, u₀, hu₀⟩ : p ∈ a.range ∩ d.range := hp ▸ mem_singleton p
  have honly : ∀ t, c t = Circle.exp π → ∃ n : ℤ, t = t₀ + n := fun t ht => by
    obtain ⟨u, hu⟩ := hf.dualMap_eq_exp_pi_iff.1 ht
    have : a t ∈ a.range ∩ d.range := ⟨mem_range_self t, u, (hcore u).symm.trans hu⟩
    rw [hp, mem_singleton_iff] at this
    exact a.injective_mod _ _ (ht₀.trans this.symm)
  obtain ⟨w, V, hV, htV, hw, hwt, heq⟩ := hf.exists_lift a.contMDiff_toFun (t := t₀) (q := (u₀, 0))
    ((hcore u₀).trans (hu₀.trans ht₀.symm))
  have hwd : DifferentiableAt ℝ w t₀ := (hw.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)
  have hspan : ∀ x y : EuclideanSpace ℝ (Fin 2), Submodule.span ℝ {x, y} = ⊤ →
      LinearIndependent ℝ ![x, y] := fun x y h => by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [show range ![x, y] = {x, y} by ext; simp [eq_comm, or_comm]]
    exact h.ge
  have hli := hspan (curveVelocity (𝓡 2) a.toFun t₀) (d.velocity u₀)
    (had t₀ u₀ (ht₀.trans hu₀.symm))
  have hD : (deriv w t₀).2 ≠ 0 := (hf.linearIndependent_velocity_iff hcore hwd hwt
    (eventuallyEq_of_mem (hV.mem_nhds htV) heq)).1 hli
  have hs : HasDerivAt (fun t => (w t).2) (deriv w t₀).2 t₀ :=
    (hasFDerivAt_snd (p := w t₀)).comp_hasDerivAt t₀ hwd.hasDerivAt
  have hc0 : c t₀ = Circle.exp π := hf.dualMap_eq_exp_pi_iff.2
    ⟨u₀, (hcore u₀).trans (hu₀.trans ht₀.symm)⟩
  -- a lift to the line
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c t₀ π
    hc0.symm
  have hl' : ∀ t, Circle.exp (l t) = c t := fun t => congrFun hl t
  -- the lift changes side where the curve crosses
  have hloc : ∀ᶠ t in 𝓝 t₀, l t - l t₀ = 2 * π * Band.step (w t).2 - π := by
    have h1 : ContinuousAt (fun t => l t - l t₀ - (2 * π * Band.step (w t).2 - π)) t₀ :=
      (l.continuous.continuousAt.sub continuousAt_const).sub
        ((continuousAt_const.mul (Band.contDiff_step.continuous.continuousAt.comp
          (continuousAt_snd.comp hwd.continuousAt))).sub continuousAt_const)
    have h0 : l t₀ - l t₀ - (2 * π * Band.step (w t₀).2 - π) = 0 := by
      rw [hwt, Band.step_eq_half_iff.2 rfl]
      ring
    have h2 := h1.abs.tendsto
    simp only [h0, abs_zero] at h2
    filter_upwards [h2.eventually_lt_const Real.two_pi_pos, hV.mem_nhds htV] with t ht htV'
    have hexp : Circle.exp (l t) = Circle.exp (2 * π * Band.step (w t).2) := by
      rw [hl']
      show dualMap f (a t) = _
      rw [show a t = f (w t) from (heq htV').symm, hf.dualMap_apply, Band.phase]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    rw [hl0] at ht ⊢
    have hm' : l t - π - (2 * π * Band.step (w t).2 - π) = m * (2 * π) := by rw [hm]; ring
    rw [hm', abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at ht
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht)
    push_cast at hm
    linarith
  have hside : ∀ ε > 0, ∃ t ∈ Ioo t₀ (t₀ + ε), ∃ u ∈ Ioo (t₀ - ε) t₀,
      (l t - l t₀) * (l u - l t₀) < 0 := fun ε hε => by
    have hev := (hloc.filter_mono nhdsWithin_le_nhds).and
      (eventually_mul_neg hs hD (by rw [hwt]))
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((hev.filter_mono (nhdsWithin_mono t₀ (s := Ioi t₀) fun x hx =>
      ne_of_gt hx)).and (eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hε)))).exists
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := ((hev.filter_mono (nhdsWithin_mono t₀ (s := Iio t₀) fun x hx =>
      ne_of_lt hx)).and (eventually_mem_set.2 (Ioo_mem_nhdsLT (sub_lt_self t₀ hε)))).exists
    refine ⟨t, ht, u, hu, ?_⟩
    have hstep : ∀ s : ℝ, (0 < s → 0 < 2 * π * Band.step s - π) ∧
        (s < 0 → 2 * π * Band.step s - π < 0) := fun s => by
      have hmono : Monotone Band.step := fun x y h =>
        Real.smoothTransition.monotone (by linarith)
      have h0 : Band.step 0 = 1 / 2 := Band.step_eq_half_iff.2 rfl
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : 1 / 2 < Band.step s := ((h0.symm.le).trans (hmono h.le)).lt_of_ne'
          fun h' => h.ne' (Band.step_eq_half_iff.1 h')
        nlinarith [Real.pi_pos]
      · have : Band.step s < 1 / 2 := ((hmono h.le).trans h0.le).lt_of_ne
          fun h' => h.ne (Band.step_eq_half_iff.1 h')
        nlinarith [Real.pi_pos]
    rw [ht1, hu1]
    have h3 : 0 < t - t₀ := sub_pos.2 ht.1
    have h4 : u - t₀ < 0 := sub_neg.2 hu.2
    have h5 : 0 < (w t).2 * (deriv w t₀).2 := (mul_pos_iff_of_pos_right h3).1 ht2
    have h6 : (w u).2 * (deriv w t₀).2 < 0 := by
      by_contra! h'
      nlinarith
    rcases lt_trichotomy (deriv w t₀).2 0 with h | h | h
    · exact mul_neg_of_neg_of_pos ((hstep _).2 (neg_of_mul_pos_left h5 h.le))
        ((hstep _).1 (pos_of_mul_neg_left h6 h.le))
    · exact absurd h hD
    · exact mul_neg_of_pos_of_neg ((hstep _).1 (pos_of_mul_pos_left h5 h.le))
        ((hstep _).2 (neg_of_mul_neg_left h6 h.le))
  have hne : l 1 ≠ l 0 := fun h10 => by
    refine apply_add_one_ne (fun t ht => honly t ((hl' t).symm.trans ht)) hside
      (by rw [hl', hc0]) fun t => ?_
    have hshift : ∀ t, c (t + 1) = c t := fun t => congrArg (dualMap f) (a.periodic t)
    obtain ⟨l', -, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c 0 (l 0)
      (hl' 0)
    have e1 := huniq (l.comp ⟨fun t => t + 1, continuous_id.add continuous_const⟩)
      ⟨by simpa using h10, funext fun t => (hl' _).trans (hshift t)⟩
    exact DFunLike.congr_fun (e1.trans (huniq l ⟨rfl, funext hl'⟩).symm) t
  let F : C(↥Pᶜ, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨(dualMap f (y : S.carrier) : ℂ), Circle.coe_ne_zero _⟩, by fun_prop⟩
  refine loopCycleClass_ne_zero_of_increase F _
    ⟨fun s : I => (l (s : ℝ) : ℂ) * Complex.I, by fun_prop⟩ (fun s => ?_) ?_
  · show Complex.exp ((l (s : ℝ) : ℂ) * Complex.I) = (dualMap f (e (s, 0)) : ℂ)
    rw [← Circle.coe_exp, hl']
    rfl
  · show (l ((1 : I) : ℝ) : ℂ) * Complex.I ≠ (l ((0 : I) : ℝ) : ℂ) * Complex.I
    simpa [Complex.I_ne_zero] using hne

end Canon

end
