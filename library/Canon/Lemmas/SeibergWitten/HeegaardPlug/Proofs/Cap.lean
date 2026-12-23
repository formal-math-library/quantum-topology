/-
The part of a three-manifold below the saddles of a height.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Clock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Height

/-!
# The part below the saddles

The points which come from the source of a flow are a space in which the lines are rays. A height
increases along them. After a radial change of the coordinates it is the square of the norm, up to a
constant, so the part below the saddles is a ball.

## Main result

* `SeibergWitten.HeegaardPlug.IsHeight.exists_cap`
-/

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A function which increases along the rays** is the square of the norm after a radial change of
the coordinates. -/
private theorem exists_radial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {h : V → ℝ} {C : ℝ} (hC : 0 < C) (hh : ContDiff ℝ ∞ h)
    (h0 : h =ᶠ[𝓝 0] fun y => ‖y‖ ^ 2)
    (hpos : ∀ y ≠ 0, 0 < deriv (fun t : ℝ => h (Real.exp t • y)) 0)
    (htop : ∀ y ≠ 0, ∀ c < C, ∃ t : ℝ, c ≤ h (Real.exp t • y)) :
    ∃ G : OpenPartialHomeomorph V V, IsSmoothChart 𝓘(ℝ, V) 𝓘(ℝ, V) G ∧ G.source = {y | h y < C} ∧
      G.target = ball 0 √C ∧ ∀ y, ‖G y‖ ^ 2 = h y ∧ ∃ t : ℝ, G y = Real.exp t • y := by
  -- the function along the rays
  have hd (y : V) (t : ℝ) : HasDerivAt (fun t : ℝ => h (Real.exp t • y))
      (fderiv ℝ h (Real.exp t • y) (Real.exp t • y)) t :=
    (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_exp t).smul_const y)
  replace hpos (y : V) (hy : y ≠ 0) : 0 < fderiv ℝ h y y := by
    simpa [(hd y 0).deriv] using hpos y hy
  have hm {y : V} (hy : y ≠ 0) : StrictMono fun t : ℝ => h (Real.exp t • y) :=
    strictMono_of_hasDerivAt_pos (hd y) fun t => hpos _ (smul_ne_zero (Real.exp_pos t).ne' hy)
  have h00 : h 0 = 0 := by simpa using h0.self_of_nhds
  have hb (y : V) : Tendsto (fun t : ℝ => h (Real.exp t • y)) atBot (𝓝 0) := by
    have h1 := (hh.continuous.tendsto _).comp (Real.tendsto_exp_atBot.smul_const y)
    rwa [zero_smul, h00] at h1
  have hp {y : V} (hy : y ≠ 0) : 0 < h y := by
    have h1 := (hm hy).monotone.le_of_tendsto (hb y) (-1)
    have h2 := hm hy (show (-1 : ℝ) < 0 by norm_num)
    simp only [Real.exp_zero, one_smul] at h2
    exact h1.trans_lt h2
  -- the change of the coordinates
  let g (y : V) : ℝ := √(h y) / ‖y‖
  let R (y : V) : V := g y • y
  have hg {y : V} (hy : y ≠ 0) : 0 < g y := div_pos (Real.sqrt_pos.2 (hp hy)) (norm_pos_iff.2 hy)
  have hR (y : V) : ‖R y‖ ^ 2 = h y := by
    obtain rfl | hy := eq_or_ne y 0
    · simp [R, h00]
    · rw [norm_smul, Real.norm_of_nonneg (hg hy).le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy),
        Real.sq_sqrt (hp hy).le]
  have hRt (y : V) (t : ℝ) : R (Real.exp t • y) = (√(h (Real.exp t • y)) / ‖y‖) • y := by
    simp only [R, g, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, smul_smul]
    congr 1
    field_simp
  have hl (y : V) : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ R y := by
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    obtain rfl | hy := eq_or_ne y 0
    · have h1 : R =ᶠ[𝓝 0] id := by
        filter_upwards [h0] with y h1
        obtain rfl | hy := eq_or_ne y 0
        · simp [R]
        · simp [R, g, h1, hy]
      exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (h1.eventuallyEq_nhds.mono fun y hy => contDiffAt_id.congr_of_eventuallyEq hy)
        ((hasFDerivAt_id 0).congr_of_eventuallyEq h1) bijective_id
    have hgd {z : V} (hz : z ≠ 0) : ContDiffAt ℝ ∞ g z :=
      (hh.contDiffAt.sqrt (hp hz).ne').div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)
    have hRd : HasFDerivAt R (g y • ContinuousLinearMap.id ℝ V + (fderiv ℝ g y).smulRight y) y :=
      ((hgd hy).differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id y)
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      ((isOpen_ne.eventually_mem hy).mono fun z hz => (hgd hz).smul contDiffAt_id) hRd ?_
    -- the derivative along the ray
    have h1 := hRd.comp_hasDerivAt_of_eq 0 ((Real.hasDerivAt_exp 0).smul_const y) (by simp)
    have h2 := (((hd y 0).sqrt (by simpa using (hp hy).ne')).div_const ‖y‖).smul_const y
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall (hRt y)))
    set D := g y • ContinuousLinearMap.id ℝ V + (fderiv ℝ g y).smulRight y
    rw [Real.exp_zero, one_smul] at h3
    suffices h4 : Injective D from
      ⟨h4, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h4⟩
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h4 : v = -(fderiv ℝ g y v / g y) • y := by
      have h5 : g y • v + fderiv ℝ g y v • y = 0 := hv
      rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h5,
        inv_smul_smul₀ (hg hy).ne']
    rw [h4, map_smul, h3, smul_smul, smul_eq_zero_iff_left hy, mul_eq_zero] at hv
    rw [h4, hv.resolve_right, zero_smul]
    have h5 := Real.sqrt_pos.2 (hp hy)
    have h6 := norm_pos_iff.2 hy
    have h7 := hpos y hy
    positivity
  have hi : Injective R := fun y y' hyy => by
    have h1 : h y = h y' := by rw [← hR, ← hR, hyy]
    obtain rfl | hy := eq_or_ne y 0
    · by_contra hy'
      exact (hp (Ne.symm hy')).ne' (h1.symm.trans h00)
    have hy' : y' ≠ 0 := by
      rintro rfl
      exact (hp hy).ne' (h1.trans h00)
    have h2 : Real.exp (Real.log (g y / g y')) • y = y' := by
      rw [Real.exp_log (div_pos (hg hy) (hg hy')), div_eq_inv_mul, mul_smul,
        inv_smul_eq_iff₀ (hg hy').ne']
      exact hyy
    have h3 := (hm hy).injective (a₁ := 0) (a₂ := Real.log (g y / g y'))
      (by simp only [h2, h1, Real.exp_zero, one_smul])
    rw [← h2, ← h3, Real.exp_zero, one_smul]
  obtain ⟨G, hG, hGs, hGR⟩ := exists_isSmoothChart (U := {y | h y < C})
    (isOpen_lt hh.continuous continuous_const) hi.injOn fun y _ => hl y
  refine ⟨G, hG, hGs, ?_, fun y => ⟨hGR ▸ hR y, ?_⟩⟩
  · rw [← G.image_source_eq_target, hGs, hGR]
    ext z
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg z)]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hR y).trans_lt hy
    obtain rfl | hz0 := eq_or_ne z 0
    · exact ⟨0, h00.trans_lt hC, by simp [R]⟩
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (hh.continuous.comp (Real.continuous_exp.smul continuous_const))
      (((hb z).eventually_le_const (pow_pos (norm_pos_iff.2 hz0) 2)).exists) (htop z hz0 _ hz)
    refine ⟨Real.exp t • z, ht.trans_lt hz, (hRt z t).trans ?_⟩
    rw [show h (Real.exp t • z) = ‖z‖ ^ 2 from ht, Real.sqrt_sq (norm_nonneg z),
      div_self (norm_ne_zero_iff.2 hz0), one_smul]
  · rw [hGR]
    obtain rfl | hy := eq_or_ne y 0
    · exact ⟨0, by simp [R]⟩
    · exact ⟨Real.log (g y), by rw [Real.exp_log (hg hy)]⟩

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N} {m : H.MiddleSurface}
  {f : N.carrier → ℝ} {κ : ℝ} {ρ : ℝ → ℝ}

/-- **The part below the saddles** is a ball, and its lines are rays. -/
theorem IsHeight.exists_cap (hf : IsHeight m f) (hρ : IsClock κ ρ) :
    ∃ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N.carrier,
      IsSmoothChart (𝓡 3) (𝓡 3) c ∧ c.source = ball 0 √2 ∧ c.target = {x | ρ (f x) < 1} ∧
      (∀ x ∈ c.source, ρ (f (c x)) = ‖x‖ ^ 2 - 1) ∧
      ∀ p, (∀ q ∈ H.zeros 1, p ∉ m.comingFrom q) → ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧
        ∀ r ∈ Ioo 0 √2, ∃ s, c (r • n) = m.collar (p, s) := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.1 H.card_zeros_zero
  obtain ⟨χ, hχ, hfχ⟩ := hf.exists_chart 0 p₀ (by simp [hp₀])
  obtain ⟨E, hE, hEχ⟩ := hχ.exists_isBasinMap H.isFlow H.contMDiff_field
  let h (y : EuclideanSpace ℝ (Fin 3)) : ℝ := ρ (f (E y)) + 1
  have hh : ContDiff ℝ ∞ h := (contMDiff_iff_contDiff.1 (hρ.contDiff.contMDiff.comp
    (hf.contMDiff.comp hE.isLocalDiffeomorph.contMDiff))).add contDiff_const
  have h0 : h =ᶠ[𝓝 0] fun y => ‖y‖ ^ 2 := by
    have h1 : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 0, ‖y‖ ^ 2 ≤ 1 / 8 :=
      (continuous_norm.pow 2).continuousAt.eventually_le_const (by simp)
    filter_upwards [hEχ, χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source), h1]
      with y hy hyt h1
    have h2 : f (E y) = ‖y‖ ^ 2 := by
      rw [hy, hfχ.2.2.2 _ (χ.map_target hyt), hf.apply_zero 0 p₀ (by simp [hp₀]),
        χ.right_inv hyt, EuclideanSpace.real_norm_sq_eq]
      simp [Canon.morseSign]
    simp only [h, h2, hρ.apply_of_le _ h1, sub_add_cancel]
  have hE0 {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) : H.field (E y) ≠ 0 := fun h1 => by
    have h2 := hE.injective ((hE.map_exp_smul 1 y).trans
      (H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field h1 1))
    have h3 : (Real.exp 1 - 1) • y = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact (smul_ne_zero (sub_pos.2 (Real.one_lt_exp_iff.2 one_pos)).ne' hy) h3
  have hEp (y) : Tendsto (fun t => H.flow t (E y)) atBot (𝓝 p₀) := hE.mem_range_iff.1 ⟨y, rfl⟩
  have hht (y) : (fun t : ℝ => h (Real.exp t • y)) = fun t => ρ (f (H.flow t (E y))) + 1 :=
    funext fun t => by simp only [h, hE.map_exp_smul]
  have hpos (y) (hy : y ≠ 0) : 0 < deriv (fun t : ℝ => h (Real.exp t • y)) 0 := by
    rw [hht]
    exact (mul_pos (hρ.deriv_pos _) (hf.deriv_pos (hE0 hy) 0)).trans_eq
      (((hρ.contDiff.differentiable (by simp) _).hasDerivAt.comp 0
        (hf.hasDerivAt (E y) 0)).add_const 1).deriv.symm
  have htop (y) (hy : y ≠ 0) (c : ℝ) (hc : c < 2) : ∃ t : ℝ, c ≤ h (Real.exp t • y) := by
    obtain ⟨q, hq, hqt⟩ := H.exists_tendsto_atTop (E y)
    obtain ⟨i, hi⟩ := H.exists_mem_zeros q hq
    have h1 := (hf.lt_of_tendsto_atBot (hE0 hy) (hEp y)).trans (hf.lt_of_tendsto_atTop (hE0 hy) hqt)
    rw [hf.apply_zero 0 p₀ (by simp [hp₀]), hf.apply_zero i q hi, Nat.cast_lt] at h1
    have h2 := hρ.strictMono.monotone (show (1 : ℝ) ≤ f q by
      rw [hf.apply_zero i q hi]
      exact_mod_cast h1)
    rw [hρ.apply_one] at h2
    have h3 := (((hρ.contDiff.continuous.comp hf.contMDiff.continuous).tendsto q).comp
      hqt).add_const 1
    refine ((h3.eventually_const_le (u := c) ?_).exists).imp fun t ht => ?_
    · show c < ρ (f q) + 1
      linarith
    · exact ht.trans_eq (congrFun (hht y) t).symm
  obtain ⟨G, hG, hGs, hGt, hGh⟩ := exists_radial two_pos hh h0 hpos htop
  obtain ⟨D, hD, hDs, hDE⟩ := exists_isSmoothChart isOpen_univ hE.injective.injOn
    fun y _ => hE.isLocalDiffeomorph y
  have hDt : D.target = range E := by
    rw [← D.image_source_eq_target, hDs, image_univ, hDE]
  have hi (y) : D.symm (E y) = y := by
    rw [← hDE]
    exact D.left_inv (hDs ▸ mem_univ y)
  have hc {z} (hz : z ∈ ball 0 √2) : h (G.symm z) = ‖z‖ ^ 2 := by
    rw [← (hGh _).1, G.right_inv (hGt ▸ hz)]
  have hs : (G.symm.trans D).source = ball 0 √2 := by
    rw [OpenPartialHomeomorph.trans_source, hDs, preimage_univ, inter_univ]
    exact hGt
  -- the points which come from the source
  have hle {x q : N.carrier} (hq : Tendsto (fun t => H.flow t x) atBot (𝓝 q)) : f q ≤ f x := by
    by_cases hx : H.field x = 0
    · simp only [H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field hx] at hq
      rw [tendsto_nhds_unique hq tendsto_const_nhds]
    · exact (hf.lt_of_tendsto_atBot hx hq).le
  have hrange {x : N.carrier} (hx : f x < 2)
      (h1 : ∀ q ∈ H.zeros 1, ¬Tendsto (fun t => H.flow t x) atBot (𝓝 q)) : x ∈ range E := by
    obtain ⟨q, hq, hqt⟩ := H.exists_tendsto_atBot x
    obtain ⟨i, hi⟩ := H.exists_mem_zeros q hq
    have h2 := (hle hqt).trans_lt hx
    rw [hf.apply_zero i q hi] at h2
    have h3 : i < 2 := by exact_mod_cast h2
    interval_cases i
    · rw [hp₀, Finset.mem_singleton] at hi
      exact hE.mem_range_iff.2 (hi ▸ hqt)
    · exact absurd hqt (h1 q hi)
  refine ⟨G.symm.trans D, ⟨hD.contMDiffOn.comp' hG.contMDiffOn_symm,
    hG.contMDiffOn.comp' hD.contMDiffOn_symm⟩, hs, ?_, fun z hz => ?_, fun p hp => ?_⟩
  · ext x
    show x ∈ D.target ∧ D.symm x ∈ G.source ↔ _
    rw [hDt, hGs]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      rw [hi] at hy
      have h1 : ρ (f (E y)) + 1 < 2 := hy
      exact show ρ (f (E y)) < 1 by linarith
    · have h1 : f x < 1 := hρ.strictMono.lt_iff_lt.1 (hx.trans_eq hρ.apply_one.symm)
      obtain ⟨y, rfl⟩ := hrange (h1.trans one_lt_two) fun q hq hqt =>
        ((hle hqt).trans_lt h1).ne (by simpa using hf.apply_zero 1 q hq)
      refine ⟨⟨y, rfl⟩, ?_⟩
      rw [hi]
      have h2 : ρ (f (E y)) < 1 := hx
      exact show ρ (f (E y)) + 1 < 2 by linarith
  · have h1 := hc (hs ▸ hz)
    rw [← h1, add_sub_cancel_right]
    exact congrArg (fun x => ρ (f x)) (congrFun hDE _)
  · have hp1 : f (m.collar (p, 0)) = 3 / 2 := hf.apply_collar p
    obtain ⟨y, hy⟩ := hrange (x := m.collar (p, 0)) (by rw [hp1]; norm_num) fun q hq hqt =>
      hp q hq (hqt.congr fun t => (m.collar_eq_flow p t).symm)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [← hy, hE.map_zero, hf.apply_zero 0 p₀ (by simp [hp₀])] at hp1
      norm_num at hp1
    have hn : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy0
    refine ⟨‖y‖⁻¹ • y, hn, fun r hr => ?_⟩
    have hz : r • ‖y‖⁻¹ • y ∈ ball 0 √2 := by
      rw [mem_ball_zero_iff, norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    obtain ⟨t, ht⟩ := (hGh (G.symm (r • ‖y‖⁻¹ • y))).2
    rw [G.right_inv (hGt ▸ hz), ← inv_smul_eq_iff₀ (Real.exp_pos t).ne'] at ht
    refine ⟨-t + Real.log r - Real.log ‖y‖, ?_⟩
    show D (G.symm (r • ‖y‖⁻¹ • y)) = _
    rw [hDE, ← ht, m.collar_eq_flow, ← hy, ← hE.map_exp_smul, Real.exp_sub, Real.exp_add,
      Real.exp_log hr.1, Real.exp_log (norm_pos_iff.2 hy0), Real.exp_neg, smul_smul, smul_smul,
      div_eq_mul_inv, mul_assoc]

end SeibergWitten.HeegaardPlug
