/-
Square roots and primitives of functions with a limit at an end of the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# Functions with limits at an end

## Main results

* `Published5.StraightRectangle.endLimit_exp`: decaying exponentials of the time.
* `Published5.StraightRectangle.endLimit_of_sq`: continuous square roots have limits.
* `Published5.StraightRectangle.exists_endLimit_of_fderivWithin`: a function whose derivative has
  the limit zero has a limit.
-/

open scoped ContDiff Real Topology
open Set Filter Complex HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip endMap_endMap
  halfStrip_subset_strip)

noncomputable section

namespace Published5.StraightRectangle

/-- Decaying exponentials of the time tend to zero. -/
theorem endLimit_exp {κ : ℝ} (hκ : 0 < κ) (σ : ℤˣ) :
    EndLimit (fun p : ℝ × ℝ => (Real.exp (-(κ * (((σ : ℤ) : ℝ) * p.2))) : ℂ)) (fun _ => 0) σ := by
  set L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-(κ : ℂ)) with hL
  have e : ∀ p : ℝ × ℝ, (Real.exp (-(κ * (((σ : ℤ) : ℝ) * (endMap σ p).2))) : ℂ) = cexp (L p) := by
    intro p
    rw [ofReal_exp]
    congr 1
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hL, endMap_apply, mul_comm]
  have hre : ∀ p : ℝ × ℝ, (L p).re = -(κ * p.2) := fun p => by simp [hL, mul_comm]
  have hb := FarFloer.Signs.hasUniformDerivBounds_cexp (uniqueDiffOn_halfStrip 0) L (B := 0)
    fun p hp => by
      have : (0 : ℝ) ≤ p.2 := hp.2
      rw [hre]
      nlinarith
  refine ⟨contDiffOn_const, 0, κ, 1, hκ,
    hasBoundedDerivs_of_uniformBounds (hb.congr fun _ p _ => e p), fun p _ => ?_⟩
  rw [sub_zero, e, Complex.norm_exp, hre, one_mul, neg_mul]

/-- Products have the products of the limits. -/
theorem endLimit_mul {f g : ℝ × ℝ → ℂ} {l m : ℝ → ℂ} {σ : ℤˣ} (hf : EndLimit f l σ)
    (hg : EndLimit g m σ) : EndLimit (fun p => f p * g p) (fun s => l s * m s) σ :=
  (hf.prodMk hg).comp_contDiff (contDiff_fst.mul contDiff_snd)

/-- Products with a function that tends to zero tend to zero. -/
theorem endLimit_mul_zero {f g : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {σ : ℤˣ} (hf : EndLimit f l σ)
    (hg : EndLimit g (fun _ => 0) σ) : EndLimit (fun p => f p * g p) (fun _ => 0) σ :=
  (endLimit_mul hf hg).congr_limit fun _ _ => (mul_zero _).symm

/-- Inverses have the inverses of limits without zeros. -/
theorem endLimit_inv {f : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {σ : ℤˣ} (hf : EndLimit f l σ)
    (h0 : ∀ s, l s ≠ 0) : EndLimit (fun p => (f p)⁻¹) (fun s => (l s)⁻¹) σ :=
  hf.comp (isOpen_ne.preimage continuous_snd) (Φ := fun a : ℝ × ℂ => a.2⁻¹)
    (contDiff_snd.contDiffOn.inv fun _ ha => ha.2) fun s _ => h0 s

/-- A continuous function whose square tends to the square of a smooth function without zeros tends
to this function or to its negative. -/
theorem endLimit_of_sq {K : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {σ : ℤˣ} {T₀ : ℝ}
    (hK : ContinuousOn K {p | p ∈ strip ∧ T₀ ≤ ((σ : ℤ) : ℝ) * p.2}) (hl : ContDiff ℝ ∞ l)
    (h0 : ∀ s, l s ≠ 0) (h : EndLimit (fun p => K p ^ 2) (fun s => l s ^ 2) σ) :
    EndLimit K l σ ∨ EndLimit K (fun s => -l s) σ := by
  set Q : ℝ × ℝ → ℂ := fun p => K p ^ 2 / l p.1 ^ 2 with hQ
  have hQ1 : EndLimit Q (fun _ => 1) σ := by
    refine (h.comp isOpen_univ (Φ := fun a : ℝ × ℂ => a.2 / l a.1 ^ 2) ?_ fun _ _ => mem_univ _)
      |>.congr_limit fun s _ => (div_self (pow_ne_zero 2 (h0 s))).symm
    exact (contDiff_snd.mul (((hl.comp contDiff_fst).pow 2).inv fun a =>
      pow_ne_zero 2 (h0 _))).contDiffOn
  obtain ⟨T, hT⟩ := hQ1.exists_norm_sub_le (show (0 : ℝ) < 1 / 2 by norm_num)
  set S := {p : ℝ × ℝ | p ∈ strip ∧ max T₀ T ≤ ((σ : ℤ) : ℝ) * p.2}
  have hslit : ∀ p ∈ S, Q p ∈ slitPlane := fun p hp => by
    refine Or.inl ?_
    have h1 := (abs_re_le_norm _).trans (hT p hp.1 ((le_max_right _ _).trans hp.2))
    have h2 := (abs_le.1 h1).1
    rw [sub_re, one_re] at h2
    linarith
  set M : ℝ × ℝ → ℂ := fun p => l p.1 * cexp (Complex.log (Q p) / 2) with hM
  have hM1 : EndLimit M l σ := by
    refine (hQ1.comp (Φ := fun a : ℝ × ℂ => l a.1 * cexp (Complex.log a.2 / 2))
      (isOpen_slitPlane.preimage continuous_snd) (fun a ha => ?_) fun _ _ => one_mem_slitPlane)
      |>.congr_limit fun s _ => by simp
    exact ((hl.comp contDiff_fst).contDiffAt.mul ((((contDiffAt_log (n := ∞) ha.2).restrict_scalars
      ℝ).comp a contDiffAt_snd).div_const 2).cexp).contDiffWithinAt
  have hsq : ∀ p ∈ S, K p ^ 2 = M p ^ 2 := fun p hp => by
    have hq : Q p ≠ 0 := slitPlane_ne_zero (hslit p hp)
    rw [hM]
    simp only
    rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log hq, hQ]
    simp only
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (h0 _))]
  have hM0 : ∀ p, M p ≠ 0 := fun p => mul_ne_zero (h0 _) (Complex.exp_ne_zero _)
  have hS : IsPreconnected S := by
    have hc : Convex ℝ S := fun p hp q hq a b ha hb hab => by
      refine ⟨((convex_Icc (0 : ℝ) 1).prod convex_univ) hp.1 hq.1 ha hb hab, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hp.2 ha
      have h2 := mul_le_mul_of_nonneg_left hq.2 hb
      have h3 : a * max T₀ T + b * max T₀ T = max T₀ T := by rw [← add_mul, hab, one_mul]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
    exact hc.isPreconnected
  have hMc : ContinuousOn M S := fun p hp =>
    ((hl.continuous.comp continuous_fst).continuousWithinAt).mul
      (((ContinuousWithinAt.clog (((hK.mono fun q hq => ⟨hq.1, (le_max_left _ _).trans hq.2⟩) p
        hp).pow 2 |>.div ((hl.continuous.comp continuous_fst).pow 2).continuousWithinAt
          (pow_ne_zero 2 (h0 _))) (hslit p hp)).div_const 2).cexp)
  rcases hS.eq_or_eq_neg_of_sq_eq (hK.mono fun q hq => ⟨hq.1, (le_max_left _ _).trans hq.2⟩) hMc
    (fun p hp => hsq p hp) (fun {p} _ => hM0 p) with h | h
  · exact Or.inl (hM1.congr (T₀ := max T₀ T) fun p hp ht => h ⟨hp, ht⟩)
  · exact Or.inr ((hM1.comp_contDiff (Φ := fun z : ℂ => -z) contDiff_neg).congr (T₀ := max T₀ T)
      fun p hp ht => h ⟨hp, ht⟩)

/-- A function whose derivative has the limit zero has a limit. -/
theorem exists_endLimit_of_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ × ℝ → F} {G : ℝ × ℝ → ℝ × ℝ →L[ℝ] F} {σ : ℤˣ} {T₀ : ℝ}
    (hf : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 → HasFDerivWithinAt f (G p) strip p)
    (hG : EndLimit G (fun _ => 0) σ) : ∃ c, EndLimit f (fun _ => c) σ := by
  obtain ⟨T, δ, C, hT, hT0, hC, hδ, hb, hd⟩ := hG.exists_bounds_ge T₀
  set e : ℝ × ℝ →L[ℝ] ℝ × ℝ := (endMap σ).toContinuousLinearEquiv.toContinuousLinearMap
  set G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] F := fun p => (G (endMap σ p)).comp e
  have hg : ∀ p ∈ halfStrip T, HasFDerivWithinAt (f ∘ endMap σ) (G' p) (halfStrip T) p := by
    intro p hp
    refine (hf (endMap σ p) (endMap_mem_strip σ (halfStrip_subset_strip T hp)) ?_).comp p
      e.hasFDerivWithinAt fun q hq => endMap_mem_strip σ (halfStrip_subset_strip T hq)
    refine hT.trans ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [endMap_apply] using hp.2
  have hG' : ∀ p ∈ halfStrip T, ‖G' p‖ ≤ C * Real.exp (-δ * p.2) := fun p hp => by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (G (endMap σ p))) fun v => ?_).trans
      (by simpa using hd p hp)
    exact ((G (endMap σ p)).le_opNorm _).trans_eq (congrArg _ ((endMap σ).norm_map v))
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, T ≤ t → t ≤ t' →
      ‖(f ∘ endMap σ) (s, t') - (f ∘ endMap σ) (s, t)‖ ≤ C / δ * Real.exp (-δ * t) := by
    intro s hs t t' ht htt'
    have hm : ∀ x, t ≤ x → (s, x) ∈ halfStrip T := fun x hx => ⟨hs, ht.trans hx⟩
    have hdx : ∀ x, t ≤ x → HasDerivWithinAt (fun x => (f ∘ endMap σ) (s, x)) (G' (s, x) (0, 1))
        (Ici t) x := fun x hx => by
      have h1 : HasDerivWithinAt (fun x : ℝ => (s, x)) ((0 : ℝ), (1 : ℝ)) (Ici t) x :=
        (hasDerivAt_const x s).prodMk (hasDerivAt_id x) |>.hasDerivWithinAt
      exact (hg _ (hm x hx)).comp_hasDerivWithinAt x h1 fun y hy => hm y hy
    have hB : ∀ x, HasDerivAt (fun x => C / δ * (Real.exp (-δ * t) - Real.exp (-δ * x)))
        (C * Real.exp (-δ * x)) x := fun x => by
      refine (((((hasDerivAt_id x).const_mul (-δ)).exp).const_sub _).const_mul (C / δ))
        |>.congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x => (f ∘ endMap σ) (s, x) - (f ∘ endMap σ) (s, t)) (a := t) (b := t')
      (fun x hx => ((hdx x hx.1).continuousWithinAt.mono Icc_subset_Ici_self).sub
        continuousWithinAt_const)
      (fun x hx => ((hdx x hx.1).mono (Ici_subset_Ici.2 hx.1)).sub_const _) (by simp) hB
      (fun x hx => ((G' (s, x)).le_opNorm _).trans (by simpa using hG' _ (hm x hx.1)))
      ⟨htt', le_rfl⟩
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [Real.exp_pos (-δ * t')]
  have hlim : Tendsto (fun t => C / δ * Real.exp (-δ * max t T)) atTop (𝓝 0) := by
    have hT : Tendsto (fun t : ℝ => max t T) atTop atTop :=
      tendsto_atTop_mono (fun t => le_max_left t T) tendsto_id
    have := (Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.2 hδ)).comp hT)).const_mul (C / δ)
    simpa using this
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
    (s := fun t => (f ∘ endMap σ) (0, max t T)) _ (fun n m hnm => by
      rw [dist_eq_norm, norm_sub_rev]
      exact key 0 ⟨le_rfl, zero_le_one⟩ _ _ (le_max_right _ _) (max_le_max hnm le_rfl)) hlim)
  have hc' : ∀ p ∈ halfStrip T, ‖f (endMap σ p) - c‖ ≤ (C + C / δ) * Real.exp (-δ * p.2) := by
    intro p hp
    have h1 : ‖(f ∘ endMap σ) (0, p.2) - c‖ ≤ C / δ * Real.exp (-δ * p.2) := by
      rw [norm_sub_rev]
      refine le_of_tendsto ((hc.sub_const _).norm) ((eventually_ge_atTop p.2).mono fun t ht => ?_)
      exact key 0 ⟨le_rfl, zero_le_one⟩ _ _ hp.2 (ht.trans (le_max_left _ _))
    have h2 : ‖(f ∘ endMap σ) p - (f ∘ endMap σ) (0, p.2)‖ ≤ C * Real.exp (-δ * p.2) := by
      have hsub : Icc (0 : ℝ) 1 ×ˢ {p.2} ⊆ halfStrip T := fun q hq =>
        ⟨hq.1, (mem_singleton_iff.1 hq.2).symm ▸ hp.2⟩
      have h := ((convex_Icc (0 : ℝ) 1).prod (convex_singleton p.2))
        |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := C * Real.exp (-δ * p.2))
        (fun q hq => (hg q (hsub hq)).mono hsub) (fun q hq => by
          have := hG' q (hsub hq)
          rwa [mem_singleton_iff.1 hq.2] at this)
        (x := (0, p.2)) (y := p) ⟨⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨hp.1, rfl⟩
      refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [Prod.norm_def]
      simpa [abs_of_nonneg hp.1.1] using hp.1.2
    calc ‖f (endMap σ p) - c‖ = ‖((f ∘ endMap σ) p - (f ∘ endMap σ) (0, p.2)) +
          ((f ∘ endMap σ) (0, p.2) - c)‖ := by simp
      _ ≤ _ := (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add h2 h1)
  refine ⟨c, contDiffOn_const, T, δ, C + C / δ, hδ, hasBoundedDerivs_of_uniformBounds ?_, hc'⟩
  have hu := uniqueDiffOn_halfStrip T
  have hcomp : HasUniformDerivBounds ⊤ (fun _ : Unit => G') (halfStrip T) :=
    (uniformBounds_of_hasBoundedDerivs hb).clm_comp
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) F).flip e) hu
  have h := HasUniformDerivBounds.of_fderivWithin (n := ⊤) (f := fun _ : Unit => f ∘ endMap σ) hu
    (C := ‖c‖ + (C + C / δ)) (fun _ p hp => ?_) (fun _ p hp => (hg p hp).differentiableWithinAt)
    (hcomp.congr fun _ p hp => (hg p hp).fderivWithin (hu p hp))
  · simpa using h
  · have h1 := hc' p hp
    have h2 : Real.exp (-δ * p.2) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ p.2 := hT0.trans hp.2
      nlinarith)
    have h3 : (C + C / δ) * Real.exp (-δ * p.2) ≤ C + C / δ :=
      mul_le_of_le_one_right (by positivity) h2
    have h4 := norm_le_norm_add_norm_sub' (f (endMap σ p)) c
    show ‖f (endMap σ p)‖ ≤ _
    linarith

end Published5.StraightRectangle

end
