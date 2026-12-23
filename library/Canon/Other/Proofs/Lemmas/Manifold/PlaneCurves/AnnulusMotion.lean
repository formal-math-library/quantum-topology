import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Loops winding around a hole are moved inside an annulus

A loop in an annulus about the origin which cannot be filled by a disc missing the origin is the
image of the unit circle under a motion of the plane supported in the annulus. The motion of the
smooth Schoenflies theorem is translated so that the origin stays inside the loops, and the
punctured plane is squeezed radially into the annulus.

## Main results

* `Canon.PlaneCurves.exists_radialSqueeze`: the squeeze;
* `Canon.PlaneCurves.IsLoop.exists_motion_annulus`: the motion.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Real ContDiff Manifold Topology ComplexConjugate

namespace Canon.PlaneCurves

/-- The logarithm of the modulus. -/
private def logNorm (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2) / 2

private lemma contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z :=
  ((contDiff_norm_sq ℝ).contDiffAt.log (by simpa using hz)).div_const 2

private lemma exp_logNorm {z : ℂ} (hz : z ≠ 0) : Real.exp (logNorm z) = ‖z‖ := by
  rw [logNorm, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
    Real.exp_log (norm_pos_iff.2 hz)]

/-- The punctured plane is squeezed radially into an annulus, keeping a smaller one fixed: loops
missing the origin go to loops. -/
theorem exists_radialSqueeze {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hab : a' < b')
    (hbb : b' < b) :
    ∃ ρ : ℂ → ℂ, ContDiffOn ℝ ∞ ρ {0}ᶜ ∧ (∀ z, z ≠ 0 → ‖ρ z‖ ∈ Ioo a b) ∧
      (∀ z, ‖z‖ ∈ Icc a' b' → ρ z = z) ∧
      ∀ γ : ℝ → ℂ, IsLoop γ → (∀ t, γ t ≠ 0) → IsLoop (ρ ∘ γ) := by
  have hb' : 0 < b' := by linarith
  -- the squeeze of the logarithm of the modulus
  obtain ⟨f, hf, hfd, hfid, hfb⟩ := exists_bounded_squeeze (Real.log_lt_log hb' hbb)
  obtain ⟨g, hg, hgd, hgid, hgb⟩ := exists_bounded_squeeze
    (neg_lt_neg (Real.log_lt_log ha haa))
  set k : ℝ → ℝ := fun s => -g (-f s) with hk_def
  have hk : ContDiff ℝ ∞ k := (hg.comp hf.neg).neg
  have hkd : ∀ s, HasDerivAt k (deriv g (-f s) * deriv f s) s := fun s => by
    have := (((hg.differentiable (by simp) (-f s)).hasDerivAt).comp s
      ((hf.differentiable (by simp) s).hasDerivAt.neg)).neg
    exact this.congr_deriv (by ring)
  have hkpos : ∀ s, 0 < deriv g (-f s) * deriv f s := fun s => mul_pos (hgd _) (hfd _)
  have hkmono : StrictMono k := strictMono_of_hasDerivAt_pos hkd hkpos
  have hfmono : StrictMono f := strictMono_of_deriv_pos hfd
  have hkid : ∀ s, Real.log a' ≤ s → s ≤ Real.log b' → k s = s := fun s h1 h2 => by
    simp only [hk_def, hfid s h2, hgid (-s) (neg_le_neg h1), neg_neg]
  have hkmem : ∀ s, Real.log a < k s ∧ k s < Real.log b := fun s => by
    refine ⟨by linarith [hgb (-f s)], ?_⟩
    rcases le_or_gt (Real.log a') (f s) with h | h
    · simp only [hk_def, hgid _ (neg_le_neg h), neg_neg]
      exact hfb s
    · have h1 : -Real.log a' ≤ g (-f s) := by
        rw [← hgid _ (le_refl (-Real.log a'))]
        exact (strictMono_of_deriv_pos hgd).monotone (neg_le_neg h.le)
      have h2 := Real.log_lt_log (show 0 < a' by linarith) (hab.trans hbb)
      simp only [hk_def]
      linarith
  set ρ : ℂ → ℂ := fun z => Real.exp (k (logNorm z) - logNorm z) • z with hρ_def
  have hnorm : ∀ z, z ≠ 0 → ‖ρ z‖ = Real.exp (k (logNorm z)) := fun z hz => by
    rw [hρ_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← exp_logNorm hz,
      ← Real.exp_add, sub_add_cancel]
  have hne : ∀ z, z ≠ 0 → ρ z ≠ 0 := fun z hz => smul_ne_zero (Real.exp_pos _).ne' hz
  have hρ : ContDiffOn ℝ ∞ ρ {0}ᶜ := fun z hz => by
    have hz' : z ≠ 0 := hz
    exact ((((hk.contDiffAt.comp z (contDiffAt_logNorm hz')).sub
      (contDiffAt_logNorm hz')).exp).smul contDiffAt_id).contDiffWithinAt
  refine ⟨ρ, hρ, fun z hz => ?_, fun z hz => ?_, fun γ hγ hγ0 => ?_⟩
  · rw [hnorm z hz]
    exact ⟨(Real.log_lt_iff_lt_exp ha).1 (hkmem _).1,
      (Real.lt_log_iff_exp_lt (show 0 < b by linarith)).1 (hkmem _).2⟩
  · have hz' : z ≠ 0 := by
      rintro rfl
      simp at hz
      linarith [hz.1]
    have hL := exp_logNorm hz'
    have h1 : Real.log a' ≤ logNorm z :=
      (Real.log_le_iff_le_exp (by linarith)).2 (hL ▸ hz.1)
    have h2 : logNorm z ≤ Real.log b' := (Real.le_log_iff_exp_le hb').2 (hL ▸ hz.2)
    simp [hρ_def, hkid _ h1 h2]
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun s t h => ?_, fun t => ?_⟩
  · exact (hρ.contDiffAt (isOpen_compl_singleton.mem_nhds (hγ0 t))).comp t hγ.contDiff.contDiffAt
  · simp only [comp_apply, hγ.periodic t]
  · have hL : logNorm (γ s) = logNorm (γ t) := by
      have := congrArg (‖·‖) h
      simp only [comp_apply, hnorm _ (hγ0 s), hnorm _ (hγ0 t), Real.exp_eq_exp] at this
      exact hkmono.injective this
    refine hγ.inj s t ?_
    simp only [comp_apply, hρ_def, hL] at h
    exact smul_right_injective ℂ (Real.exp_pos _).ne' h
  · intro h0
    have hd : HasDerivAt γ (deriv γ t) t := (hγ.contDiff.differentiable (by simp) t).hasDerivAt
    set v := deriv γ t
    set L' : ℝ := inner ℝ (γ t) v / ‖γ t‖ ^ 2
    have hn : 0 < ‖γ t‖ ^ 2 := by have := hγ0 t; positivity
    have hLd : HasDerivAt (fun u => logNorm (γ u)) L' t := by
      refine ((hd.norm_sq.log hn.ne').div_const 2).congr_deriv ?_
      simp only [L']
      field_simp
    set L := logNorm (γ t)
    set μ : ℝ := deriv g (-f L) * deriv f L
    have hpd : HasDerivAt (ρ ∘ γ)
        (Real.exp (k L - L) • v + (Real.exp (k L - L) * (μ * L' - L')) • γ t) t :=
      by
        have h5 : HasDerivAt (fun u => k (logNorm (γ u))) (μ * L') t :=
          HasDerivAt.comp (h₂ := k) (h := fun u => logNorm (γ u)) t (hkd L) hLd
        exact (h5.sub hLd).exp.smul hd
    rw [hpd.deriv, mul_smul, ← smul_add, smul_eq_zero_iff_right (Real.exp_pos _).ne',
      add_eq_zero_iff_eq_neg] at h0
    have h1 : inner ℝ (γ t) v = -((μ * L' - L') * ‖γ t‖ ^ 2) := by
      rw [h0, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : L' * ‖γ t‖ ^ 2 = inner ℝ (γ t) v := div_mul_cancel₀ _ hn.ne'
    have h3 : L' = 0 := by
      have : μ * (L' * ‖γ t‖ ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hkpos L).ne'
      · exact (mul_eq_zero.1 h).resolve_right hn.ne'
    exact hγ.deriv_ne t (by simp [show deriv γ t = v from rfl, h0, h3])

/-- A loop in an annulus about the origin that bounds no disc missing the origin is the image of
the unit circle under a motion of the plane supported in the annulus. -/
theorem IsLoop.exists_motion_annulus {c : ℝ → ℂ} (h : IsLoop c) {a b : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (hb : 1 < b) (hc : ∀ t, ‖c t‖ ∈ Ioo a b)
    (hess : ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, F z ≠ 0) ∧
      ∀ t, F (circleMap 0 1 (2 * π * t)) = c t) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ,
      (∃ K, IsCompact K ∧ K ⊆ {z | ‖z‖ ∈ Ioo a b} ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      T.toFun 1 '' sphere 0 1 = range c := by
  obtain ⟨T, ⟨C, hC, hfix⟩, hT⟩ := h.exists_motion_circle
  obtain ⟨e, hel, her, heT⟩ : ∃ e : ℝ → ℂ, IsLoop e ∧ range e = sphere 0 1 ∧
      ∀ t, T.toFun 1 (e t) = c t := by
    have hr : range (fun t => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
      have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
      exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])
    rcases hT with hT | hT
    · exact ⟨_, isLoop_circle, hr, hT⟩
    · refine ⟨fun t => circleMap 0 1 (-(2 * π * t)), ?_, ?_, hT⟩
      · have h0 := isLoop_circle
        exact ⟨by simpa [Function.comp_def, mul_neg] using h0.contDiff.comp contDiff_neg,
          fun t => by
            have := h0.periodic (-t - 1)
            simp only [sub_add_cancel, mul_sub, mul_neg, mul_one] at this ⊢
            rw [show -(2 * π * (t + 1)) = -(2 * π * t) - 2 * π by ring]
            exact this.symm,
          fun s t hst => by
            obtain ⟨m, hm⟩ := h0.inj (-s) (-t) (by simpa [mul_neg] using hst)
            exact ⟨-m, by push_cast; linarith⟩,
          fun t => by
            rw [show (fun t => circleMap 0 1 (-(2 * π * t))) =
              (fun t => circleMap 0 1 (2 * π * t)) ∘ Neg.neg from funext fun t => by simp [mul_neg],
              (h0.contDiff.differentiable (by simp) _).hasDerivAt.scomp t
                (hasDerivAt_neg t) |>.deriv]
            simpa using h0.deriv_ne (-t)⟩
      · have h2 : Surjective fun t : ℝ => -(2 * π * t) := fun x => ⟨-x / (2 * π), by field_simp⟩
        exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])
  have he1 : ∀ t, ‖e t‖ = 1 := fun t => mem_sphere_zero_iff_norm.1 (her ▸ mem_range_self t)
  -- the point carried to the origin lies inside the circle
  obtain ⟨p, hp⟩ : ∃ p, T.toFun 1 p = 0 := ⟨_, T.right_inv 1 0⟩
  have hp1 : ‖p‖ < 1 := by
    by_contra hp1
    rcases (not_lt.1 hp1).eq_or_lt with heq | hlt
    · obtain ⟨t, rfl⟩ := her.symm.subset (mem_sphere_zero_iff_norm.2 heq.symm)
      rw [heT t] at hp
      linarith [(hc t).1, norm_eq_zero.2 hp]
    refine hess ?_
    have hκ : ∀ z, ‖z‖ ≤ 1 → T.toFun 1 z ≠ 0 := fun z hz h0 => by
      rw [← hp] at h0
      rw [(LeftInverse.injective (T.left_inv 1)) h0] at hz
      linarith
    rcases hT with hT | hT
    · exact ⟨T.toFun 1, (T.contMDiff_toFun_apply 1).continuous.continuousOn,
        fun z hz => hκ z (mem_closedBall_zero_iff.1 hz), hT⟩
    · refine ⟨fun z => T.toFun 1 (conj z), ((T.contMDiff_toFun_apply 1).continuous.comp
        continuous_conj).continuousOn, fun z hz => hκ _ (by simpa using hz), fun t => ?_⟩
      rw [← hT t]
      simp [circleMap, ← exp_conj, map_ofNat]
  -- loops around the origin from the circle to the given one
  set σ : ℝ → ℝ := fun u => Real.smoothTransition u
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  set Φ : ℝ → ℝ → ℂ := fun u t => T.toFun (σ u) (e t) - T.toFun (σ u) (σ u • p) with hΦ_def
  have hTc : ContDiff ℝ ∞ fun q : ℝ × ℂ => T.toFun q.1 q.2 :=
    contMDiff_iff_contDiff.1 (by
      have := T.contMDiff_toFun
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hΦ : ContDiff ℝ ∞ (uncurry Φ) :=
    (hTc.comp ((hσ.comp contDiff_fst).prodMk (hel.contDiff.comp contDiff_snd))).sub
      (hTc.comp ((hσ.comp contDiff_fst).prodMk ((hσ.comp contDiff_fst).smul contDiff_const)))
  have hΦ0 : ∀ u t, Φ u t ≠ 0 := fun u t h0 => by
    have h1 := congrArg (‖·‖) (LeftInverse.injective (T.left_inv (σ u)) (sub_eq_zero.1 h0))
    simp only [he1, norm_smul, σ, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg u)] at h1
    nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u, norm_nonneg p]
  have hΦl : ∀ u, IsLoop (Φ u) := fun u => by
    have hT' : ContDiff ℝ ∞ (T.toFun (σ u)) :=
      contMDiff_iff_contDiff.1 (T.contMDiff_toFun_apply _)
    refine ⟨(hT'.comp hel.contDiff).sub contDiff_const, fun t => ?_, fun s t hst => ?_,
      fun t h0 => ?_⟩
    · simp only [hΦ_def, hel.periodic t]
    · exact hel.inj s t (LeftInverse.injective (T.left_inv _) (sub_left_injective hst))
    · have hd : HasDerivAt (Φ u) (fderiv ℝ (T.toFun (σ u)) (e t) (deriv e t)) t :=
        ((hT'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (hel.contDiff.differentiable (by simp) t).hasDerivAt).sub_const _
      rw [hd.deriv] at h0
      refine hel.deriv_ne t (T.injective_mfderiv (σ u) (e t) ?_)
      simp only [mfderiv_eq_fderiv]
      exact h0.trans (map_zero _).symm
  -- squeezed into the annulus
  obtain ⟨m, M, hm, hm1, hM1, hMb, hcm⟩ : ∃ m M : ℝ, a < m ∧ m < 1 ∧ 1 < M ∧ M < b ∧
      ∀ t, ‖c t‖ ∈ Icc m M := by
    have hcc : Continuous fun t => ‖c t‖ := h.contDiff.continuous.norm
    obtain ⟨tm, -, htm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      hcc.continuousOn
    obtain ⟨tM, -, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      hcc.continuousOn
    refine ⟨min ‖c tm‖ ((a + 1) / 2), max ‖c tM‖ ((b + 1) / 2), lt_min (hc tm).1 (by linarith),
      (min_le_right _ _).trans_lt (by linarith), lt_of_lt_of_le (by linarith) (le_max_right _ _),
      max_lt (hc tM).2 (by linarith), fun t => ?_⟩
    have hf : c t = c (Int.fract t) := by
      rw [← Int.self_sub_floor]
      exact (h.periodic.sub_int_mul_eq ⌊t⌋).symm.trans (by rw [mul_one])
    have hmem : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hf]
    exact ⟨(min_le_left _ _).trans (htm hmem), (htM hmem).trans (le_max_left _ _)⟩
  obtain ⟨ρ, hρ, hρmem, hρid, hρl⟩ := exists_radialSqueeze (a := (a + m) / 2) (a' := m) (b' := M)
    (b := (b + M) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  set K₀ : Set ℂ := {z | ‖z‖ ∈ Icc ((a + m) / 2) ((b + M) / 2)}
  set K : Set ℂ := {z | ‖z‖ ∈ Icc ((3 * a + m) / 4) ((3 * b + M) / 4)}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) ((3 * b + M) / 4)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hsys : ∀ u, IsCurveSystem (fun _ : Fin 1 => (1 : ℝ)) fun _ => ρ ∘ Φ u := fun u =>
    have hl := hρl _ (hΦl u) (hΦ0 u)
    { contDiff := fun _ => hl.contDiff
      periodic := fun _ => hl.periodic
      deriv_ne := fun _ => hl.deriv_ne
      inj := fun i j s t e => ⟨Subsingleton.elim i j, by simpa using hl.inj s t e⟩
      proper := fun _ _ _ => ⟨Icc 0 1, isCompact_Icc, fun s _ => ⟨-⌊s⌋, by
        rw [mul_one, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩⟩ }
  obtain ⟨S, hS, hS1⟩ := IsCurveSystem.exists_motion (c := fun _ : Fin 1 => fun u => ρ ∘ Φ u)
    (fun _ => hρ.comp_contDiff hΦ fun q => hΦ0 q.1 q.2) hsys (K₀ := K₀) (K := K)
    (isClosed_Icc.preimage continuous_norm) hK (fun z hz => mem_interior.2
      ⟨{w | ‖w‖ ∈ Ioo ((3 * a + m) / 4) ((3 * b + M) / 4)}, fun w hw => Ioo_subset_Icc_self hw,
        isOpen_Ioo.preimage continuous_norm, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩)
    (fun i u v t hne => absurd (Ioo_subset_Icc_self (hρmem _ (hΦ0 u t))) hne) 0 1
  refine ⟨S, ⟨K, hK, fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩, hS⟩, ?_⟩
  have h0 : ∀ t, ρ (Φ 0 t) = e t := fun t => by
    have : Φ 0 t = e t := by
      simp [hΦ_def, σ, Real.smoothTransition.zero, T.zero]
    rw [this, hρid _ (by rw [he1]; exact ⟨hm1.le, hM1.le⟩)]
  have h1 : ∀ t, ρ (Φ 1 t) = c t := fun t => by
    have : Φ 1 t = c t := by
      simp [hΦ_def, σ, Real.smoothTransition.one, heT t, hp]
    rw [this, hρid _ (hcm t)]
  rw [← her, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  simpa [h0, h1] using hS1 0 t

end Canon.PlaneCurves
